//! Recheck a named conflict against original formulas, without the extraction
//! solver's tracking literals. This is external Z3 evidence, not a native proof.

use super::{Instant, List, Maybe, Set, Text, TrackedAssertion, UnsatCoreExtractor};
use crate::proof_search::SolverStop;
use serde::Serialize;
use z3::{SatResult, Solver, ast::Ast};

/// Result of one query. Only the first two variants decide a proposition.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CoreCheck {
    Sat,
    Unsat,
    Timeout,
    Interrupted,
    Unknown(Text),
}

impl From<SolverStop> for CoreCheck {
    fn from(stop: SolverStop) -> Self {
        match stop {
            SolverStop::Timeout => Self::Timeout,
            SolverStop::Interrupted => Self::Interrupted,
            SolverStop::Unknown(reason) => Self::Unknown(reason),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Irreducibility {
    NotRequested,
    SkippedQuick,
    IterationLimit,
    Insufficient,
    Confirmed,
    Redundant,
    Unknown,
}

#[derive(Clone, Debug, Serialize)]
pub struct DeletionCheck {
    pub omitted: Text,
    pub remaining: CoreCheck,
}

/// Each deletion is relative to the same final set. A consistent set of all
/// premises is an independent obligation, even if the conflict is irreducible.
#[derive(Clone, Debug, Serialize)]
pub struct CoreAudit {
    pub ids: List<Text>,
    pub sufficiency: CoreCheck,
    pub irreducibility: Irreducibility,
    pub deletions: List<DeletionCheck>,
    pub negated_goal: Maybe<Text>,
    pub hypotheses: Maybe<CoreCheck>,
}

impl UnsatCoreExtractor {
    /// Check an externally proposed core. The caller identifies the negated
    /// goal explicitly. Other postconditions are not silently discarded.
    pub fn audit_core(&self, names: &[Text], negated_goal: Maybe<&str>) -> Result<CoreAudit, Text> {
        let started = Instant::now();
        let all = self.named_assertions()?;
        let mut chosen = Set::new();
        for name in names {
            if !all.contains(name) || !chosen.insert(name.clone()) {
                return Err(format!("unknown or duplicate core assertion '{name}'").into());
            }
        }
        if negated_goal.is_some_and(|id| !all.contains_borrowed(id)) {
            return Err("unknown negated goal".into());
        }
        self.recheck(&chosen, negated_goal, started, None)
    }

    pub(super) fn named_assertions(&self) -> Result<Set<Text>, Text> {
        let mut ids = Set::new();
        let active = z3::Context::thread_local();
        for a in &self.assertions {
            if a.assertion.get_ctx() != &active {
                return Err(format!("assertion '{}' belongs to another Z3 context", a.id).into());
            }
            if a.id.trim().is_empty() || !ids.insert(a.id.clone()) {
                return Err(format!("empty or duplicate tracked assertion '{}'", a.id).into());
            }
        }
        Ok(ids)
    }

    fn expired(&self, started: Instant) -> bool {
        self.config
            .timeout_ms
            .is_some_and(|ms| started.elapsed().as_millis() >= u128::from(ms))
    }

    // Set parameters immediately before checking. Zero means unlimited in
    // Z3, so an exhausted shared budget must never be forwarded as zero.
    pub(super) fn query(
        &self,
        solver: &Solver,
        started: Instant,
        assumptions: Maybe<&[z3::ast::Bool]>,
    ) -> Result<CoreCheck, Text> {
        let mut params = z3::Params::new();
        if assumptions.is_some() {
            params.set_bool("unsat_core", true);
        }
        if let Some(ms) = self.config.timeout_ms {
            let remaining = u128::from(ms).saturating_sub(started.elapsed().as_millis());
            if remaining == 0 {
                return Ok(CoreCheck::Timeout);
            }
            params.set_u32("timeout", remaining.min(u128::from(u32::MAX)) as u32);
        }
        solver
            .set_params(&params)
            .map_err(|err| Text::from(format!("Z3 parameters: {err}")))?;
        let result = match assumptions {
            Some(literals) => solver.check_assumptions(literals),
            None => solver.check(),
        };
        // Solver timeouts are cooperative. A late final deletion cannot certify a core.
        Ok(match result {
            SatResult::Sat | SatResult::Unsat if self.expired(started) => CoreCheck::Timeout,
            SatResult::Sat => CoreCheck::Sat,
            SatResult::Unsat => CoreCheck::Unsat,
            SatResult::Unknown => {
                SolverStop::from_z3(solver.get_reason_unknown().as_deref()).into()
            }
        })
    }

    fn check_formulas(
        &self,
        started: Instant,
        include: impl Fn(&TrackedAssertion) -> bool,
    ) -> Result<CoreCheck, Text> {
        if self.expired(started) {
            return Ok(CoreCheck::Timeout);
        }
        let solver = Solver::new();
        for assertion in self.assertions.iter().filter(|a| include(a)) {
            solver.assert(&assertion.assertion);
        }
        self.query(&solver, started, None)
    }

    // A SAT deletion stays SAT after subsequent removals. A single ordered
    // pass therefore suffices. A separate pass verifies the final set.
    pub(super) fn shrink(
        &self,
        ids: &mut Set<Text>,
        started: Instant,
    ) -> Result<Maybe<Irreducibility>, Text> {
        if !self.config.minimize {
            return Ok(Some(Irreducibility::NotRequested));
        }
        if self.config.quick_extraction {
            return Ok(Some(Irreducibility::SkippedQuick));
        }
        if self.config.max_iterations == 0 {
            return Ok(Some(Irreducibility::IterationLimit));
        }
        for a in &self.assertions {
            if !ids.contains(&a.id) {
                continue;
            }
            match self.check_formulas(started, |b| b.id != a.id && ids.contains(&b.id))? {
                CoreCheck::Unsat => {
                    ids.remove(&a.id);
                }
                CoreCheck::Sat => {}
                stop => {
                    return Err(
                        format!("Core minimization stopped omitting '{}': {stop:?}", a.id).into(),
                    );
                }
            }
        }
        Ok(None)
    }

    pub(super) fn recheck(
        &self,
        chosen: &Set<Text>,
        negated_goal: Maybe<&str>,
        started: Instant,
        skipped: Maybe<Irreducibility>,
    ) -> Result<CoreAudit, Text> {
        let ids: List<_> = self
            .assertions
            .iter()
            .filter(|a| chosen.contains(&a.id))
            .map(|a| a.id.clone())
            .collect();
        let sufficiency = self.check_formulas(started, |a| chosen.contains(&a.id))?;
        let hypotheses = negated_goal
            .map(|goal| self.check_formulas(started, |a| a.id.as_str() != goal))
            .transpose()?;
        let mut deletions = List::new();
        let irreducibility = match &sufficiency {
            CoreCheck::Sat => Irreducibility::Insufficient,
            CoreCheck::Unsat if !ids.is_empty() => {
                if let Some(reason) = skipped {
                    reason
                } else {
                    let mut outcome = Irreducibility::Confirmed;
                    for id in &ids {
                        let remaining = self
                            .check_formulas(started, |a| a.id != *id && chosen.contains(&a.id))?;
                        match &remaining {
                            CoreCheck::Sat => {}
                            CoreCheck::Unsat => outcome = Irreducibility::Redundant,
                            _ if outcome != Irreducibility::Redundant => {
                                outcome = Irreducibility::Unknown
                            }
                            _ => {}
                        }
                        deletions.push(DeletionCheck {
                            omitted: id.clone(),
                            remaining,
                        });
                    }
                    outcome
                }
            }
            _ => Irreducibility::Unknown,
        };
        Ok(CoreAudit {
            ids,
            sufficiency,
            irreducibility,
            deletions,
            negated_goal: negated_goal.map(Text::from),
            hypotheses,
        })
    }
}
