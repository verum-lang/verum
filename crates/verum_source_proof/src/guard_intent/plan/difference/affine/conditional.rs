//! One selection with a flat Boolean guard and two additive Int branches.
//! A violation of P -> C requires the body guard, P, and the denial of C.
//! If the residual is outside differences, a proof that guard AND P is
//! impossible suffices. An activation model alone proves no violation.
//! For a separate, independently bound point every variable is fixed, so
//! the residual can be evaluated exactly. No point can prove an all-input VC.
use super::super::symbolic::clauses::{self, Rows};
use super::{
    Arm, Atom, Conclusion, Failure, IntOp, Linear, List, MAX_BYTES, Manifest, Maybe, Op, Primitive,
    Request, Result, Selection, Selector, Serialize, Sort, Term, Text, budget, comparison,
    complement, fixed_rows, wire,
};

pub mod violation;

#[derive(Clone, Copy, Serialize)]
pub enum Scope<'a> {
    All,
    Point(&'a [i64]),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Query {
    Domain,
    Violation(Arm),
    Inactive(Arm),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    NoViolationInDomain,
    NoViolationAtPoint,
    EmptyDomain,
    OutsideDomain,
    Counterexample {
        slot: usize,
        component: usize,
        arm: Arm,
        point_result: Maybe<i128>,
    },
}

#[derive(Clone, Copy)]
pub struct Submission<'a> {
    pub selector: Selector<'a>,
    pub domain: &'a [u8],
    /// Then, Else in verifier order. Empty only on checked domain exclusion.
    pub arms: &'a [&'a [u8]],
}

#[derive(Debug, PartialEq, Eq)]
pub struct Rejection {
    pub ordinal: usize,
    pub query: Maybe<Query>,
    pub error: Failure,
}

struct Target<'a> {
    selector: Selector<'a>,
    antecedent: Rows,
    denial: [Maybe<(Text, Atom)>; 2],
}

impl Target<'_> {
    fn queries(&self) -> [Query; 3] {
        let goal = |i: usize, arm| {
            if self.denial[i].is_some() {
                Query::Violation(arm)
            } else {
                Query::Inactive(arm)
            }
        };
        [Query::Domain, goal(0, Arm::Then), goal(1, Arm::Else)]
    }
}

pub struct Split<'a> {
    plan: &'a super::Plan,
    prefix: Manifest,
    variables: List<(&'a str, Sort)>,
    premises: Rows,
    fixed: List<(Text, Atom)>,
    conditions: [Rows; 2],
    values: Maybe<[i128; 2]>,
    targets: List<Target<'a>>,
}

fn denial(
    difference: &Linear,
    op: IntOp,
    body: &Linear,
    scope: Scope<'_>,
    id: &str,
) -> Result<Maybe<(Text, Atom)>> {
    let reduced = difference.substitute(body)?;
    let atom = match scope {
        Scope::Point(args) => {
            let actual =
                i64::try_from(reduced.evaluate(args)?).map_err(|_| Failure::ArithmeticRange)?;
            comparison(op, Term::Int(actual), Term::Int(0)).map_err(Failure::Source)?
        }
        Scope::All => match reduced.atom(op) {
            Ok(atom) => atom,
            Err(Failure::NotDifference) => return Ok(None),
            Err(e) => return Err(e),
        },
    };
    Ok(Some((format!("deny:{id}:0").into(), complement(atom))))
}

impl<'a> Split<'a> {
    pub fn from_selection(selection: Selection<'a>, scope: Scope<'_>) -> Result<Self> {
        let plan = selection.plan();
        let index = super::super::integer_domain(plan).map_err(Failure::Source)?;
        let n = usize::from(index);
        if n == 0 {
            return Err(Failure::Unsupported);
        }
        let definition = plan.context.result_equals.postfix.as_slice();
        let Some((&Op::Integer(IntOp::Select), mut rest)) = definition.split_last() else {
            return Err(Failure::Unsupported);
        };
        budget(definition.len(), n)?;
        super::require_additive(plan)?;
        let no = Linear::read(&mut rest, n, false)?;
        let yes = Linear::read(&mut rest, n, false)?;
        let conditions = clauses::polarity_pair(rest, index).map_err(Failure::Source)?;
        let premises = clauses::premises(plan, index).map_err(Failure::Source)?;
        let variables = plan
            .context
            .parameters
            .iter()
            .map(|(k, _)| (k.as_str(), Sort::Int))
            .collect();
        let mut fixed = List::new();
        let values = match scope {
            Scope::All => None,
            Scope::Point(args) => {
                if args.len() != n {
                    return Err(Failure::Missing);
                }
                for (i, (&v, (_, ty))) in args.iter().zip(&plan.context.parameters).enumerate() {
                    if *ty == Primitive::Bool && !matches!(v, 0 | 1) {
                        return Err(Failure::Unsupported);
                    }
                    fixed.push((
                        format!("argument:{i}").into(),
                        Atom::Eq(Term::Var(i as u16), Term::Int(v)),
                    ));
                }
                Some([yes.evaluate(args)?, no.evaluate(args)?])
            }
        };
        let mut targets = List::new();
        let mut work = definition.len();
        for (slot, clause) in plan.ensures.iter().enumerate() {
            if clause.conjuncts.is_empty() {
                return Err(Failure::Missing);
            }
            for (component, leaf) in clause.conjuncts.iter().enumerate() {
                let id = leaf.id.as_str();
                let expression = leaf.formula.postfix.as_slice();
                work = work.saturating_add(expression.len());
                budget(work, n)?;
                let (conditional, mut rest) = match expression.split_last() {
                    Some((&Op::Implies, tail)) => (true, tail),
                    _ => (false, expression),
                };
                let (op, difference) = Linear::comparison(&mut rest, n, true)?;
                let antecedent = if conditional {
                    clauses::antecedent(rest, index, id).map_err(Failure::Source)?
                } else if rest.is_empty() {
                    Rows::default()
                } else {
                    return Err(Failure::Unsupported);
                };
                targets.push(Target {
                    selector: Selector {
                        slot,
                        component,
                        id,
                    },
                    antecedent,
                    denial: [
                        denial(&difference, op, &yes, scope, id)?,
                        denial(&difference, op, &no, scope, id)?,
                    ],
                });
            }
        }
        if targets.is_empty() {
            return Err(Failure::Missing);
        }
        let mut prefix =
            Manifest::start(plan, "verum-int-affine-selection/1").map_err(Failure::Source)?;
        prefix.element(scope).map_err(Failure::Source)?;
        Ok(Self {
            plan,
            prefix,
            variables,
            premises,
            fixed,
            conditions,
            values,
            targets,
        })
    }

    pub fn obligations(&self) -> impl ExactSizeIterator<Item = (Selector<'a>, [Query; 3])> + '_ {
        self.targets.iter().map(|t| (t.selector, t.queries()))
    }

    /// Query and addresses are bound even when two sets of premises coincide.
    pub fn with_request<T>(
        &self,
        ordinal: usize,
        query: Query,
        receive: impl FnOnce(Request<'_>) -> T,
    ) -> Result<T> {
        let target = self.targets.get(ordinal).ok_or(Failure::Missing)?;
        let position = target
            .queries()
            .iter()
            .position(|&q| q == query)
            .ok_or(Failure::Missing)?;
        let mut rows: List<_> = self
            .premises
            .iter()
            .chain(fixed_rows(self.fixed.as_slice()))
            .collect();
        if position > 0 {
            let i = position - 1;
            rows.extend(self.conditions[i].iter());
            rows.extend(target.antecedent.iter());
            if let Some(last) = &target.denial[i] {
                rows.extend(fixed_rows(std::slice::from_ref(last)));
            }
        }
        let mut prefix = self.prefix.clone();
        prefix.element(target.selector).map_err(Failure::Source)?;
        Ok(receive(Request {
            source_manifest_sha256: prefix.finish(query).map_err(Failure::Source)?,
            variables: self.variables.as_slice(),
            rows: rows.as_slice(),
        }))
    }

    /// Replay a complete inventory even after a counterexample. A Boolean bit
    /// outside 0/1, an extra arm, or missing evidence cannot grant clearance.
    pub fn replay(&self, submitted: &[Submission<'_>]) -> std::result::Result<Outcome, Rejection> {
        if submitted.len() > self.targets.len() {
            return Err(Rejection {
                ordinal: self.targets.len(),
                query: None,
                error: Failure::Trailing,
            });
        }
        if submitted.len() < self.targets.len() {
            // Attribute a gap only for a strict ordered subsequence of the
            // approved selectors. Otherwise report the first divergence.
            let ordinal = self
                .targets
                .iter()
                .zip(submitted)
                .position(|(target, packet)| target.selector != packet.selector)
                .unwrap_or(submitted.len());
            let mut rest = self.targets.iter().skip(ordinal);
            let ordered = submitted[ordinal..]
                .iter()
                .all(|packet| rest.any(|target| target.selector == packet.selector));
            return Err(Rejection {
                ordinal,
                query: None,
                error: if ordered {
                    Failure::Missing
                } else {
                    Failure::TraceMismatch
                },
            });
        }
        let mut left = MAX_BYTES;
        let mut empty = None;
        let mut outcome = if self.values.is_some() {
            Outcome::NoViolationAtPoint
        } else {
            Outcome::NoViolationInDomain
        };
        for (ordinal, (target, packet)) in self.targets.iter().zip(submitted).enumerate() {
            let reject = |query, error| Rejection {
                ordinal,
                query,
                error,
            };
            if target.selector != packet.selector {
                return Err(reject(None, Failure::TraceMismatch));
            }
            let mut check = |query, bytes: &[u8]| {
                left = left
                    .checked_sub(bytes.len())
                    .ok_or_else(|| reject(Some(query), Failure::ResourceExhausted))?;
                self.with_request(ordinal, query, |request| wire::replay(request, bytes))
                    .map_err(|e| reject(Some(query), e))?
                    .map_err(|cause| reject(Some(query), Failure::Packet(cause)))
            };
            let unsat = check(Query::Domain, packet.domain)? == Conclusion::Unsat;
            if empty.replace(unsat).is_some_and(|e| e != unsat) {
                return Err(reject(Some(Query::Domain), Failure::TraceMismatch));
            }
            if unsat {
                if !packet.arms.is_empty() {
                    return Err(reject(None, Failure::Trailing));
                }
                outcome = if self.values.is_some() {
                    Outcome::OutsideDomain
                } else {
                    Outcome::EmptyDomain
                };
                continue;
            }
            let [_, yes, no] = target.queries();
            match packet.arms {
                [] => return Err(reject(Some(yes), Failure::Missing)),
                [only] => {
                    // A lone Else packet fails the Then binding. Attribute
                    // a missing Else only after confirming the prefix.
                    check(yes, only)?;
                    return Err(reject(Some(no), Failure::Missing));
                }
                [_, _] => {}
                _ => return Err(reject(None, Failure::Trailing)),
            }
            for (i, query) in [yes, no].into_iter().enumerate() {
                if check(query, packet.arms[i])? == Conclusion::Unsat {
                    continue;
                }
                let Query::Violation(arm) = query else {
                    // The implication is activated, but the residual has no
                    // checked difference encoding. No verdict in either direction.
                    return Err(reject(Some(query), Failure::NotDifference));
                };
                if !matches!(outcome, Outcome::Counterexample { .. }) {
                    outcome = Outcome::Counterexample {
                        slot: target.selector.slot,
                        component: target.selector.component,
                        arm,
                        point_result: self.values.map(|pair| pair[i]),
                    };
                }
            }
        }
        Ok(outcome)
    }
}
