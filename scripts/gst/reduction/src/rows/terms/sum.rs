//! One logical statement over the very sum used in Plan::compose.
//! Its proof consumes the entire prior judgment at its original type.
use super::{Arm, Rules, Site, T, arm, close, eliminate, universe, v, void};
use crate::{
    Composition, Error, Manifest, Pair, Plan, Result, Verdict,
    compose::share_lambda,
    digest,
    judgment::{bind, value},
};
use verum_common::List;
use verum_proof::{
    admission::{self, Judgment, Report},
    proof_checker::DataField,
};

/// A freshly checked Boolean composition and the logical consequence
/// proved from it. A refutation concerns the first recorded sum point.
#[derive(Debug)]
pub struct RowComposition {
    composition: Composition,
    judgment: Judgment,
    native: Report,
}

impl RowComposition {
    pub fn composition(&self) -> &Composition {
        &self.composition
    }

    pub fn judgment(&self) -> &Judgment {
        &self.judgment
    }

    pub fn native(&self) -> &Report {
        &self.native
    }
}

pub(super) fn inject(carrier: &T, ordinal: usize, local: T) -> T {
    T::Construct {
        data: Box::new(carrier.clone()),
        constructor: ordinal,
        args: [local].into_iter().collect(),
    }
}

fn exhausted() -> Error {
    Error::Exhausted("row_composition_bytes".into())
}

// Count disjoint subterms before accumulating arms. The exact final wire
// length also includes the surrounding binders and the admission envelope.
struct Budget(usize);
impl Budget {
    fn charge(&mut self, t: &T, count: usize) -> Result<()> {
        let n = serde_json::to_vec(t)
            .map_err(|_| Error::EvidenceMismatch)?
            .len();
        self.0 = self
            .0
            .checked_sub(n.saturating_mul(count))
            .ok_or_else(exhausted)?;
        Ok(())
    }
}

impl Plan<'_> {
    /// Prove ∀u. Row(u) or Row(witness) → Void by applying the logical
    /// rules to the independently admitted Boolean sum. A lower byte
    /// ceiling applies to the new judgment only. Neither a partial event
    /// nor a failed admission produces a RowComposition.
    pub fn compose_rows(
        &self,
        pair: &Pair,
        expected: &Manifest,
        max_judgment_bytes: usize,
    ) -> Result<RowComposition> {
        let limit = max_judgment_bytes.min(admission::MAX_BYTES);
        let composition = self.compose(pair, expected)?;
        let judgment = self.logical_sum(pair, &composition, Budget(limit))?;
        let bytes = serde_json::to_vec(&judgment).map_err(|_| Error::EvidenceMismatch)?;
        if bytes.len() > limit {
            return Err(exhausted());
        }
        let native = pair.admit(&bytes)?;
        Ok(RowComposition {
            composition,
            judgment,
            native,
        })
    }

    fn logical_sum(
        &self,
        pair: &Pair,
        composition: &Composition,
        mut budget: Budget,
    ) -> Result<Judgment> {
        let post = composition.judgment();
        let checked = composition.checked();
        let segments = &checked.manifest().segments;
        let T::Let {
            value: dispatch, ..
        } = &post.statement
        else {
            return Err(Error::EvidenceMismatch);
        };
        let T::Lam(domain, _) = dispatch.as_ref() else {
            return Err(Error::EvidenceMismatch);
        };
        let carrier = domain.as_ref();
        let T::Data { constructors, .. } = carrier else {
            return Err(Error::EvidenceMismatch);
        };
        if constructors.len() != segments.len() || constructors.is_empty() {
            return Err(Error::EvidenceMismatch);
        }
        let failed = match checked.verdict() {
            Verdict::Valid => None,
            Verdict::Invalid { ordinal, local, .. } => Some((*ordinal, *local)),
        };
        // Both statements include the dispatch (two carrier binders)
        // and one owner domain or constructor. The successful proof
        // includes another dispatch and two binders for the induction.
        let positive = failed.is_none();
        budget.charge(&post.statement, 1)?;
        budget.charge(&post.certificate.term, 1)?;
        budget.charge(carrier, if positive { 10 } else { 6 })?;
        let rules = Rules::load(pair)?;
        let rule = if positive {
            &rules.positive
        } else {
            &rules.negative
        };
        for premise in [rule, &rules.live] {
            budget.charge(&premise.statement, 1)?;
            budget.charge(&premise.certificate.term, 1)?;
        }
        let mut predicates = List::new();
        let mut proofs = List::new();
        let mut refutation = None;
        for (j, (segment, ctor)) in segments.iter().zip(constructors).enumerate() {
            // Rebuild from the event, not from the Boolean proof. Neither
            // its compact representation nor predicate sharing affects this.
            let request = self.request(j)?;
            if digest(&request)? != segment.request_sha256 {
                return Err(Error::EvidenceMismatch);
            }
            let source = self.reference_goal(j, &request, segment.counterexample)?;
            let site = match failed {
                None => Some(Site::Summand(carrier, j)),
                Some((which, _)) if which == j => Some(Site::Counterexample),
                _ => None,
            };
            let Arm {
                owner,
                target,
                derived,
            } = arm(self.event, &source.function, site)?;
            if !matches!(ctor.fields.as_slice(),[DataField::Value(d)] if d.as_ref()==&owner) {
                return Err(Error::EvidenceMismatch);
            }
            let mut predicate = T::lam(owner.clone(), target);
            share_lambda(&mut predicate)?;
            budget.charge(&predicate, if positive { 3 } else { 2 })?;
            predicates.push(predicate);
            if let Some(body) = derived {
                if let Some((_, k)) = failed {
                    if segment.counterexample != Some(k) {
                        return Err(Error::EvidenceMismatch);
                    }
                    let index = value(&owner, k);
                    budget.charge(&body, 1)?;
                    budget.charge(&index, 3)?;
                    refutation = Some((inject(carrier, j, index.clone()), bind(index, body)));
                } else {
                    let mut proof = T::lam(owner, body);
                    share_lambda(&mut proof)?;
                    budget.charge(&proof, 1)?;
                    proofs.push(proof);
                }
            }
        }
        let rows = T::lam(
            carrier.clone(),
            eliminate(v(0), T::lam(carrier.clone(), universe()), predicates),
        );
        let (statement, term) = if positive {
            let statement = bind(rows.clone(), T::pi(carrier.clone(), T::app(v(1), v(0))));
            // The motive uses the exact same indexed proposition as the
            // statement. Each case applies post at its own constructor.
            let motive = T::lam(carrier.clone(), T::app(v(2), v(0)));
            let proof = T::lam(carrier.clone(), eliminate(v(0), motive, proofs));
            (statement, bind(rows, proof))
        } else {
            let (point, proof) = refutation.ok_or(Error::EvidenceMismatch)?;
            (bind(rows, T::pi(T::app(v(0), point), void())), proof)
        };
        Ok(close(rule, &rules.live, post, statement, term))
    }
}
