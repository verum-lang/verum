//! One native judgment over the disjoint sum of actual segment carriers.
//! Its constructors take the local owner as a typed argument, so a proof
//! for one block cannot be silently used at another block of equal width.
use crate::{
    Checked, Error, Evidence, Manifest, Pair, Plan, Result, Verdict, digest,
    judgment::{bind, truth, value},
};
use verum_common::List;
use verum_proof::{
    admission::{self, Judgment},
    proof_checker::{Certificate, DataConstructor, DataField, Level, Term},
};
use verum_source_proof::finite::boolean;
mod tables;
pub(crate) use tables::share_lambda;

/// A complete replay and the independently admitted global statement.
/// Inspect the statement and term together. The manifest alone is not a proof.
#[derive(Debug)]
pub struct Composition {
    checked: Checked,
    judgment: Judgment,
    native: admission::Report,
    shared_predicates: usize,
}

impl Composition {
    pub fn checked(&self) -> &Checked {
        &self.checked
    }

    pub fn judgment(&self) -> &Judgment {
        &self.judgment
    }

    pub fn native(&self) -> &admission::Report {
        &self.native
    }

    /// Number of local predicate definitions factored out of the proof
    /// before its single native replay. Zero retains the literal cases.
    pub fn shared_predicates(&self) -> usize {
        self.shared_predicates
    }
}

impl Plan<'_> {
    /// Replay the submitted manifest against the original event, then check
    /// a single proof. Success proves ∀u:Union. F(u)=true. A counterexample
    /// proves F(C_j(k))=false at the first reported (block, local) witness.
    /// F is the dependent dispatch to the unreduced contract predicates.
    /// Native resource limits apply to this additional judgment in full.
    pub fn compose(&self, pair: &Pair, expected: &Manifest) -> Result<Composition> {
        let mut parts = Parts::default();
        let checked = self.run(pair, Some(expected), |e| parts.add(e))?;
        // Select an encoding before admission. No rejected term is retried.
        let (mut judgment, mut shared_predicates, mut bytes) = parts.encode(&checked)?;
        if bytes.len() > admission::MAX_BYTES && !parts.compact {
            parts.compact_tables()?;
            (judgment, shared_predicates, bytes) = parts.encode(&checked)?;
        }
        if bytes.len() > admission::MAX_BYTES {
            return Err(Error::Exhausted("composition_bytes".into()));
        }
        let native = pair.admit(&bytes)?;
        Ok(Composition {
            checked,
            judgment,
            native,
            shared_predicates,
        })
    }
}

// Each original closed case has the form "let q = p_j in induction".
// Share the *same* p_j with dispatch. No change to the induction body,
// no substitution under it and no oracle about the value of p_j.
fn factor(proof: &mut Term) -> Result<usize> {
    let Term::Let { value, body } = proof else {
        return Err(Error::EvidenceMismatch);
    };
    let (Term::Lam(_, dispatch), Term::Lam(_, induction)) = (value.as_mut(), body.as_mut()) else {
        return Err(Error::EvidenceMismatch);
    };
    let (
        Term::Induct {
            cases: predicates, ..
        },
        Term::Induct { cases, .. },
    ) = (dispatch.as_mut(), induction.as_mut())
    else {
        return Err(Error::EvidenceMismatch);
    };
    let n = predicates.len();
    if n == 0 || n != cases.len() {
        return Err(Error::EvidenceMismatch);
    }
    if n >= admission::MAX_DEPTH {
        return Err(Error::Exhausted("structural_limit".into()));
    }
    let mut definitions = List::new();
    for (j, (p, case)) in predicates.iter_mut().zip(cases).enumerate() {
        let Term::Let { value, .. } = case else {
            return Err(Error::EvidenceMismatch);
        };
        if value.as_ref() != p {
            return Err(Error::EvidenceMismatch);
        }
        // Outside dispatch: p_0 ... p_(n-1). Each branch of dispatch
        // lies under one lambda. The induction also binds dispatch itself.
        definitions.push(std::mem::replace(p, Term::var(n - j)));
        **value = Term::var(n - j + 1);
    }
    let body = std::mem::replace(proof, Term::var(0));
    *proof = definitions
        .into_iter()
        .rev()
        .fold(body, |body, p| bind(p, body));
    Ok(n)
}

#[derive(Default)]
struct Parts {
    predicates: List<Term>,
    domains: List<Term>,
    terms: List<Term>,
    bytes: usize,
    compact: bool,
}

impl Parts {
    fn encode(&self, checked: &Checked) -> Result<(Judgment, usize, List<u8>)> {
        let mut judgment = self.finish(checked)?;
        // Counting bytes alone misses the node cost of each copy. Share
        // the proof predicates as well whenever sharing the tables.
        let positive = checked.verdict() == &Verdict::Valid;
        if !positive || !self.compact {
            let bytes = serde_json::to_vec(&judgment).map_err(|_| Error::EvidenceMismatch)?;
            if !positive || bytes.len() <= admission::MAX_BYTES {
                return Ok((judgment, 0, bytes.into()));
            }
        }
        let shared = factor(&mut judgment.certificate.term)?;
        let bytes = serde_json::to_vec(&judgment).map_err(|_| Error::EvidenceMismatch)?;
        Ok((judgment, shared, bytes.into()))
    }

    fn compact_tables(&mut self) -> Result<()> {
        self.compact = true;
        self.bytes = 0;
        for (predicate, proof) in self.predicates.iter_mut().zip(self.terms.iter_mut()) {
            tables::share(predicate, proof)?;
            self.bytes += predicate_bytes(predicate)?;
        }
        Ok(())
    }

    // Called only after the exact reference statement and its original
    // proof have passed the two workers and the stored segment matched.
    fn add(&mut self, e: &Evidence) -> Result<()> {
        let mismatch = Error::EvidenceMismatch;
        let (proof, application) = if e.segment.counterexample.is_some() {
            let witness = e
                .report
                .counterexample
                .as_ref()
                .ok_or(Error::EvidenceMismatch)?;
            let Term::Id { lhs, .. } = &witness.judgment.statement else {
                return Err(mismatch);
            };
            (&witness.judgment, lhs.as_ref())
        } else {
            let verified = e.report.judgment.as_ref().ok_or(Error::EvidenceMismatch)?;
            (verified, &verified.statement)
        };
        let Term::Let { value, .. } = application else {
            return Err(mismatch);
        };
        let Term::Lam(domain, _) = value.as_ref() else {
            return Err(mismatch);
        };
        if self.domains.len() != e.segment.bounds.ordinal {
            return Err(mismatch);
        }
        // Both copies of the statement must contain every predicate, even
        // on a negative event. Bound retained work before cloning more terms.
        let mut predicate = value.as_ref().clone();
        let mut term = proof.certificate.term.clone();
        if !self.compact {
            let size = predicate_bytes(&predicate)?;
            if self.bytes + size > admission::MAX_BYTES {
                self.compact_tables()?;
            } else {
                self.bytes += size;
            }
        }
        if self.compact {
            tables::share(&mut predicate, &mut term)?;
            self.bytes += predicate_bytes(&predicate)?;
        }
        if self.bytes > admission::MAX_BYTES {
            return Err(Error::Exhausted("composition_bytes".into()));
        }
        self.domains.push(domain.as_ref().clone());
        self.predicates.push(predicate);
        self.terms.push(term);
        Ok(())
    }

    fn finish(&self, checked: &Checked) -> Result<Judgment> {
        if self.domains.is_empty() || self.domains.len() != checked.manifest().segments.len() {
            return Err(Error::EvidenceMismatch);
        }
        let carrier = Term::Data {
            name: format!("gst-owner-sum/1:{}", digest(checked.manifest())?),
            level: Level::Concrete(0),
            indices: Default::default(),
            constructors: self
                .domains
                .iter()
                .map(|domain| DataConstructor {
                    fields: vec![DataField::Value(Box::new(domain.clone()))],
                    indices: Default::default(),
                })
                .collect(),
        };
        let (v, app, lam, eq) = (Term::var, Term::app, Term::lam, Term::id_ty);
        let dispatch = Term::lam(
            carrier.clone(),
            Term::Induct {
                scrutinee: Box::new(v(0)),
                motive: Box::new(lam(carrier.clone(), boolean())),
                cases: self.predicates.iter().cloned().collect(),
            },
        );
        let (statement, term) = match checked.verdict() {
            Verdict::Valid => {
                let at = |depth| eq(boolean(), app(v(depth), v(0)), truth(true));
                let statement = bind(dispatch.clone(), Term::pi(carrier.clone(), at(1)));
                // The motive sits below both the global lambda and its own
                // binder. Its constructor cases are the exact local proofs.
                let proof = lam(
                    carrier.clone(),
                    Term::Induct {
                        scrutinee: Box::new(v(0)),
                        motive: Box::new(lam(carrier, at(2))),
                        cases: self.terms.iter().cloned().collect(),
                    },
                );
                (statement, bind(dispatch, proof))
            }
            Verdict::Invalid { ordinal, local, .. } => {
                let owner = Term::Construct {
                    data: Box::new(carrier),
                    constructor: *ordinal,
                    args: vec![value(&self.domains[*ordinal], *local)],
                };
                let failure = eq(boolean(), app(v(0), owner), truth(false));
                (bind(dispatch, failure), self.terms[*ordinal].clone())
            }
        };
        Ok(Judgment {
            profile: admission::PROFILE.into(),
            certificate: Certificate {
                claimed_type: statement.clone(),
                term,
                metadata: Default::default(),
            },
            statement,
        })
    }
}

fn predicate_bytes(term: &Term) -> Result<usize> {
    serde_json::to_vec(term)
        .map(|bytes| bytes.len().saturating_mul(2))
        .map_err(|_| Error::EvidenceMismatch)
}
