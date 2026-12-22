//! Optional, independent proof of inhabitation for a finite contract.
//!
//! A verified implication says nothing about the existence of an input.
//! Search only proposes a tuple. Both positive and negative conclusions
//! require their own closed judgment, accepted by both native checkers.
use super::{
    PROFILE, Result, abstract_over, boolean, choose, elaborate, input_cases, proof, truth,
};
use crate::{SourceBinding, SourceRequest, scoped::Error};
use verum_common::{List, Maybe, span::FileId};
use verum_proof::{
    admission::{self, Judgment, ReplayOutcome},
    proof_checker::{Certificate, Term},
    proof_checker_nbe as nbe,
};

pub(crate) struct Precondition {
    pub domains: List<Term>,
    pub predicate: Term,
}

/// There is no separate precondition proof for an unconditional contract.
/// A zero-argument witness has an empty tuple and still needs a proof.
#[derive(Debug, serde::Serialize, serde::Deserialize)]
#[serde(tag = "status", rename_all = "snake_case", deny_unknown_fields)]
pub enum Outcome {
    Unconditional,
    Inhabited {
        arguments: List<Term>,
        #[serde(rename = "judgment")]
        proof: Judgment,
        native: admission::Report,
        judgment_sha256: verum_common::Text,
    },
    Empty {
        #[serde(rename = "judgment")]
        proof: Judgment,
        native: admission::Report,
        judgment_sha256: verum_common::Text,
    },
    Inconclusive {
        diagnostic: admission::Diagnostic,
    },
}

/// Constructed only after admission. The original judgment retains all
/// helper contracts and guarded call obligations.
#[derive(Debug)]
pub struct Checked {
    source: SourceBinding,
    contract: Judgment,
    outcome: Outcome,
}

impl Checked {
    pub fn source(&self) -> &SourceBinding {
        &self.source
    }
    pub fn contract(&self) -> &Judgment {
        &self.contract
    }
    pub fn outcome(&self) -> &Outcome {
        &self.outcome
    }
}

fn unknown(message: impl Into<verum_common::Text>) -> Error {
    Error::Inconclusive {
        code: "finite_reachability_limit",
        message: message.into().into(),
    }
}

pub(super) fn admit(
    certificate: Certificate,
) -> Result<(Judgment, admission::Report, verum_common::Text)> {
    let judgment = Judgment {
        profile: admission::PROFILE.into(),
        statement: certificate.claimed_type.clone(),
        certificate,
    };
    let bytes =
        serde_json::to_vec(&judgment).map_err(|_| unknown("cannot encode finite evidence"))?;
    let report = admission::replay(&bytes);
    if !report.is_consistent() {
        return Err(unknown("inconsistent native evidence report"));
    }
    if report.outcome != ReplayOutcome::Accepted {
        let diagnostic = report.diagnostic.expect("consistent refusal");
        let message = format!("{}: {}", diagnostic.code, diagnostic.message);
        return Err(match report.outcome {
            ReplayOutcome::Rejected => Error::Rejected(message),
            ReplayOutcome::Unsupported => Error::Unsupported(message),
            _ => unknown(message),
        });
    }
    Ok((judgment, report, crate::sha256(&bytes).into()))
}

/// Parse and elaborate once. As for finite source replay, use a bounded
/// worker for untrusted inputs. Failure to admit the contract, exhaustion
/// and failed proof attempts never establish emptiness.
pub fn check(request: &SourceRequest) -> Result<Checked> {
    if request.profile != PROFILE {
        return Err(Error::Unsupported("finite source profile required".into()));
    }
    if request.source.len() > admission::MAX_BYTES {
        return Err(unknown("finite source exceeds its input budget"));
    }
    let module = verum_fast_parser::FastParser::new()
        .parse_module_str(&request.source, FileId::new(0))
        .map_err(|_| Error::Rejected("source parse error".into()))?;
    let artifact = elaborate(&request.source, &module, &request.declaration)?;
    let (contract, _, _) = admit(artifact.certificate)?;
    let outcome = match artifact.precondition {
        Some(precondition) => precondition.prove()?,
        None => Outcome::Unconditional,
    };
    Ok(Checked {
        source: artifact.source,
        contract,
        outcome,
    })
}

impl Precondition {
    fn prove(self) -> Result<Outcome> {
        let domains = self.domains.as_slice();
        let cases = input_cases(domains)?;
        if cases > proof::MAX_LEAVES || domains.len() > proof::MAX_PARAMETERS {
            return Err(unknown("finite precondition exceeds the induction budget"));
        }
        if let Some(arguments) = self.find(cases, true)? {
            let claimed_type = self.witness_type();
            let term = arguments
                .iter()
                .rev()
                .fold(Term::refl(truth(true)), |body, arg| {
                    Term::pair(arg.clone(), body)
                });
            let (proof, native, judgment_sha256) = admit(Certificate {
                term,
                claimed_type,
                metadata: Default::default(),
            })?;
            return Ok(Outcome::Inhabited {
                arguments,
                proof,
                native,
                judgment_sha256,
            });
        }

        // No search result is itself evidence. Prove the exact negated
        // predicate at every constructor via the finite induction generator.
        let predicate = self.negation();
        let (proof, native, judgment_sha256) =
            admit(proof::certificate(domains, &predicate, &boolean())?)?;
        Ok(Outcome::Empty {
            proof,
            native,
            judgment_sha256,
        })
    }

    // The predicate is closed. Only its arguments are open in the new telescope.
    fn application(&self) -> Term {
        (0..self.domains.len())
            .rev()
            .fold(self.predicate.clone(), |f, i| Term::app(f, Term::var(i)))
    }

    fn witness_type(&self) -> Term {
        self.domains.iter().rev().fold(
            Term::id_ty(boolean(), self.application(), truth(true)),
            |body, ty| Term::sigma(ty.clone(), body),
        )
    }

    fn negation(&self) -> Term {
        let negated = choose(self.application(), boolean(), truth(false), truth(true));
        abstract_over(self.domains.as_slice(), negated)
    }

    pub(super) fn find(&self, cases: usize, expected: bool) -> Result<Maybe<List<Term>>> {
        let domains = self.domains.as_slice();
        let arities = domains
            .iter()
            .map(proof::constructors)
            .collect::<Result<List<_>>>()?;
        let env = nbe::Env::new();
        let predicate = nbe::eval(&self.predicate, &env);
        let target = nbe::eval(&truth(expected), &env);
        for index in 0..cases {
            let mut remaining = cases;
            let mut result = predicate.clone();
            let mut arguments = List::with_capacity(domains.len());
            for (domain, &arity) in domains.iter().zip(&arities) {
                remaining /= arity;
                let argument = proof::value(domain, index / remaining % arity);
                result = nbe::apply_value(result, nbe::eval(&argument, &env));
                arguments.push(argument);
            }
            if nbe::def_eq(&result, &target, 0) {
                return Ok(Some(arguments));
            }
        }
        Ok(None)
    }
}

pub(crate) fn report(precondition: Maybe<Precondition>) -> Outcome {
    let Some(precondition) = precondition else {
        return Outcome::Unconditional;
    };
    precondition.prove().unwrap_or_else(|error| {
        let (code, message) = match error {
            Error::Inconclusive { code, message } => (code, message),
            Error::Rejected(message) | Error::Scope(message) | Error::Unsupported(message) => {
                ("requires_proof_unavailable", message)
            }
        };
        Outcome::Inconclusive {
            diagnostic: admission::Diagnostic {
                stage: "precondition".into(),
                code: code.into(),
                message,
            },
        }
    })
}

impl Outcome {
    pub fn output_limit() -> Self {
        Self::Inconclusive {
            diagnostic: admission::Diagnostic {
                stage: "precondition".into(),
                code: "output_limit".into(),
                message: "The input evidence exceeds the source report budget.".into(),
            },
        }
    }

    pub(crate) fn check_limits(&self) -> std::result::Result<(), &'static str> {
        let (proof, arguments) = match self {
            Self::Inhabited {
                proof, arguments, ..
            } => (proof, arguments.as_slice()),
            Self::Empty { proof, .. } => (proof, &[][..]),
            _ => return Ok(()),
        };
        let mut roots = vec![
            (&proof.statement, 0),
            (&proof.certificate.claimed_type, 0),
            (&proof.certificate.term, 0),
        ];
        roots.extend(arguments.iter().map(|term| (term, 0)));
        crate::profile::check_terms_logical_limits(roots, admission::AdmissionLimits::DEFAULT)
    }

    /// Protocol binding for a trusted worker. The selected contract is
    /// the last component of the balanced bundle, after all helper calls.
    /// Recover its exact guard without parsing source or normalizing terms
    /// in the consuming host.
    pub(crate) fn validate(
        &self,
        implementation: &super::ImplementationBinding,
        source: &SourceBinding,
        contract: &Judgment,
    ) -> std::result::Result<(), &'static str> {
        const BAD: &str = "Precondition evidence does not match the selected finite contract";
        let mut component = &contract.statement;
        while let Term::Sigma(_, right) = component {
            component = right;
        }
        let Term::Let { value, .. } = component else {
            return Err(BAD);
        };
        let mut body = value.as_ref();
        let mut domains = List::new();
        while let Term::Lam(domain, next) = body {
            if domains.len() >= proof::MAX_PARAMETERS {
                return Err(BAD);
            }
            proof::constructors(domain).map_err(|_| BAD)?;
            domains.push(domain.as_ref().clone());
            body = next;
        }
        let Term::Induct {
            scrutinee,
            cases,
            motive,
        } = body
        else {
            return Err(BAD);
        };
        if motive.as_ref() != &Term::lam(boolean(), boolean())
            || cases.len() != 2
            || cases[0] != truth(true)
            || input_cases(domains.as_slice()).map_err(|_| BAD)? != implementation.input_cases
            || implementation.input_cases > proof::MAX_LEAVES
        {
            return Err(BAD);
        }

        // predicates() starts at true and adds one ordered conjunction for
        // each clause. Neither a status label nor requires_count can remove it.
        let mut current = scrutinee.as_ref();
        let mut count = 0;
        while let Term::Induct {
            scrutinee,
            motive,
            cases,
        } = current
        {
            if motive.as_ref() != &Term::lam(boolean(), boolean())
                || cases.len() != 2
                || cases[0] != truth(false)
            {
                return Err(BAD);
            }
            count += 1;
            current = scrutinee.as_ref();
        }
        if current != &truth(true) || count != implementation.requires_count {
            return Err(BAD);
        }
        if implementation.requires_count == 0 {
            return if matches!(self, Self::Unconditional) {
                Ok(())
            } else {
                Err(BAD)
            };
        }
        let (proof, native, arguments, digest) = match self {
            Self::Inhabited {
                proof,
                native,
                arguments,
                judgment_sha256,
            } => (proof, native, Some(arguments), judgment_sha256),
            Self::Empty {
                proof,
                native,
                judgment_sha256,
            } => (proof, native, None, judgment_sha256),
            Self::Inconclusive { diagnostic }
                if diagnostic.stage == "precondition"
                    && !diagnostic.code.is_empty()
                    && !diagnostic.message.is_empty() =>
            {
                return Ok(());
            }
            _ => return Err(BAD),
        };
        if proof.profile != admission::PROFILE
            || proof.statement != proof.certificate.claimed_type
            || !native.is_consistent()
            || !native.accepted
            || native.profile != admission::PROFILE
            || native.checker != admission::checker_identity()
            || native.limits != Default::default()
            || !implementation.obligations.last().is_some_and(|o| {
                o.kind == super::ObligationKind::FunctionContract && &o.owner == source
            })
        {
            return Err(BAD);
        }

        // Detect changed wire evidence, including a tuple and pair edited
        // together. This is transport integrity, not authentication. Only
        // the configured live bounded worker admits the judgment.
        if crate::sha256(&serde_json::to_vec(proof).map_err(|_| BAD)?) != digest.as_str() {
            return Err(BAD);
        }
        let predicate = abstract_over(domains.as_slice(), scrutinee.as_ref().clone());
        let pre = Precondition { domains, predicate };
        if let Some(arguments) = arguments {
            if proof.statement != pre.witness_type() || arguments.len() != pre.domains.len() {
                return Err(BAD);
            }
            let mut pair = &proof.certificate.term;
            for (argument, domain) in arguments.iter().zip(&pre.domains) {
                let Term::Pair(head, tail) = pair else {
                    return Err(BAD);
                };
                let Term::Construct {
                    data,
                    constructor,
                    args,
                } = argument
                else {
                    return Err(BAD);
                };
                if data.as_ref() != domain
                    || *constructor >= proof::constructors(domain).map_err(|_| BAD)?
                    || !args.is_empty()
                    || head.as_ref() != argument
                {
                    return Err(BAD);
                }
                pair = tail;
            }
            if pair != &Term::refl(truth(true)) {
                return Err(BAD);
            }
        } else {
            let negated = pre.negation();
            let Term::Let { value, body } = &proof.statement else {
                return Err(BAD);
            };
            let Term::Let {
                value: definition,
                body: tree,
            } = &proof.certificate.term
            else {
                return Err(BAD);
            };
            if value != definition
                || value.as_ref() != &negated
                || body.as_ref() != &proof::goal(pre.domains.as_slice(), &[], &boolean(), 0)
            {
                return Err(BAD);
            }
            // A truncated case tree is never an exclusion certificate.
            let mut work = List::new();
            work.push((tree.as_ref(), List::<usize>::new()));
            while let Some((term, prefix)) = work.pop() {
                let depth = prefix.len();
                let Some(domain) = pre.domains.get(depth) else {
                    if term != &Term::refl(truth(true)) {
                        return Err(BAD);
                    }
                    continue;
                };
                let Term::Lam(ty, body) = term else {
                    return Err(BAD);
                };
                let Term::Induct {
                    scrutinee,
                    cases,
                    motive,
                } = body.as_ref()
                else {
                    return Err(BAD);
                };
                if ty.as_ref() != domain
                    || scrutinee.as_ref() != &Term::var(0)
                    || cases.len() != proof::constructors(domain).map_err(|_| BAD)?
                {
                    return Err(BAD);
                }
                let fixed: List<_> = pre
                    .domains
                    .iter()
                    .zip(&prefix)
                    .map(|(ty, &index)| proof::value(ty, index))
                    .collect();
                if motive.as_ref()
                    != &proof::motive(
                        &pre.domains.as_slice()[depth..],
                        fixed.as_slice(),
                        &boolean(),
                        depth,
                    )
                {
                    return Err(BAD);
                }
                for (index, case) in cases.iter().enumerate() {
                    let mut next = prefix.clone();
                    next.push(index);
                    work.push((case, next));
                }
            }
        }
        Ok(())
    }
}
