//! Exact locations and checked failures for explicit finite input checks.
use super::{
    ObligationBinding, ObligationKind, boolean, input_cases, proof,
    reachability::{Precondition, admit},
    truth,
};
use crate::{SourceRequest, SourceSpan, sha256};
use verum_ast::{Module, decl::ItemKind};
use verum_common::{List, Maybe, Text};
use verum_proof::{
    admission::{self, Judgment},
    proof_checker::{Certificate, Term},
};

pub(crate) enum Location {
    Declaration,
    Requires,
    Ensures,
}

pub(crate) fn span(
    request: &SourceRequest,
    module: &Module,
    name: &str,
    part: Location,
) -> Maybe<SourceSpan> {
    let mut functions = module.items.iter().filter_map(|item| match &item.kind {
        ItemKind::Function(decl) if decl.name.as_str() == name => Some((item, decl)),
        _ => None,
    });
    let (item, decl) = functions.next()?;
    if functions.next().is_some() {
        return None;
    }
    let clauses = match part {
        Location::Declaration => &[][..],
        Location::Requires => decl.requires.as_slice(),
        Location::Ensures => decl.ensures.as_slice(),
    };
    let (start, end) = match (clauses.first(), clauses.last()) {
        (Some(first), Some(last)) => (first.span.start, last.span.end),
        _ => (item.span.start, item.span.end),
    };
    let text = request.source.get(start as usize..end as usize)?;
    Some(SourceSpan {
        start,
        end,
        sha256: sha256(text.as_bytes()),
    })
}

/// A separate equality at a concrete input. This never replaces the
/// original rejected universal judgment or checks the generated binary.
#[derive(Debug, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Counterexample {
    pub obligation: ObligationBinding,
    pub arguments: List<Text>,
    pub judgment: Judgment,
    pub native: admission::Report,
    pub judgment_sha256: Text,
}

fn label(argument: &Term) -> Maybe<Text> {
    let Term::Construct {
        data,
        constructor,
        args,
    } = argument
    else {
        return None;
    };
    let Term::Data { name, .. } = data.as_ref() else {
        return None;
    };
    if !args.is_empty() || *constructor >= proof::constructors(data).ok()? {
        return None;
    }
    if data.as_ref() == &boolean() {
        return Some((if *constructor == 0 { "false" } else { "true" }).into());
    }
    Some(format!("{}[{constructor}]", name.rsplit(':').next()?).into())
}

/// Apply the exact closed predicate to a complete tuple in source order.
/// Both search and receiver-selected counterexamples use this same root.
pub(super) fn false_statement(predicate: Term, arguments: impl IntoIterator<Item = Term>) -> Term {
    let lhs = Term::Let {
        value: Box::new(predicate),
        body: Box::new(arguments.into_iter().fold(Term::var(0), Term::app)),
    };
    Term::id_ty(boolean(), lhs, truth(false))
}

/// A proposal only. It fails if the predicate holds at this point.
pub(super) fn false_candidate(statement: Term) -> Certificate {
    Certificate {
        claimed_type: statement,
        term: Term::refl(truth(false)),
        metadata: Default::default(),
    }
}

impl Counterexample {
    pub(crate) fn prove(binding: &ObligationBinding, statement: &Term) -> Maybe<Self> {
        // Exactly the failed candidate, including guards and all lexical lets.
        let Term::Let { value, .. } = statement else {
            return None;
        };
        let mut domains = List::new();
        let mut body = value.as_ref();
        while let Term::Lam(domain, tail) = body {
            domains.push(domain.as_ref().clone());
            body = tail;
        }
        let count = input_cases(domains.as_slice()).ok()?;
        if domains.len() > proof::MAX_PARAMETERS || count > proof::MAX_LEAVES {
            return None;
        }
        let predicate = Precondition {
            domains,
            predicate: value.as_ref().clone(),
        };
        let tuple = predicate.find(count, false).ok()??;
        let arguments = tuple.iter().map(label).collect::<Maybe<List<_>>>()?;
        let point = false_statement(predicate.predicate, tuple);
        let (judgment, native, judgment_sha256) = admit(false_candidate(point)).ok()?;
        Some(Self {
            obligation: binding.clone(),
            arguments,
            judgment,
            native,
            judgment_sha256,
        })
    }

    pub(crate) fn validate(&self, request: &SourceRequest, site: &SourceSpan) -> bool {
        let owner = &self.obligation.owner;
        let Some(span) = &owner.span else {
            return false;
        };
        if owner.sha256 != sha256(request.source.as_bytes())
            || !span.matches_source(&request.source)
            || site.start < span.start
            || site.end > span.end
            || site.start >= site.end
            || self.arguments.len() > proof::MAX_PARAMETERS
            || !self.native.is_consistent()
            || !self.native.accepted
            || self.native.profile != admission::PROFILE
            || self.native.checker != admission::checker_identity()
            || self.native.limits != Default::default()
            || self.judgment.profile != admission::PROFILE
            || self.judgment.statement != self.judgment.certificate.claimed_type
            || self.judgment.certificate.term != Term::refl(truth(false))
            || !serde_json::to_vec(&self.judgment)
                .is_ok_and(|bytes| sha256(&bytes) == self.judgment_sha256.as_str())
        {
            return false;
        }
        match (
            &self.obligation.kind,
            &self.obligation.call,
            &self.obligation.callee,
        ) {
            (ObligationKind::FunctionContract, None, None) => (),
            (
                ObligationKind::BodyCall
                | ObligationKind::PreconditionCall
                | ObligationKind::PostconditionCall,
                Some(call),
                Some(callee),
            ) if call == site
                && callee.sha256 == owner.sha256
                && callee
                    .span
                    .as_ref()
                    .is_some_and(|s| s.matches_source(&request.source)) =>
            {
                ()
            }
            _ => return false,
        }
        let Term::Id { ty, lhs, rhs } = &self.judgment.statement else {
            return false;
        };
        if ty.as_ref() != &boolean() || rhs.as_ref() != &truth(false) {
            return false;
        }
        let Term::Let { value, body } = lhs.as_ref() else {
            return false;
        };
        let mut declared = value.as_ref();
        for _ in self.arguments.iter() {
            let Term::Lam(_, nested) = declared else {
                return false;
            };
            declared = nested.as_ref();
        }
        if matches!(declared, Term::Lam(..)) {
            return false;
        }
        let mut application = body.as_ref();
        for expected in self.arguments.iter().rev() {
            let Term::App(head, arg) = application else {
                return false;
            };
            if label(arg).as_ref() != Some(expected) {
                return false;
            }
            application = head;
        }
        application == &Term::var(0)
    }
}
