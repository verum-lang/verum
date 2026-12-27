//! Discharge the abstract list interface by native dependent elimination.
//! The element types remain arbitrary. All later premises, including the laws
//! of membership and order, remain quantified over the concrete lists.
#[path = "list_terms.rs"]
mod list_terms;
use super::relabel::assert_native;
use list_terms::recursor;
pub(super) use list_terms::{cons, induction, list, nil};
use verum_proof::{admission::ReplayOutcome, proof_checker::Term};
use verum_source_proof::SourceReport;

#[derive(Clone, Copy, PartialEq)]
enum Implementation {
    Lists,
    SkipHead(usize),
    AlwaysBase(usize),
}

// Under one binder for each element type, apply the family (or the
// proof) to a separate concrete list implementation for each domain.
fn apply(mut term: Term, interfaces: &[&[&str]], implementation: Implementation) -> Term {
    let (v, app, lam) = (Term::var, Term::app, Term::lam);
    for (names, id) in interfaces.iter().zip((0..interfaces.len()).rev()) {
        let push = if implementation == Implementation::SkipHead(id) {
            v(0)
        } else {
            cons(id + 2, v(1), v(0))
        };
        let insert = lam(v(id), lam(list(id + 1), push));
        term = [v(id), list(id), nil(id), insert]
            .into_iter()
            .fold(term, app);
        // Some laws construct the output list without inspecting it.
        if names.len() == 4 {
            continue;
        }
        let elim = if implementation == Implementation::AlwaysBase(id) {
            recursor(id, v(2))
        } else {
            induction(id)
        };
        term = app(term, elim);
    }
    term
}

pub(super) fn specialize(report: &SourceReport, interfaces: &[&[&str]]) {
    let proof = report.judgment.as_ref().unwrap();
    let (v, pi, app, lam) = (Term::var, Term::pi, Term::app, Term::lam);
    let count = interfaces.len();
    assert!((1..=2).contains(&count));
    assert!(
        interfaces
            .iter()
            .all(|fields| matches!(fields.len(), 4 | 5))
    );
    let arity = interfaces.iter().map(|fields| fields.len()).sum();
    let (prefix, laws) = report.telescope.split_at(arity);
    for (binder, &name) in prefix
        .iter()
        .zip(interfaces.iter().flat_map(|fields| fields.iter()))
    {
        assert_eq!(binder.name.as_deref(), Some(name));
    }

    // The caller checks the entire original type independently. Convert
    // only the list interfaces into a type family. Beta reduction in the
    // checker instantiates every remaining premise and the conclusion.
    let residual = laws
        .iter()
        .rev()
        .fold(report.conclusion.clone().unwrap(), |ty, b| {
            pi(b.domain.clone(), ty)
        });
    let family = prefix
        .iter()
        .rev()
        .fold(residual, |ty, b| lam(b.domain.clone(), ty));
    let concrete = apply(family, interfaces, Implementation::Lists);
    let goal = (0..count).fold(concrete, |ty, _| pi(Term::universe(0), ty));

    let instance = |implementation| {
        // Check the original proof at its declared type before applying
        // it. Keep both advertised types fixed for every control.
        let applied = apply(v(count), interfaces, implementation);
        let abstracted = (0..count).fold(applied, |body, _| lam(Term::universe(0), body));
        let mut instance = proof.clone();
        instance.certificate.term = app(
            lam(proof.statement.clone(), abstracted),
            instance.certificate.term,
        );
        instance.statement = goal.clone();
        instance.certificate.claimed_type = goal.clone();
        instance
    };
    assert_native(
        &instance(Implementation::Lists),
        ReplayOutcome::Accepted,
        None,
    );

    // A different constructor invalidates the required induction step.
    // Without an eliminator the disagreement is at the final type.
    for (names, id) in interfaces.iter().zip((0..count).rev()) {
        let step = names.len() == 5;
        let code = if step {
            "domain_mismatch"
        } else {
            "type_mismatch"
        };
        assert_native(
            &instance(Implementation::SkipHead(id)),
            ReplayOutcome::Rejected,
            Some(code),
        );
        if step {
            assert_native(
                &instance(Implementation::AlwaysBase(id)),
                ReplayOutcome::Rejected,
                Some("domain_mismatch"),
            );
        }
    }
}
