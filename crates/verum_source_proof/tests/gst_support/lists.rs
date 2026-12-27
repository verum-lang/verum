//! Discharge the abstract list interface by native dependent elimination.
//! The element types remain arbitrary. All later premises, including the laws
//! of membership and order, remain quantified over the concrete lists.
use super::relabel::assert_native;
use verum_proof::{
    admission::ReplayOutcome,
    proof_checker::{DataField, Level, Term},
};
use verum_source_proof::SourceReport;

// The element type I is bound outside the declaration at offset `id`.
pub(super) fn list(id: usize) -> Term {
    Term::Data {
        name: "List".into(),
        level: Level::Concrete(0),
        indices: vec![],
        constructors: vec![
            vec![].into(),
            vec![
                DataField::Value(Box::new(Term::var(id))),
                DataField::Recursive,
            ]
            .into(),
        ],
    }
}

pub(super) fn nil(id: usize) -> Term {
    Term::Construct {
        data: Box::new(list(id)),
        constructor: 0,
        args: vec![],
    }
}

pub(super) fn cons(id: usize, head: Term, tail: Term) -> Term {
    Term::Construct {
        data: Box::new(list(id)),
        constructor: 1,
        args: vec![head, tail],
    }
}

// Bind P, base, step and xs. The recursive hypothesis in step refers to
// the tail, and its result refers to the constructed list.
fn recursor(id: usize, body: Term) -> Term {
    let (v, pi, app, lam) = (Term::var, Term::pi, Term::app, Term::lam);
    let motive = pi(list(id), Term::universe(0));
    let base = app(v(0), nil(id + 1));
    let step = pi(
        v(id + 2),
        pi(
            list(id + 3),
            pi(app(v(3), v(0)), app(v(4), cons(id + 5, v(2), v(1)))),
        ),
    );
    lam(motive, lam(base, lam(step, lam(list(id + 3), body))))
}

pub(super) fn induction(id: usize) -> Term {
    recursor(
        id,
        Term::Induct {
            scrutinee: Box::new(Term::var(0)),
            motive: Box::new(Term::var(3)),
            cases: vec![Term::var(2), Term::var(1)],
        },
    )
}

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
