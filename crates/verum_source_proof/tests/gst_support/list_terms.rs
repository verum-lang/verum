//! Native dependent elimination shared by concrete and parametric list tests.
use verum_proof::proof_checker::{DataField, Level, Term};

// The element type I is bound outside the declaration at offset `id`.
pub(crate) fn list(id: usize) -> Term {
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

pub(crate) fn nil(id: usize) -> Term {
    Term::Construct {
        data: Box::new(list(id)),
        constructor: 0,
        args: vec![],
    }
}

pub(crate) fn cons(id: usize, head: Term, tail: Term) -> Term {
    Term::Construct {
        data: Box::new(list(id)),
        constructor: 1,
        args: vec![head, tail],
    }
}

// Bind P, base, step and xs. The recursive hypothesis in step refers to
// the tail, and its result refers to the constructed list.
pub(super) fn recursor(id: usize, body: Term) -> Term {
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

pub(crate) fn induction(id: usize) -> Term {
    recursor(
        id,
        Term::Induct {
            scrutinee: Box::new(Term::var(0)),
            motive: Box::new(Term::var(3)),
            cases: vec![Term::var(2), Term::var(1)],
        },
    )
}
