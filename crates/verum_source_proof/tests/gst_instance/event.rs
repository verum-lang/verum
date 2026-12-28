//! Apply quick_iff to native Nat-keyed outputs at arbitrary positions.
//! The output table is total. Only keys in the candidate list are read.
//! Each optional output carries an explicit bit; absence ignores its payload.
use super::{
    decision::*, equality::Shape, filter::*, fold, labelled, nat::*, order::ordered_bit,
    projection::project, quick, relabel, theorem,
};
use verum_proof::proof_checker::Term;

pub(super) fn both(a: Term, b: Term) -> Term {
    apply(
        lam([universe(), universe()], Term::sigma(v(1), v(1))),
        [a, b],
    )
}

pub(super) fn iff(a: Term, b: Term) -> Term {
    apply(
        lam(
            [universe(), universe()],
            Term::sigma(Term::pi(v(1), v(1)), Term::pi(v(1), v(3))),
        ),
        [a, b],
    )
}

pub(super) fn bind(value: Term, body: Term) -> Term {
    Term::Let {
        value: Box::new(value),
        body: Box::new(body),
    }
}

// For any A, decide (seen = true → A) using a decision of A. In the false
// branch the premise contradicts the distinctness of Boolean constructors.
pub(super) fn conditional() -> Term {
    // seen, A, d : D(A).
    let absent = pos(
        Term::pi(holds(no()), v(2)),
        Term::lam(
            holds(no()),
            apply(absurd(), [v(2), Term::app(clash(), v(0))]),
        ),
    );
    let goal = || Term::pi(holds(yes()), v(3));
    let accept = Term::lam(v(1), pos(goal(), Term::lam(holds(yes()), v(1))));
    let reject = Term::lam(
        denial(v(1)),
        neg(
            goal(),
            Term::lam(goal(), Term::app(v(1), Term::app(v(0), Term::refl(yes())))),
        ),
    );
    let present = induct(
        v(0),
        Term::lam(decision(v(1)), decision(goal())),
        [accept, reject],
    );
    lam(
        [boolean(), universe(), decision(v(0))],
        induct(
            v(2),
            Term::lam(boolean(), decision(Term::pi(holds(v(0)), v(3)))),
            [absent, present],
        ),
    )
}

// outputs, positions, seen, observation, active, decision, field_only.
fn fields() -> [Term; 7] {
    [
        Term::pi(nat(), items()),
        items(),
        boolean(),
        items(),
        boolean(),
        items(),
        boolean(),
    ]
}

// Scope ends in the seven fields, then the list comparator. Bind the
// predicate and its decision to the very same positions, table and key.
pub(super) fn filtering(body: Term) -> Term {
    // Active, decision and field_only follow the four projection inputs.
    bind(Shape::Sequence.compare(), filtering_after(3, body))
}

pub(super) fn filtering_after(extra: usize, body: Term) -> Term {
    // Under either key and presence, or predicate and key.
    let output = |key| apply(project(), [v(extra + 5), Term::app(v(extra + 6), key)]);
    let observed = || apply(project(), [v(extra + 5), v(extra + 3)]);
    let fit = Term::lam(
        nat(),
        Term::pi(
            holds(v(extra + 3)),
            Term::id_ty(items(), output(v(1)), observed()),
        ),
    );
    let decide = Term::lam(
        nat(),
        apply(
            conditional(),
            [
                v(extra + 4),
                Term::id_ty(items(), output(v(0)), observed()),
                apply(v(2), [output(v(0)), observed()]),
            ],
        ),
    );
    bind(fit, bind(decide, body))
}

pub(super) fn specialize() -> Term {
    // Imported proof, seven fields, comparator, predicate, decider.
    let mut args = quick::prefix(items(), items());
    args.extend([
        v(2),
        v(9),
        v(2),
        project(),
        v(2),
        v(8),
        v(7),
        v(6),
        v(5),
        v(4),
        v(3),
        apply(fold::wanted(), [v(1), v(0)]),
        Term::refl(empty()),
        fold::equation(true),
        fold::equation(false),
        numeral(0),
    ]);
    assert_eq!(args.len(), 67);
    args.into_iter().fold(v(10), Term::app)
}

// Independent reconstruction of the result given the equality goal,
// exactness and guard. Each actual decision is returned, and the law
// additionally applies to every pair of decisions at these same types.
fn law(equality: Term, exact: Term, guard: Term) -> Term {
    // A,E,S,d0,g0,d,g.
    let bit = apply(
        join(),
        [apply(read(), [v(6), v(1)]), apply(read(), [v(4), v(0)])],
    );
    let rule = iff(holds(bit), both(v(5), v(4)));
    let body = Term::sigma(
        decision(v(2)),
        Term::sigma(decision(v(1)), pi([decision(v(4)), decision(v(3))], rule)),
    );
    apply(
        lam([universe(), universe(), universe()], body),
        [equality, exact, guard],
    )
}

fn statement(change_positions: bool) -> Term {
    // Under all seven fields, comparator, predicate, decider, ps, ids, canonical.
    let equality = Term::id_ty(items(), apply(fold::wanted(), [v(4), v(3), v(2)]), v(1));
    let witness = |list| {
        Term::sigma(
            nat(),
            Term::sigma(member(list, v(0)), Term::id_ty(nat(), v(1), v(3))),
        )
    };
    // Independently spell out compatibility in the membership clause.
    // Under p, its membership and presence, project the candidate and
    // observation at identical positions. Mutate only the latter list.
    let positions = if change_positions {
        push(numeral(0), v(14))
    } else {
        v(14)
    };
    let fits = Term::pi(
        holds(v(12)),
        Term::id_ty(
            items(),
            apply(project(), [v(14), Term::app(v(15), v(2))]),
            apply(project(), [positions, v(12)]),
        ),
    );
    let rows = pi([nat(), member(v(3), v(0))], iff(witness(v(4)), fits));
    let origin = pi([nat(), member(v(2), v(0))], witness(v(5)));
    // Permitted requires a present observation and nonempty compatible
    // family, then agreement of FULL outputs with the active decision.
    let some = Term::sigma(
        nat(),
        Term::sigma(member(v(4), v(0)), Term::app(v(7), v(1))),
    );
    let all = pi(
        [nat(), member(v(4), v(0)), Term::app(v(7), v(1))],
        Term::id_ty(items(), Term::app(v(16), v(2)), v(11)),
    );
    let permitted = Term::pi(holds(v(8)), both(holds(v(11)), both(some, all)));
    let policy = Term::pi(holds(v(6)), Term::id_ty(boolean(), v(9), no()));
    let ordered = |xs| apply(ordered_bit(), [numeral(0), xs]);
    let canonical = holds(apply(join(), [ordered(v(1)), ordered(v(0))]));
    pi(
        fields(),
        filtering(pi(
            [items(), items(), canonical],
            law(equality, both(rows, origin), both(permitted, policy)),
        )),
    )
}

fn event_proof() -> Term {
    let source = theorem("quick_iff");
    Term::app(
        Term::lam(source.statement, lam(fields(), filtering(specialize()))),
        source.certificate.term,
    )
}

#[test]
fn native_event_checks_arbitrary_positions_and_optional_outputs() {
    let term = event_proof();
    let name = "quick_iff_event";
    let instance = labelled(name, term, statement(false));
    relabel::check(name, &instance, statement(true));
}
