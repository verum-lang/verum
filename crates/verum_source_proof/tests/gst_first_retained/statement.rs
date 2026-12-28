//! Closed statements for the retained-key selection proof and its controls.
//! All offsets are de Bruijn indices. No terms are read from the replay.
use super::owner::iff;
use verum_proof::proof_checker::Term;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Variant {
    Original,
    Maximum,
    PickFallback,
    TestFallback,
    OrderNil,
    CoverNil,
    Swap,
}

fn telescope<const N: usize>(domains: [Term; N], body: Term) -> Term {
    domains
        .into_iter()
        .rev()
        .fold(body, |body, domain| Term::pi(domain, body))
}

fn call(f: usize, x: Term, y: Term) -> Term {
    Term::app(Term::app(Term::var(f), x), y)
}

fn both(a: Term, b: Term) -> Term {
    let (v, lam, sigma, app) = (Term::var, Term::lam, Term::sigma, Term::app);
    let u = || Term::universe(0);
    app(app(lam(u(), lam(u(), sigma(v(1), v(1)))), a), b)
}

fn choice(variant: Variant) -> Term {
    let (v, pi, app, eq, sigma) = (Term::var, Term::pi, Term::app, Term::id_ty, Term::sigma);
    // Under the two quantifiers: I 27, mem 15, O 8, fallback 7, slot 6,
    // ids 4. Swapping the quantifiers also moves every dependent reference.
    let (anchor, survives) = if variant == Variant::Swap {
        (0, 1)
    } else {
        (1, 0)
    };
    // Under one more binder: a retained key in the given slot.
    let kept = |o: usize| sigma(v(28), sigma(call(8, v(o + 1), v(0)), call(18, v(7), v(1))));
    let pick = pi(
        sigma(v(8), kept(0)),
        kept(if variant == Variant::PickFallback {
            8
        } else {
            anchor + 1
        }),
    );
    let members = || [v(27), call(16, v(5), v(0))];
    let otherwise = pi(telescope(members(), v(16)), eq(v(9), v(anchor + 1), v(8)));

    // For each member i, slot(a,i) iff no member j strictly precedes i.
    let (j, i) = if variant == Variant::Maximum {
        (3, 1)
    } else {
        (1, 3)
    };
    let least = telescope(
        [
            v(29),
            call(18, v(7), v(0)),
            call(25, app(v(26), v(j)), v(i)),
        ],
        v(19),
    );
    let minimum = telescope(members(), iff(call(8, v(anchor + 2), v(1)), least));

    let exact = pi(v(8), iff(kept(0), app(v(survives + 1), v(0))));
    let tested = if variant == Variant::TestFallback {
        8
    } else {
        anchor + 1
    };
    let law = pi(
        exact,
        iff(
            sigma(v(9), app(v(survives + 2), v(0))),
            app(v(survives + 1), v(tested)),
        ),
    );
    let result = both(pick, both(otherwise, both(minimum, law)));
    if variant == Variant::Swap {
        pi(pi(v(6), Term::universe(0)), sigma(v(7), result))
    } else {
        sigma(v(6), pi(pi(v(7), Term::universe(0)), result))
    }
}

pub(super) fn expected(variant: Variant) -> Term {
    let (v, pi, app, eq, sigma) = (Term::var, Term::pi, Term::app, Term::id_ty, Term::sigma);
    let u = || Term::universe(0);
    let step = telescope(
        [v(5), v(5), app(v(3), v(0))],
        app(v(4), call(5, v(2), v(1))),
    );
    let lists = telescope(
        [pi(v(2), u()), app(v(0), v(2)), step, v(5)],
        app(v(3), v(0)),
    );
    let rise = pi(v(6), call(1, v(0), app(v(2), v(0))));
    let trans = telescope(
        [v(7), v(8), v(9), call(4, v(2), v(1)), call(5, v(2), v(1))],
        call(6, v(4), v(2)),
    );
    let bound = telescope(
        [v(9), v(10), v(10), call(3, v(2), call(9, v(1), v(0)))],
        call(7, v(3), v(2)),
    );
    let suffix = telescope(
        [v(10), v(11), v(11), call(4, v(2), call(10, v(1), v(0)))],
        call(5, app(v(9), v(2)), v(1)),
    );
    let absurd = telescope([u(), v(1)], v(1));
    let empty = telescope([v(14), call(3, v(13), v(0))], v(3));
    let head = telescope([v(15), v(15)], call(5, call(14, v(1), v(0)), v(1)));
    let split = telescope(
        [
            v(16),
            v(16),
            v(18),
            u(),
            call(8, call(17, v(3), v(2)), v(1)),
            pi(eq(v(21), v(2), v(4)), v(2)),
            pi(call(10, v(4), v(3)), v(3)),
        ],
        v(3),
    );
    let no_back = telescope([v(17), call(12, app(v(13), v(0)), v(0))], v(6));
    // Only functionality of the key at a slot, no uniqueness of slots.
    let single = telescope(
        [v(2), v(22), v(23), call(3, v(2), v(1)), call(4, v(3), v(1))],
        eq(v(26), v(3), v(2)),
    );
    let ordered = sigma(
        v(23),
        call(
            15,
            v(0),
            v(if variant == Variant::OrderNil { 22 } else { 1 }),
        ),
    );
    let covered = telescope(
        [
            v(24),
            call(
                13,
                v(if variant == Variant::CoverNil { 23 } else { 2 }),
                v(0),
            ),
        ],
        sigma(v(7), call(6, v(0), v(2))),
    );
    telescope(
        [
            u(),
            u(),
            v(0),
            telescope([v(2), v(2)], v(3)),
            lists,
            pi(v(4), v(5)),
            telescope([v(5), v(6)], u()),
            rise,
            trans,
            telescope([v(8), v(8)], u()),
            bound,
            suffix,
            telescope([v(10), v(12)], u()),
            u(),
            absurd,
            empty,
            head,
            split,
            no_back,
            u(),
            v(0),
            telescope([v(1), v(21)], u()),
            single,
            v(21),
            ordered,
            covered,
        ],
        choice(variant),
    )
}
