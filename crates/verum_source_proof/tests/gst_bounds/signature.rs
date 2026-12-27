//! Independent closed signatures of the two source proofs.
use verum_proof::proof_checker::Term;

fn telescope<const N: usize>(domains: [Term; N], body: Term) -> Term {
    domains
        .into_iter()
        .rev()
        .fold(body, |body, domain| Term::pi(domain, body))
}

fn call(f: usize, x: Term, y: Term) -> Term {
    Term::app(Term::app(Term::var(f), x), y)
}

// Both contexts end in next, le, rise. The ID carrier is at offset i.
fn trans(i: usize) -> Term {
    let v = Term::var;
    telescope(
        [
            v(i),
            v(i + 1),
            v(i + 2),
            call(4, v(2), v(1)),
            call(5, v(2), v(1)),
        ],
        call(6, v(4), v(2)),
    )
}

pub(super) fn asym(repeat: bool) -> Term {
    let (v, pi, app) = (Term::var, Term::pi, Term::app);
    let u = || Term::universe(0);
    let rise = pi(v(2), call(1, v(0), app(v(2), v(0))));
    let no_back = telescope([v(5), call(4, app(v(5), v(0)), v(0))], v(2));
    let (i, j) = if repeat { (1, 2) } else { (2, 1) };
    telescope(
        [
            u(),
            pi(v(0), v(1)),
            telescope([v(1), v(2)], u()),
            rise,
            trans(3),
            u(),
            no_back,
            v(6),
            v(7),
            call(6, app(v(7), v(1)), v(0)),
            call(7, app(v(8), v(j)), v(i)),
        ],
        v(5),
    )
}

pub(super) fn order(reverse: bool) -> Term {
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
    let rise = pi(v(3), call(1, v(0), app(v(2), v(0))));
    let bound = telescope(
        [v(6), v(12), v(12), call(3, v(2), call(11, v(1), v(0)))],
        call(7, v(3), app(v(9), v(2))),
    );
    let suffix = telescope(
        [v(7), v(13), v(13), call(4, v(2), call(12, v(1), v(0)))],
        call(5, app(v(9), app(v(10), v(2))), v(1)),
    );
    let empty = telescope([v(16), call(3, v(15), v(0))], v(3));
    let split = telescope(
        [
            v(17),
            v(17),
            v(19),
            u(),
            call(7, call(18, v(3), v(2)), v(1)),
            pi(eq(v(22), v(2), v(4)), v(2)),
            pi(call(9, v(4), v(3)), v(3)),
        ],
        v(3),
    );

    // Under the 19 parameters: I = 13, key = 12, next = 11, le = 10,
    // ordered = 7, mem = 4. The tail may use a new lower bound.
    let rest = telescope(
        [
            v(18),
            v(18),
            sigma(v(15), call(10, v(0), call(18, v(2), v(1)))),
        ],
        sigma(v(16), call(11, v(0), v(2))),
    );
    let (a, p) = if reverse { (2, 4) } else { (4, 2) };
    let strict = telescope(
        [
            v(18),
            v(18),
            v(20),
            sigma(v(16), call(11, v(0), call(19, v(3), v(2)))),
            call(8, v(2), v(1)),
        ],
        call(15, app(v(16), app(v(17), v(a))), app(v(17), v(p))),
    );
    let both = Term::lam(u(), Term::lam(u(), sigma(v(1), v(1))));
    telescope(
        [
            u(),
            u(),
            v(0),
            telescope([v(2), v(2)], v(3)),
            lists,
            u(),
            pi(v(5), v(1)),
            pi(v(1), v(2)),
            telescope([v(2), v(3)], u()),
            rise,
            trans(4),
            telescope([v(5), v(10)], u()),
            bound,
            suffix,
            telescope([v(12), v(14)], u()),
            u(),
            telescope([u(), v(1)], v(1)),
            empty,
            split,
        ],
        app(app(both, rest), strict),
    )
}
