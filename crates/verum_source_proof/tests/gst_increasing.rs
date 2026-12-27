//! GST f149e5ee, examples/partial-event/Exact.lean, lower and increasing.
//! Fix an observation and its compatibility decision. The order checks
//! have local rules for empty lists and cons. Bound weakening follows
//! from these rules and transitivity. Skipping a candidate uses i ≤ next(i).
//! Strictness, the implementation on Nat and the complete quickIff
//! equivalence are separate obligations.
mod gst_support;
#[path = "gst_support/lists.rs"]
mod lists;
#[path = "gst_support/relabel.rs"]
mod relabel;

use gst_support::{check, reject_pi};
use verum_proof::proof_checker::Term;
use verum_source_proof::{PROFILE, SourceOutcome};

const NAME: &str = "wanted_increasing";
const LAW: &str = include_str!("gst_support/wanted_increasing.vr");

fn telescope<const N: usize>(domains: [Term; N], result: Term) -> Term {
    domains
        .into_iter()
        .rev()
        .fold(result, |b, a| Term::pi(a, b))
}

// Reconstruct every domain, including the two list eliminators. Each of
// the first two blocks adds five binders and is closed over its own type.
fn statement(raise_lower_bound: bool) -> Term {
    let (v, pi, app, eq) = (Term::var, Term::pi, Term::app, Term::id_ty);
    let u = || Term::universe(0);
    let call = |f, x, y| app(app(v(f), x), y);
    let cons = || pi(v(2), pi(v(2), v(3)));
    let lists = || {
        let step = telescope(
            [v(5), v(5), app(v(3), v(0))],
            app(v(4), call(5, v(2), v(1))),
        );
        telescope(
            [pi(v(2), u()), app(v(0), v(2)), step, v(5)],
            app(v(3), v(0)),
        )
    };
    let key = pi(v(9), v(5));
    let next = pi(v(5), v(6));
    let le = telescope([v(6), v(7)], u());
    let rise = pi(v(7), call(1, v(0), app(v(2), v(0))));
    let trans = telescope(
        [v(8), v(9), v(10), call(4, v(2), v(1)), call(5, v(2), v(1))],
        call(6, v(4), v(2)),
    );
    let ordered = telescope([v(9), v(14)], u());
    let sorted = telescope([v(10), v(10)], u());

    // Candidate and ID order checks have distinct list carriers.
    let bound = telescope(
        [v(11), v(17), v(17), call(4, v(2), call(16, v(1), v(0)))],
        call(8, v(3), app(v(10), v(2))),
    );
    let suffix = telescope(
        [v(12), v(18), v(18), call(5, v(2), call(17, v(1), v(0)))],
        call(6, app(v(10), app(v(11), v(2))), v(1)),
    );
    let empty = pi(v(13), call(3, v(0), v(12)));
    let front = telescope(
        [v(14), v(15), v(15), call(6, v(2), call(14, v(1), v(0)))],
        call(11, v(3), v(2)),
    );
    let rest = telescope(
        [v(15), v(16), v(16), call(7, v(2), call(15, v(1), v(0)))],
        call(8, app(v(13), v(2)), v(1)),
    );
    let build = telescope(
        [
            v(16),
            v(17),
            v(17),
            call(12, v(2), v(1)),
            call(9, app(v(14), v(2)), v(1)),
        ],
        call(10, v(4), call(18, v(3), v(2))),
    );

    // Negation eliminates evidence of compatibility into arbitrary z.
    let compatible = pi(v(22), u());
    let wanted = pi(v(22), v(18));
    let initial = eq(v(18), app(v(0), v(22)), v(17));
    let decide = telescope(
        [
            v(25),
            u(),
            pi(app(v(4), v(1)), v(1)),
            pi(telescope([u(), app(v(6), v(3))], v(1)), v(2)),
        ],
        v(2),
    );
    let keep = telescope(
        [v(26), v(26), app(v(5), v(1))],
        eq(
            v(23),
            app(v(5), call(26, v(2), v(1))),
            call(21, app(v(19), v(2)), app(v(5), v(1))),
        ),
    );
    let drop = telescope(
        [v(27), v(27), telescope([u(), app(v(7), v(2))], v(1))],
        eq(v(24), app(v(6), call(27, v(2), v(1))), app(v(6), v(1))),
    );

    // Under ps, lo and the input order proof, next is at offset 20.
    let lo = if raise_lower_bound {
        app(v(20), v(1))
    } else {
        v(1)
    };
    let conclusion = telescope(
        [v(27), v(24), call(15, v(0), v(1))],
        call(15, lo, app(v(7), v(2))),
    );
    telescope(
        [
            u(),
            u(),
            v(0),
            cons(),
            lists(),
            u(),
            u(),
            v(0),
            cons(),
            lists(),
            key,
            next,
            le,
            rise,
            trans,
            ordered,
            sorted,
            bound,
            suffix,
            empty,
            front,
            rest,
            build,
            compatible,
            wanted,
            initial,
            decide,
            keep,
            drop,
        ],
        conclusion,
    )
}

#[test]
fn filtering_and_projecting_preserves_every_input_lower_bound() {
    let report = check(PROFILE, NAME, LAW, SourceOutcome::Verified);
    assert_eq!(report.telescope.len(), 29);
    let judgment = report.judgment.as_ref().unwrap();
    assert_eq!(judgment.statement, statement(false));
    lists::specialize(
        &report,
        &[
            &["C", "L", "nil", "cons", "lists"],
            &["I", "IL", "inil", "icons", "ilists"],
        ],
    );
    // A retained first key may be exactly lo. Keeping the original term
    // while requiring next(lo) changes the claim on that first element.
    relabel::check(NAME, judgment, statement(true));
}

#[test]
fn each_branch_uses_the_actual_key_and_the_successor_bound_on_the_tail() {
    for (old, new) in [
        ("le(lo,key(p))", "le(key(p),lo)"),
        ("ordered(next(key(p)),ps)", "ordered(key(p),ps)"),
        ("icons(key(p),wanted(ps))", "icons(next(key(p)),wanted(ps))"),
        (
            "Path<IL>(wanted(cons(p,ps)),wanted(ps))",
            "Path<IL>(wanted(cons(p,ps)),icons(key(p),wanted(ps)))",
        ),
        ("trans(lo,hi,i,e,front", "trans(hi,lo,i,e,front"),
        (
            "rise:fn<i:meta I>()->le(i,next(i))",
            "rise:fn<i:meta I>()->le(next(i),i)",
        ),
        ("yes(p,ps,lo,h,ih(next(key(p))", "yes(p,ps,lo,h,ih(lo"),
        ("no(p,ps,lo,h,ih(next(key(p))", "no(p,ps,lo,h,ih(lo"),
    ] {
        reject_pi(NAME, LAW, old, new);
    }
}
