//! GST f149e5ee, examples/partial-event/Exact.lean, member.
//! For a fixed observation, compatible is a decidable predicate on arbitrary
//! candidates. The only filter laws are its empty, keep and drop equations.
//! The two list membership interfaces and induction on candidate lists are
//! hypotheses. Neither ordering nor uniqueness of keys is required.
#[path = "gst_support/filter_member.rs"]
mod filter_member;
mod gst_support;
#[path = "gst_support/lists.rs"]
mod lists;
#[path = "gst_support/relabel.rs"]
mod relabel;

use filter_member::theorem;
use gst_support::{check, reject_pi};
use verum_proof::proof_checker::Term;
use verum_source_proof::{PROFILE, SourceOutcome};

const NAME: &str = "filter_member";

fn telescope<const N: usize>(domains: [Term; N], body: Term) -> Term {
    domains.into_iter().rev().fold(body, |b, d| Term::pi(d, b))
}

// Rebuild the closed judgment independently of source parsing and replay.
fn statement(insert_witness: bool) -> Term {
    let (v, pi, app, eq) = (Term::var, Term::pi, Term::app, Term::id_ty);
    let (lam, sigma) = (Term::lam, Term::sigma);
    let u = || Term::universe(0);
    let call = |f, x, y| app(app(v(f), x), y);

    let cons = || pi(v(2), pi(v(2), v(3)));
    let step = telescope(
        [v(5), v(5), app(v(3), v(0))],
        app(v(4), call(5, v(2), v(1))),
    );
    let lists = telescope(
        [pi(v(2), u()), app(v(0), v(2)), step, v(5)],
        app(v(3), v(0)),
    );
    let key = pi(v(8), v(4));
    let mem = telescope([v(8), v(10)], u());
    let imem = telescope([v(4), v(6)], u());
    let absurd = telescope([u(), v(1)], v(1));

    // Offsets at the start of each block. The element type, list type,
    // nil and cons are consecutive in each list's signature.
    let membership = |a: usize, m: usize, void: usize| {
        let empty = telescope([v(a), call(m + 1, v(a - 1), v(0))], v(void + 2));
        let head = telescope([v(a + 1), v(a + 1)], call(m + 3, call(a, v(1), v(0)), v(1)));
        let tail = telescope(
            [v(a + 2), v(a + 2), v(a + 4), call(m + 5, v(1), v(0))],
            call(m + 6, call(a + 3, v(3), v(2)), v(1)),
        );
        let split = telescope(
            [
                v(a + 3),
                v(a + 3),
                v(a + 5),
                u(),
                call(m + 7, call(a + 4, v(3), v(2)), v(1)),
                pi(eq(v(a + 8), v(2), v(4)), v(2)),
                pi(call(m + 9, v(4), v(3)), v(3)),
            ],
            v(3),
        );
        [empty, head, tail, split]
    };
    let [empty, head, tail, split] = membership(13, 3, 1);
    let [iempty, ihead, itail, isplit] = membership(12, 6, 5);

    let compatible = pi(v(21), u());
    let wanted = pi(v(21), v(17));
    let initial = eq(v(17), app(v(0), v(21)), v(16));
    let decide = telescope(
        [
            v(24),
            u(),
            pi(app(v(4), v(1)), v(1)),
            pi(telescope([u(), app(v(6), v(3))], v(1)), v(2)),
        ],
        v(2),
    );
    let keep = telescope(
        [v(25), v(25), app(v(5), v(1))],
        eq(
            v(22),
            app(v(5), call(25, v(2), v(1))),
            call(20, app(v(19), v(2)), app(v(5), v(1))),
        ),
    );
    let drop = telescope(
        [v(26), v(26), telescope([u(), app(v(7), v(2))], v(1))],
        eq(v(23), app(v(6), call(26, v(2), v(1))), app(v(6), v(1))),
    );

    // Under i, xs, p the row is xs. Prepending p would let a witness
    // certify its own membership, even when absent from the input.
    let row = if insert_witness {
        call(27, v(0), v(1))
    } else {
        v(1)
    };
    let witness = sigma(
        v(29),
        sigma(
            call(20, row, v(0)),
            sigma(eq(v(26), app(v(22), v(1)), v(3)), app(v(10), v(2))),
        ),
    );
    let iff = lam(u(), lam(u(), sigma(pi(v(1), v(1)), pi(v(1), v(3)))));
    let retained = call(18, app(v(6), v(0)), v(1));
    let goal = telescope([v(22), v(27)], app(app(iff, retained), witness));
    telescope(
        [
            u(),
            u(),
            v(0),
            cons(),
            lists,
            u(),
            u(),
            v(0),
            cons(),
            key,
            mem,
            imem,
            u(),
            absurd,
            empty,
            head,
            tail,
            split,
            iempty,
            ihead,
            itail,
            isplit,
            compatible,
            wanted,
            initial,
            decide,
            keep,
            drop,
        ],
        goal,
    )
}

#[test]
fn wanted_membership_iff_a_compatible_candidate_has_that_key() {
    let report = check(PROFILE, NAME, &theorem(), SourceOutcome::Verified);
    let judgment = report.judgment.as_ref().unwrap();
    assert_eq!(judgment.statement, statement(false));
    lists::specialize(
        &report,
        &[
            &["C", "L", "nil", "cons", "lists"],
            &["I", "IL", "inil", "icons"],
        ],
    );
    relabel::check(NAME, judgment, statement(true));
}

#[test]
fn filter_equations_candidate_transport_and_tail_evidence_are_required() {
    let source = theorem();
    for (old, new) in [
        ("empty(w.0,w.1.0)", "empty(w.0,w.1.1.1)"),
        ("icons(key(p),wanted(ps)))", "wanted(ps))"),
        (
            "wanted(cons(p,ps)),wanted(ps))",
            "wanted(cons(p,ps)),icons(key(p),wanted(ps)))",
        ),
        ("tail(q,xs,w.0,w.1.0)", "tail(q,xs,q,w.1.0)"),
        (
            "hit(w.0,q,wanted(xs),w.1.1.0)",
            "hit(w.0,q,wanted(xs),@builtin_refl(i))",
        ),
        ("transfer(p,q,e,k)", "k"),
        ("ih.1((w.0,(m,w.1.1)))));", "ih.1((w.0,(w.1.0,w.1.1)))));"),
    ] {
        reject_pi(NAME, &source, old, new);
    }
}
