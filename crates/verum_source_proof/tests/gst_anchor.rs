//! Connect the single required slot in the finite producer to nonemptiness.
//! The carrier is the complete merged domain, including a sentinel slot when
//! both inputs are empty. It is not the local index type of any one block.
//! Selecting the first retained owner establishes pick for this domain.
//! The proof still needs the host to preserve the domain and encode the
//! predicates and the selected index on every segment correctly.
#[path = "gst_support/relabel.rs"]
mod relabel;

use serde_json::json;
use std::{
    env,
    path::{Path, PathBuf},
};
use verum_common::List;
use verum_proof::{admission::ReplayOutcome, proof_checker::Term};
use verum_source_proof::{PROFILE, modules, sha256};

const ANCHOR: &str = include_str!("gst_anchor/anchor_iff.vr");
const SEGMENTED: &str = include_str!("gst_anchor/segmented_iff.vr");

fn telescope<const N: usize>(domains: [Term; N], result: Term) -> Term {
    domains
        .into_iter()
        .rev()
        .fold(result, |b, d| Term::pi(d, b))
}

fn product(a: Term, b: Term, arrows: bool) -> Term {
    let (v, lam, pi, sigma, app) = (Term::var, Term::lam, Term::pi, Term::sigma, Term::app);
    let u = || Term::universe(0);
    let body = if arrows {
        sigma(pi(v(1), v(1)), pi(v(1), v(3)))
    } else {
        sigma(v(1), v(1))
    };
    app(app(lam(u(), lam(u(), body)), a), b)
}

fn iff(a: Term, b: Term) -> Term {
    product(a, b, true)
}
fn both(a: Term, b: Term) -> Term {
    product(a, b, false)
}

fn owners(body: Term) -> Term {
    let (v, pi) = (Term::var, Term::pi);
    let u = || Term::universe(0);
    telescope([u(), pi(v(0), u()), pi(v(1), u()), v(2)], body)
}

fn anchor_statement(every: bool) -> Term {
    let (v, pi, sigma, app) = (Term::var, Term::pi, Term::sigma, Term::app);
    // After the first four binders the offsets are anchor 0, survives 1,
    // kept 2 and Owner 3. Each additional premise binds one proof.
    let exact = pi(v(3), iff(app(v(3), v(0)), app(v(2), v(0))));
    let pick = pi(sigma(v(4), app(v(4), v(0))), app(v(4), v(2)));
    let quantity = if every { pi } else { sigma };
    owners(telescope(
        [exact, pick],
        iff(quantity(v(5), app(v(4), v(0))), app(v(3), v(2))),
    ))
}

fn segmented_statement(wrong_witness: bool) -> Term {
    let (v, pi, sigma, app, eq) = (Term::var, Term::pi, Term::sigma, Term::app, Term::id_ty);
    let u = || Term::universe(0);
    let absurd = pi(u(), pi(v(1), v(1)));
    let clash = pi(eq(v(4), v(2), v(3)), v(2));
    let bits = telescope(
        [
            v(5),
            u(),
            pi(eq(v(7), v(1), v(6)), v(1)),
            pi(eq(v(8), v(2), v(6)), v(2)),
        ],
        v(2),
    );
    let pick = pi(sigma(v(14), app(v(14), v(0))), app(v(14), v(12)));

    // Under pick the slots are field_only 1, active 2, seen 3, no 8, yes 9,
    // B 10, full 11, anchor 12, survives 13, kept 14, Owner 15.
    let flag = |depth: usize, bit: usize, value: usize| {
        eq(v(10 + depth), v(bit + depth), v(value + depth))
    };
    let correspondence = || iff(app(v(15), v(0)), app(v(14), v(0)));
    let required = pi(eq(v(17), v(1), v(14)), app(v(16), v(2)));
    let agrees = pi(app(v(15), v(1)), app(v(14), v(2)));
    let local = pi(
        v(15),
        both(
            correspondence(),
            pi(
                flag(1, 2, 9),
                both(flag(2, 3, 9), both(flag(2, 1, 8), both(required, agrees))),
            ),
        ),
    );

    // A full-output match in any slot cannot replace a surviving owner.
    let exists = sigma(v(16), app(v(if wrong_witness { 13 } else { 15 }), v(0)));
    let all = pi(v(16), pi(app(v(15), v(0)), app(v(14), v(1))));
    let permitted = pi(flag(0, 2, 9), both(flag(1, 3, 9), both(exists, all)));
    let field_only = pi(flag(0, 1, 9), flag(1, 2, 8));
    let global = both(pi(v(15), correspondence()), both(permitted, field_only));

    owners(telescope(
        [
            pi(v(3), u()),
            u(),
            v(0),
            v(1),
            u(),
            absurd,
            clash,
            bits,
            v(6),
            v(7),
            v(8),
            pick,
        ],
        iff(local, global),
    ))
}

fn request(anchor: &str, segmented: &str) -> List<u8> {
    serde_json::to_vec(&json!({
        "schema":modules::REQUEST_SCHEMA,"profile":PROFILE,"root":"gst.segmented",
        "modules":[
            {"name":"gst.anchor","source":anchor},
            {"name":"gst.segmented","source":segmented}
        ]
    }))
    .unwrap()
    .into()
}

#[test]
fn pointwise_checks_are_equivalent_to_the_global_owner_policy() {
    let source = Path::new(env!("CARGO_BIN_EXE_verum-source-replay"));
    let native = env::var_os("VERUM_NATIVE_WORKER")
        .map(PathBuf::from)
        .unwrap_or_else(|| source.to_owned());
    let bytes = request(ANCHOR, SEGMENTED);
    let review = modules::review(source, &bytes).unwrap();
    let [anchor, segmented] = review.evidence.as_slice() else {
        panic!("expected two declarations")
    };
    for (node, module, symbol, text, expected) in [
        (
            anchor,
            "gst.anchor",
            "anchor_iff",
            ANCHOR,
            anchor_statement(false),
        ),
        (
            segmented,
            "gst.segmented",
            "segmented_iff",
            SEGMENTED,
            segmented_statement(false),
        ),
    ] {
        assert_eq!(node.name.as_str(), module);
        assert_eq!(node.source.declaration.as_str(), symbol);
        assert_eq!(node.source.sha256, sha256(text.as_bytes()));
        assert_eq!(node.judgment.statement, expected, "{symbol}");
        assert_eq!(node.judgment.certificate.claimed_type, expected, "{symbol}");
    }
    assert!(anchor.imports.is_empty());
    let [edge] = segmented.imports.as_slice() else {
        panic!("expected anchor_iff import")
    };
    assert_eq!(edge.module, anchor.name);
    assert_eq!(edge.declaration, anchor.source.declaration.as_str());
    assert_eq!(edge.alias, edge.declaration);
    let receipt = modules::replay(source, &native, &bytes, &review.goal);
    assert!(
        receipt.accepted_for(&bytes, &review.goal),
        "{:?}",
        receipt.failure()
    );
    assert_eq!(receipt.native().len(), 2);
    relabel::check("anchor_iff", &anchor.judgment, anchor_statement(true));
    relabel::check(
        "segmented_iff",
        &segmented.judgment,
        segmented_statement(true),
    );
}

#[test]
fn an_arbitrary_owner_or_an_unconditional_anchor_does_not_work() {
    let source = Path::new(env!("CARGO_BIN_EXE_verum-source-replay"));
    let reject = |a: &str, s: &str, module: &str| {
        let error = modules::review(source, &request(a, s)).unwrap_err();
        assert_eq!(error.module.as_deref(), Some(module), "{error:?}");
        assert_eq!(error.outcome, ReplayOutcome::Rejected, "{error:?}");
        assert_eq!(error.diagnostic.code, "ill_typed_source", "{error:?}");
    };
    let wrong = ANCHOR.replace("correspondence(w.0).1", "correspondence(anchor).1");
    reject(&wrong, SEGMENTED, "gst.anchor");
    // Drop the selection premise and attempt to use an arbitrary retained witness.
    let unselected = ANCHOR
        .replace(
            "    ((exists i:Owner. kept(i)) implies kept(anchor)) implies\n",
            "",
        )
        .replace("intro(correspondence,pick)", "intro(correspondence)")
        .replace("pick(carry(w))", "carry(w).1");
    assert!(!unselected.contains("pick") && !unselected.contains("kept(anchor)"));
    reject(&unselected, SEGMENTED, "gst.anchor");
    for (from, to) in [
        ("((i == anchor) implies survives(i))", "survives(i)"),
        (
            "(exists i:Owner. survives(i))",
            "(forall i:Owner. survives(i))",
        ),
        (
            "(field_only == yes) implies active == no",
            "(field_only == yes) implies active == yes",
        ),
        ("g.1.0(d).1.1(i)", "g.1.0(d).1.1(anchor)"),
    ] {
        let changed = SEGMENTED.replacen(from, to, 1);
        assert_ne!(changed, SEGMENTED);
        reject(ANCHOR, &changed, "gst.segmented");
    }
}
