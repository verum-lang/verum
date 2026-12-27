//! Compose two actual imports. The root has no uniqueness parameter.
use super::{LAW, exact, relabel, telescope, unique_prefix};
use serde_json::json;
use std::{
    env,
    path::{Path, PathBuf},
};
use verum_common::List;
use verum_proof::{admission::ReplayOutcome, proof_checker::Term};
use verum_source_proof::{PROFILE, modules, sha256};

const ROOT: &str = include_str!("exact_for_sorted.vr");

// Under xs, sorted(xs), compatible and retained, the offsets of C, I,
// key, mem and xs are 20, 15, 14, 13 and 3. Every membership refers
// to that same xs. Both imported proofs occur only on the proof side.
fn statement(empty_origin: bool) -> Term {
    let (v, pi, app, eq, sigma) = (Term::var, Term::pi, Term::app, Term::id_ty, Term::sigma);
    let u = || Term::universe(0);
    let binary = |body, a, b| app(app(Term::lam(u(), Term::lam(u(), body)), a), b);
    let iff = |a, b| binary(sigma(pi(v(1), v(1)), pi(v(1), v(3))), a, b);
    let member = |depth: usize| app(app(v(13 + depth), v(3 + depth)), v(0));

    // Each retained i has a compatible member q with key(q) = i, and conversely.
    let owner = sigma(
        v(21),
        sigma(
            member(2),
            sigma(eq(v(18), app(v(17), v(1)), v(2)), app(v(5), v(2))),
        ),
    );
    let image = pi(v(15), iff(app(v(1), v(0)), owner));

    // For each member p, keeping its ID is equivalent to compatibility.
    let kept = sigma(
        v(17),
        sigma(app(v(3), v(0)), eq(v(19), v(1), app(v(18), v(3)))),
    );
    let rows = pi(v(20), pi(member(1), iff(kept, app(v(3), v(1)))));
    // At depth three nil is 21 and xs is 6. The control demands
    // membership of the witness in the empty list only in this clause.
    let origin_member = if empty_origin {
        app(app(v(16), v(21)), v(0))
    } else {
        member(3)
    };
    let origin = sigma(
        v(22),
        sigma(origin_member, eq(v(19), app(v(18), v(1)), v(3))),
    );
    let no_invention = pi(v(15), pi(app(v(1), v(0)), origin));
    let exact = binary(sigma(v(1), v(1)), rows, no_invention);

    unique_prefix(telescope(
        [v(15), app(v(9), v(0)), pi(v(18), u()), pi(v(14), u())],
        iff(image, exact),
    ))
}

fn request(exact: &str, root: &str) -> List<u8> {
    serde_json::to_vec(&json!({
        "schema": modules::REQUEST_SCHEMA, "profile": PROFILE, "root": "gst.goal",
        "modules": [
            {"name":"gst.unique","source":LAW},
            {"name":"gst.exact","source":exact},
            {"name":"gst.goal","source":root}
        ]
    }))
    .unwrap()
    .into()
}

#[test]
fn sortedness_supplies_uniqueness_for_the_actual_candidate_list() {
    let source = Path::new(env!("CARGO_BIN_EXE_verum-source-replay"));
    let native = env::var_os("VERUM_NATIVE_WORKER")
        .map(PathBuf::from)
        .unwrap_or_else(|| source.to_owned());
    let exact = exact::theorem();
    let bytes = request(&exact, ROOT);
    let review = modules::review(source, &bytes).unwrap();

    // Check every source, dependency and independently reconstructed type
    // before using the reviewed goal for this test.
    let expected = [
        (
            "gst.exact",
            "exact_membership",
            exact.as_str(),
            exact::statement(false),
        ),
        ("gst.unique", "unique_ids", LAW, super::statement(false)),
        ("gst.goal", "exact_for_sorted", ROOT, statement(false)),
    ];
    assert_eq!(review.evidence.len(), expected.len());
    for (node, (name, symbol, text, ty)) in review.evidence.iter().zip(&expected) {
        assert_eq!(node.name.as_str(), *name);
        assert_eq!(node.source.declaration.as_str(), *symbol);
        assert_eq!(node.source.sha256, sha256(text.as_bytes()));
        assert_eq!(&node.judgment.statement, ty);
        assert_eq!(&node.judgment.certificate.claimed_type, ty);
    }
    let [image, unique, root] = review.evidence.as_slice() else {
        unreachable!()
    };
    assert!(image.imports.is_empty() && unique.imports.is_empty());
    assert_eq!(root.imports.len(), 2);
    for (import, node) in root.imports.iter().zip([image, unique]) {
        assert_eq!(import.module, node.name);
        assert_eq!(import.declaration, node.source.declaration.as_str());
        assert_eq!(import.alias, import.declaration);
    }
    let receipt = modules::replay(source, &native, &bytes, &review.goal);
    assert!(
        receipt.accepted_for(&bytes, &review.goal),
        "{:?}",
        receipt.diagnostic()
    );
    assert_eq!(receipt.native().len(), 3);
    relabel::check("exact_for_sorted", &root.judgment, statement(true));

    let use_site = "|p:C| mem(xs,p)";
    assert_eq!(ROOT.matches(use_site).count(), 1);
    let wrong = request(&exact, &ROOT.replace(use_site, "|p:C| mem(nil,p)"));
    let failure = modules::review(source, &wrong).unwrap_err();
    assert_eq!(failure.outcome, ReplayOutcome::Rejected);
    assert_eq!(failure.module.as_deref(), Some("gst.goal"));
    assert_eq!(failure.diagnostic.code, "ill_typed_source");
    let stale = modules::replay(source, &native, &wrong, &review.goal);
    assert!(!stale.accepted_for(&wrong, &review.goal));
    assert_eq!(stale.outcome(), ReplayOutcome::Inconclusive);
    assert!(stale.native().is_empty());
}
