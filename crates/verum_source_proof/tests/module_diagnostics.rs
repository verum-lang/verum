//! Locations in graph diagnostics belong to submitted bytes, including
//! non-ASCII trivia, even if dependency order differs from input order.
#![cfg(unix)]

use serde_json::{Value, json};
use std::path::Path;
use verum_common::List;
use verum_proof::admission::ReplayOutcome::{
    self, Inconclusive, Rejected, ResourceExhausted, Unsupported,
};
use verum_source_proof::{
    PROFILE,
    modules::{self, ModuleFailure},
    sha256,
};

const ROOT: &str = "app.root";
const GOOD: &str = "public theorem mainproof(T:Type,x:T):T proof=x;";
const LEAF: &str = "public lemma identity(T:Type,x:T):T proof=x;";
const WORKER: &str = env!("CARGO_BIN_EXE_verum-source-replay");

fn request(files: &[(&str, &str)]) -> List<u8> {
    let files = files
        .iter()
        .map(|(name, source)| json!({"name":name,"source":source}))
        .collect::<List<Value>>();
    serde_json::to_vec(&json!({
        "schema": modules::REQUEST_SCHEMA,
        "profile": PROFILE,
        "root": ROOT,
        "modules": files.as_slice(),
    }))
    .unwrap()
    .into()
}

#[track_caller]
fn failure(files: &[(&str, &str)], outcome: ReplayOutcome, code: &str) -> ModuleFailure {
    let issue = modules::review(Path::new(WORKER), &request(files)).unwrap_err();
    assert_eq!(issue.outcome, outcome, "{issue:?}");
    assert_eq!(issue.diagnostic.code, code, "{issue:?}");
    assert!(
        !serde_json::to_string(&issue)
            .unwrap()
            .contains("private_payload"),
        "{issue:?}"
    );
    issue
}

#[track_caller]
fn location(issue: &ModuleFailure, module: &str, source: &str, exact: &str) {
    assert_eq!(issue.module.as_deref(), Some(module), "{issue:?}");
    let span = issue.span.as_ref().expect("missing source location");
    let start = source.find(exact).unwrap();
    assert_eq!(
        (span.start as usize, span.end as usize),
        (start, start + exact.len()),
        "{issue:?}"
    );
    assert_eq!(span.sha256, sha256(exact.as_bytes()));
}

#[test]
fn only_an_unambiguous_matching_range_can_be_highlighted() {
    let edge = "mount missing.lib.identity;";
    let source = format!("// π\n{edge} {GOOD}");
    let files = [(ROOT, source.as_str())];
    let mut issue = failure(&files, Rejected, "missing_module");
    let decode = |files: &[(&str, &str)]| {
        serde_json::from_slice::<modules::ModuleRequest>(&request(files)).unwrap()
    };
    let actual = decode(&files);
    assert_eq!(issue.source_fragment(&actual), Some(edge));
    assert_eq!(issue.source_fragment(&decode(&[(ROOT, GOOD)])), None);
    assert_eq!(issue.source_fragment(&decode(&[files[0], files[0]])), None);
    let original = issue.span.clone().unwrap();
    issue.span.as_mut().unwrap().start = 4; // second byte of π
    assert_eq!(issue.source_fragment(&actual), None);
    issue.span = Some(original);
    issue.span.as_mut().unwrap().sha256 = sha256(source.as_bytes());
    assert_eq!(issue.source_fragment(&actual), None);
}

#[test]
fn live_failure_location_requires_the_exact_file_and_all_its_neighbours() {
    let worker = Path::new(WORKER);
    let root =
        "mount lib.mid.identity; public theorem mainproof(T:Type,x:T):T proof=identity(T,x);";
    let valid = request(&[(ROOT, root), ("lib.mid", LEAF)]);
    let goal = modules::review(worker, &valid).unwrap().goal;
    let accepted = modules::replay(worker, worker, &valid, &goal);
    assert!(accepted.accepted_for(&valid, &goal));
    assert!(accepted.failure_location(&valid).is_none());

    let edge = "mount lib.missing.absent;";
    let mid = format!("// π🙂 private_payload\r\n{edge}\r\n{LEAF}");
    let bytes = request(&[(ROOT, root), ("lib.mid", &mid)]);
    let failed = modules::replay(worker, Path::new("never-invoked"), &bytes, &goal);
    assert_eq!(failed.outcome(), Inconclusive);
    let issue = failed.failure().unwrap();
    assert_eq!(issue.diagnostic.code, "missing_module");
    location(issue, "lib.mid", &mid, edge);
    let site = failed.failure_location(&bytes).unwrap();
    assert_eq!(site.module.as_str(), "lib.mid");
    assert_eq!(site.source_sha256.as_str(), sha256(mid.as_bytes()));
    assert_eq!(&site.span, issue.span.as_ref().unwrap());
    assert!(
        !serde_json::to_string(&site)
            .unwrap()
            .contains("private_payload")
    );

    // A stand-alone fragment digest still matches every one of these inputs.
    // None belongs to this live receipt, even the re-encoded JSON.
    for changed in [
        request(&[(ROOT, root), ("lib.mid", &format!("{mid} "))]),
        request(&[(ROOT, &format!("{root} ")), ("lib.mid", &mid)]),
        request(&[("lib.mid", &mid), (ROOT, root)]),
        List::from([bytes.as_slice(), b"\n"].concat()),
    ] {
        let decoded = serde_json::from_slice(&changed).unwrap();
        assert_eq!(issue.source_fragment(&decoded), Some(edge));
        assert!(failed.failure_location(&changed).is_none());
    }
    let normalized = request(&[(ROOT, root), ("lib.mid", &mid.replace("\r\n", "\n"))]);
    assert!(failed.failure_location(&normalized).is_none());
    assert!(failed.failure_location(&valid).is_none());
}

#[test]
fn missing_or_duplicate_files_have_no_highlight_location() {
    let worker = Path::new(WORKER);
    let goal = modules::review(worker, &request(&[(ROOT, GOOD)]))
        .unwrap()
        .goal;
    for (input, code) in [
        (request(&[]), "missing_module"),
        (request(&[(ROOT, GOOD), (ROOT, LEAF)]), "duplicate_module"),
    ] {
        let receipt = modules::replay(worker, Path::new("never-invoked"), &input, &goal);
        assert_eq!(receipt.diagnostic().unwrap().code, code);
        assert_eq!(receipt.failure().unwrap().module.as_deref(), Some(ROOT));
        assert!(receipt.failure_location(&input).is_none());
    }
}

#[test]
fn importer_points_to_the_submitted_edge_and_names_the_missing_target() {
    let root = format!("mount lib.mid.identity; {GOOD}");
    for (mount, code, target) in [
        (
            "mount lib.missing.id as local_id;",
            "missing_module",
            "lib.missing",
        ),
        (
            "mount lib.base.absent as local_id;",
            "missing_symbol",
            "absent",
        ),
    ] {
        let mid = format!("// π private_payload\r\n{mount}\n{LEAF}");
        let issue = failure(
            &[(ROOT, &root), ("lib.base", LEAF), ("lib.mid", &mid)],
            Rejected,
            code,
        );
        location(&issue, "lib.mid", &mid, mount);
        assert!(issue.diagnostic.message.contains(target));
    }
}

#[test]
fn only_a_real_cycle_is_reported_even_if_the_first_blocked_node_is_acyclic() {
    let root = format!("mount lib.left.identity; {GOOD}");
    let left = format!("mount lib.right.identity as from_right; {LEAF}");
    let closing = "mount lib.left.identity as from_left;";
    let right = format!("// private_payload\n{closing} {LEAF}");
    let mut files = [
        (ROOT, root.as_str()),
        ("lib.left", left.as_str()),
        ("lib.right", right.as_str()),
    ];
    for _ in 0..2 {
        let issue = failure(&files, Rejected, "module_cycle");
        location(&issue, "lib.right", &right, closing);
        assert!(
            issue
                .diagnostic
                .message
                .contains("lib.left -> lib.right -> lib.left")
        );
        assert!(!issue.diagnostic.message.contains(ROOT));
        files.reverse();
    }
    let own = "mount app.root.mainproof as other;";
    let source = format!("{own} {GOOD}");
    location(
        &failure(&[(ROOT, &source)], Rejected, "module_cycle"),
        ROOT,
        &source,
        own,
    );
}

#[test]
fn unsupported_items_and_elaboration_expose_locations_without_source_contents() {
    for (source, code, exact) in [
        (
            "mount lib.base.*;",
            "unsupported_mount",
            "mount lib.base.*;",
        ),
        (
            "@inline public lemma p(T:Type,x:T):T proof=x;",
            "unsupported_attributes",
            "@inline",
        ),
        (
            "lemma p(T:Type,x:T):T proof=x;",
            "unsupported_visibility",
            "lemma p(T:Type,x:T):T proof=x;",
        ),
        (
            "public theorem p(T:Type,x:T):T proof=\"private_payload\";",
            "unsupported_source_construct",
            "\"private_payload\"",
        ),
    ] {
        let source = format!("// λ\n{source}");
        let issue = failure(&[(ROOT, &source)], Unsupported, code);
        location(&issue, ROOT, &source, exact);
    }
}

#[test]
fn graph_conflicts_and_unreachable_proofs_identify_the_offending_site() {
    let duplicate = "mount lib.base.identity as again;";
    let source = format!("mount lib.base.identity; {duplicate} {GOOD}");
    let issue = failure(
        &[(ROOT, &source), ("lib.base", LEAF)],
        Rejected,
        "duplicate_import",
    );
    location(&issue, ROOT, &source, duplicate);
    let source = format!("{GOOD}\n{LEAF}");
    let issue = failure(&[(ROOT, &source)], Rejected, "ambiguous_declaration");
    location(&issue, ROOT, &source, LEAF);
    let issue = failure(
        &[(ROOT, GOOD), ("lib.unused", LEAF)],
        Rejected,
        "unused_module",
    );
    location(&issue, "lib.unused", LEAF, LEAF);
}

#[test]
fn malformed_names_and_budgets_do_not_invent_spans_or_reflect_untrusted_paths() {
    let issue = failure(
        &[(ROOT, GOOD), ("../private_payload", LEAF)],
        Rejected,
        "invalid_module_name",
    );
    assert!(issue.module.is_none() && issue.span.is_none());
    let oversized = " ".repeat(65_537);
    let issue = failure(
        &[(ROOT, GOOD), ("lib.large", &oversized)],
        ResourceExhausted,
        "module_limit",
    );
    assert_eq!(issue.module.as_deref(), Some("lib.large"));
    assert!(issue.span.is_none());
    let issue = failure(
        &[(ROOT, GOOD), ("lib.bad", "mount private_payload as ;")],
        Rejected,
        "source_parse_error",
    );
    assert_eq!(issue.module.as_deref(), Some("lib.bad"));
    assert_eq!(issue.diagnostic.stage, "parse");
}

#[test]
fn malformed_dependency_is_not_a_refutation_of_the_approved_goal() {
    let worker = Path::new(WORKER);
    let goal = modules::review(worker, &request(&[(ROOT, GOOD)]))
        .unwrap()
        .goal;
    let source = format!("mount lib.missing.identity; {GOOD}");
    let receipt = modules::replay(
        worker,
        Path::new("never-invoked"),
        &request(&[(ROOT, &source)]),
        &goal,
    );
    assert_eq!(receipt.outcome(), Inconclusive);
    assert_eq!(receipt.failure().unwrap().outcome, Rejected);
    assert_eq!(receipt.diagnostic().unwrap().code, "missing_module");
    assert!(receipt.native().is_empty() && receipt.review().is_none());
}
