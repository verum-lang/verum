//! A diamond must close over the exact same leaf and exact local names.
#![cfg(unix)]

use serde_json::{Value, json};
use std::path::Path;
use verum_common::List;
use verum_proof::admission::{MAX_BYTES, ReplayOutcome};
use verum_source_proof::{
    PROFILE,
    modules::{self, ModuleGoal, ModuleReceipt},
    sha256,
};

const WORKER: &str = env!("CARGO_BIN_EXE_verum-source-replay");
const FIRST: &str = "mount demo.left.pass as keep;";
const SECOND: &str = "mount demo.right.turn as flip;";
const ROOT: &str = "public theorem choose(T:Type, x:T, y:T):T proof=keep(T,flip(T,x,y),x);";
const LEAF: &str = "public theorem select_value(T:Type, x:T, y:T):T proof=x;";

fn diamond(mounts: [&str; 2], leaf: &str, reverse: bool) -> List<u8> {
    let mut files = [
        json!({"name":"demo.root","source":format!("{}\n// λ\n{}\n{ROOT}",mounts[0],mounts[1])}),
        json!({"name":"demo.base","source":leaf}),
        json!({"name":"demo.right","source":"mount demo.base.select_value; public theorem turn(T:Type,x:T,y:T):T proof=select_value(T,y,x);"}),
        json!({"name":"demo.left","source":"mount demo.base.select_value; public theorem pass(T:Type,x:T,y:T):T proof=select_value(T,x,y);"}),
    ];
    if reverse {
        files.reverse();
    }
    serde_json::to_vec(&json!({"schema":modules::REQUEST_SCHEMA,"profile":PROFILE,"root":"demo.root","modules":files})).unwrap().into()
}

fn run(input: &[u8], pin: &ModuleGoal) -> ModuleReceipt {
    modules::replay(Path::new(WORKER), Path::new(WORKER), input, pin)
}

fn pin(input: &[u8]) -> ModuleGoal {
    modules::review(Path::new(WORKER), input).unwrap().goal
}

#[test]
fn only_mount_and_bundle_order_are_insignificant() {
    let input = diamond([FIRST, SECOND], LEAF, false);
    let goal = pin(&input);
    let names: List<_> = goal.nodes.iter().map(|m| m.name.as_str()).collect();
    assert_eq!(
        names.as_slice(),
        ["demo.base", "demo.left", "demo.right", "demo.root"]
    );
    assert_eq!(
        goal.nodes[1].imports[0].module,
        goal.nodes[2].imports[0].module
    );
    let mut raw_hash = None;
    for (reverse, swap) in [(false, false), (true, false), (true, true)] {
        let bytes = diamond(
            if swap {
                [SECOND, FIRST]
            } else {
                [FIRST, SECOND]
            },
            LEAF,
            reverse,
        );
        let result = run(&bytes, &goal);
        assert_eq!(
            result.outcome(),
            ReplayOutcome::Accepted,
            "{:?}",
            result.diagnostic()
        );
        assert_eq!(result.native().len(), 4);
        let proof = result.review().unwrap();
        assert_eq!(proof.goal, goal);
        let source = &proof.evidence[3].source;
        assert_eq!(
            source.span.as_ref().unwrap().sha256,
            sha256(ROOT.as_bytes())
        );
        if let Some(previous) = raw_hash {
            assert_eq!(previous != source.sha256, swap);
        }
        raw_hash = Some(source.sha256.clone());
        let wire = serde_json::to_value(&result).unwrap();
        assert_eq!(wire["request_sha256"], sha256(&bytes));
        assert_eq!(wire["outcome"], "accepted");
        for (node, record) in goal.nodes.iter().zip(&proof.evidence) {
            assert_eq!(
                node.judgment_sha256.as_str(),
                sha256(&serde_json::to_vec(&record.judgment).unwrap())
            );
        }
    }
}

#[test]
fn same_signature_different_proof_or_swapped_aliases_cannot_reuse_a_pin() {
    let goal = pin(&diamond([FIRST, SECOND], LEAF, false));
    let changed = diamond([FIRST, SECOND], &LEAF.replace("proof=x", "proof=y"), false);
    let retargeted = diamond(
        [
            "mount demo.left.pass as flip;",
            "mount demo.right.turn as keep;",
        ],
        LEAF,
        false,
    );
    for (bytes, offender) in [(changed, "demo.base"), (retargeted, "demo.root")] {
        let other = pin(&bytes);
        for (a, b) in goal.nodes.iter().zip(&other.nodes) {
            assert_eq!(a.statement_sha256, b.statement_sha256);
        }
        assert_ne!(
            other.nodes[3].judgment_sha256,
            goal.nodes[3].judgment_sha256
        );
        let result = run(&bytes, &goal);
        assert_eq!(result.outcome(), ReplayOutcome::Inconclusive);
        assert_eq!(result.failure().unwrap().module.as_deref(), Some(offender));
        assert_eq!(result.diagnostic().unwrap().code, "module_goal_mismatch");
        assert!(result.native().is_empty());
    }
}

#[test]
fn source_refusals_do_not_refute_the_approved_goal() {
    let input = diamond([FIRST, SECOND], LEAF, false);
    let goal = pin(&input);
    let bad = diamond([FIRST, SECOND], &LEAF.replace("proof=x", "proof=T"), false);
    let receipt = run(&bad, &goal);
    assert_eq!(receipt.outcome(), ReplayOutcome::Inconclusive);
    let failure = receipt.failure().unwrap();
    assert_eq!(failure.outcome, ReplayOutcome::Rejected);
    assert_eq!(failure.module.as_deref(), Some("demo.base"));
    assert_eq!(failure.diagnostic.code, "ill_typed_source");
    assert!(failure.span.is_some());
    assert!(receipt.native().is_empty());
    let interrupted = modules::replay(
        Path::new(WORKER),
        Path::new("/no/verum-proof"),
        &input,
        &goal,
    );
    assert_eq!(interrupted.outcome(), ReplayOutcome::Inconclusive);
    assert_eq!(interrupted.native().len(), 1);
    assert_eq!(
        interrupted.failure().unwrap().module.as_deref(),
        Some("demo.base")
    );
    let oversized = run(&vec![b' '; MAX_BYTES + 1], &goal);
    assert_eq!(oversized.outcome(), ReplayOutcome::ResourceExhausted);
    assert!(oversized.source_worker().installed.is_none());
}

#[test]
fn identity_pin_and_each_transitive_statement_are_checked_before_native() {
    let bytes = diamond([FIRST, SECOND], LEAF, false);
    let goal = pin(&bytes);
    for path in [
        "/checker",
        "/elaborator",
        "/root",
        "/nodes/0/statement_sha256",
        "/nodes/0/judgment_sha256",
        "/nodes/0/span/sha256",
        "/nodes/0/canonical_sha256",
        "/nodes/2/imports/0/alias",
        "/nodes/2/imports/0/declaration",
        "/nodes/3/statement_sha256",
    ] {
        let mut changed = json!(goal);
        *changed.pointer_mut(path).unwrap() = json!(sha256(b"wrong"));
        let receipt = run(&bytes, &serde_json::from_value(changed).unwrap());
        assert_eq!(
            receipt.diagnostic().unwrap().code,
            "module_goal_mismatch",
            "{path}"
        );
        assert!(receipt.native().is_empty());
    }
    let mut unknown = goal;
    unknown.schema = "verum-module-goal/2".into();
    let receipt = run(&bytes, &unknown);
    assert_eq!(receipt.outcome(), ReplayOutcome::Unsupported);
    assert!(receipt.source_worker().installed.is_none());
    assert!(serde_json::from_value::<ModuleGoal>(json!({"accepted":true})).is_err());
}

#[test]
fn deep_imports_are_bounded_before_proof_expansion() {
    let mut files = List::<Value>::new();
    files.push(json!({"name":"p0","source":"public theorem proof0(T:Type,x:T):T proof=x;"}));
    for i in 1..32 {
        let prev = i - 1;
        let source = format!(
            "mount p{prev}.proof{prev}; public theorem proof{i}(T:Type,x:T):T proof=proof{prev}(T,x);"
        );
        files.push(json!({"name":format!("p{i}"),"source":source}));
    }
    let bytes = serde_json::to_vec(
        &json!({"schema":modules::REQUEST_SCHEMA,"profile":PROFILE,"root":"p31","modules":files}),
    )
    .unwrap();
    // With two formal parameters per proof all 32 files fit. A third
    // binder per level is a valid local proof but exceeds global depth.
    let reviewed = pin(&bytes);
    assert_eq!(reviewed.nodes.len(), 32);
    let deeper = std::str::from_utf8(&bytes)
        .unwrap()
        .replace("T:Type,x:T", "T:Type,x:T,y:T")
        .replace("(T,x);", "(T,x,x);");
    let failure = modules::review(Path::new(WORKER), deeper.as_bytes())
        .err()
        .expect("depth limit was ignored");
    assert_eq!(
        failure.outcome,
        ReplayOutcome::ResourceExhausted,
        "{:?}",
        failure.diagnostic
    );
    assert_eq!(failure.diagnostic.code, "structural_limit");
}

#[test]
fn positional_arrays_or_duplicate_names_are_not_module_records() {
    let profile = PROFILE;
    let schema = modules::REQUEST_SCHEMA;
    for request in [
        json!([schema, profile, "base", [["base", LEAF]]]).to_string(),
        json!({"schema":schema,"profile":profile,"root":"base","modules":[["base",LEAF]]})
            .to_string(),
        format!(
            r#"{{"schema":"{schema}","profile":"{profile}","root":"base","root":"base","modules":[]}}"#
        ),
    ] {
        let error = modules::review(Path::new(WORKER), request.as_bytes()).unwrap_err();
        assert_eq!(error.diagnostic.code, "invalid_module_request");
    }
}

#[test]
fn tiny_output_budget_cannot_truncate_a_worker_receipt_into_success() {
    const CHILD: &str = "VERUM_MODULE_SMALL_LIMIT_CHILD";
    if std::env::var_os(CHILD).is_none() {
        let result=std::process::Command::new("/bin/sh")
            .args(["-c",r#"ulimit -f 1 && exec "$0" --exact tiny_output_budget_cannot_truncate_a_worker_receipt_into_success"#])
            .arg(std::env::current_exe().unwrap()).env(CHILD,"1").output().unwrap();
        assert!(result.status.success(), "{result:?}");
        return;
    }
    let bytes=serde_json::to_vec(&json!({"schema":modules::REQUEST_SCHEMA,"profile":PROFILE,
        "root":"consumer","modules":[{"name":"base","source":LEAF},
        {"name":"consumer","source":"mount base.select_value; public theorem t(T:Type,x:T):T proof=select_value(T,x,x);"}]})).unwrap();
    let failure = modules::review(Path::new(WORKER), &bytes).unwrap_err();
    assert_eq!(
        failure.outcome,
        ReplayOutcome::ResourceExhausted,
        "{failure:?}"
    );
    assert_eq!(failure.diagnostic.code, "output_limit");
}

#[test]
fn concrete_levels_are_preserved_and_implicit_level_capture_is_forbidden() {
    let bundle = |producer: &str, consumer: &str| {
        serde_json::to_vec(&json!({"schema":modules::REQUEST_SCHEMA,
        "profile":PROFILE,"root":"m","modules":[{"name":"m","source":consumer},{"name":"dep","source":producer}]})).unwrap()
    };
    let consumer =
        "mount dep.keep; public theorem proof_at_level(A:Type(1),x:A):A proof=keep(A,x);";
    let producer = "public theorem keep(A:Type(1),x:A):A proof=x;";
    let valid = bundle(producer, consumer);
    let goal = pin(&valid);
    assert_eq!(run(&valid, &goal).outcome(), ReplayOutcome::Accepted);
    let changed = bundle(&producer.replace("Type(1)", "Type(0)"), consumer);
    let wrong = modules::review(Path::new(WORKER), &changed).unwrap_err();
    assert_eq!(wrong.diagnostic.code, "ill_typed_source");
    let poly = bundle(
        "public theorem keep<universe u>(A:Type(u),x:A):A proof=x;",
        consumer,
    );
    let error = modules::review(Path::new(WORKER), &poly).unwrap_err();
    assert_eq!(error.outcome, ReplayOutcome::Unsupported);
}
