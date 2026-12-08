use serde_json::json;
use verum_workbench::{Config, Studio};

fn open_studio(dir: &std::path::Path) -> Studio {
    Studio::open(Config {
        workspace: dir.to_path_buf(),
        verum: "verum".into(),
        proof: "verum".into(),
        codex: "codex".into(),
        port: 0,
    })
    .expect("open studio")
}

#[tokio::test]
async fn s3_interactive_vbc_debugger_steps_breakpoints_frames_and_variables() {
    let dir = tempfile::tempdir().unwrap();
    let src = r#"module dbg_studio;

fn helper(x: Int) -> Int {
    let doubled = x * 2;
    doubled + 1
}

fn main() -> Int {
    let a = 10;
    let b = helper(a);
    b + 21
}
"#;
    std::fs::write(dir.path().join("demo.vr"), src).unwrap();
    let studio = open_studio(dir.path());

    // 1. Set breakpoint before launch.
    let bps = studio
        .call("debug.breakpoints", json!({ "path": "demo.vr", "lines": [4] }))
        .await
        .expect("set pending breakpoints");
    assert_eq!(bps.as_array().unwrap().len(), 1);

    // 2. Start debugging with stop_on_entry = true.
    let entry = studio
        .call(
            "debug.start",
            json!({ "path": "demo.vr", "stop_on_entry": true }),
        )
        .await
        .expect("start debugger");
    assert_eq!(entry["status"], "stopped");
    assert_eq!(entry["stop_reason"], "entry");
    assert_eq!(entry["frames"].as_array().unwrap().len(), 1);
    assert!(
        entry["frames"][0]["name"]
            .as_str()
            .unwrap()
            .ends_with("main")
    );
    assert!(entry["breakpoints"][0]["verified"].as_bool().unwrap());

    // 3. Continue until hitting breakpoint inside `helper`.
    let at_bp = studio
        .call("debug.step", json!({ "action": "continue" }))
        .await
        .expect("continue to breakpoint");
    assert_eq!(at_bp["status"], "stopped");
    assert_eq!(at_bp["stop_reason"], "breakpoint");
    assert_eq!(at_bp["frames"].as_array().unwrap().len(), 2);
    assert!(
        at_bp["frames"][0]["name"]
            .as_str()
            .unwrap()
            .ends_with("helper")
    );
    assert!(at_bp["instructions_executed"].as_u64().unwrap() > 0);
    // Live CBGR counters are always structured and zero-violation on clean code.
    assert_eq!(at_bp["cbgr"]["cbgr_violations"].as_u64().unwrap(), 0);

    // 4. Inspect parent frame (frame_id = 1) via debug.state.
    let parent_state = studio
        .call("debug.state", json!({ "frame_id": 1 }))
        .await
        .expect("inspect parent frame");
    assert_eq!(parent_state["selected_frame"], 1);

    // 5. Step out back to `main`.
    let stepped_out = studio
        .call("debug.step", json!({ "action": "step_out" }))
        .await
        .expect("step out");
    assert_eq!(stepped_out["status"], "stopped");
    assert_eq!(stepped_out["frames"].as_array().unwrap().len(), 1);

    // 6. Continue to termination and verify exact return value (10 * 2 + 1) + 21 = 42.
    let finished = studio
        .call("debug.step", json!({ "action": "continue" }))
        .await
        .expect("continue to completion");
    assert_eq!(finished["status"], "terminated");
    assert_eq!(finished["return_value"], "42");

    // 7. Stop resets session cleanly to idle.
    let stopped = studio
        .call("debug.stop", json!({}))
        .await
        .expect("stop debugger");
    assert_eq!(stopped["status"], "idle");
}

#[tokio::test]
async fn s4_cbgr_heatmap_classifies_tiers_and_escape_safety() {
    let dir = tempfile::tempdir().unwrap();
    let src = r#"module cbgr_demo;

fn safe_sum(data: &List<Int>, acc: &mut Int) -> Int {
    *acc
}

fn already_checked(x: &checked Int) -> Int {
    *x
}

fn returns_ref(x: &Int) -> &Int {
    x
}

fn raw_access(x: &unsafe Int) -> Int {
    *x
}
"#;
    std::fs::write(dir.path().join("cbgr.vr"), src).unwrap();
    let studio = open_studio(dir.path());

    let report = studio
        .call("inspect.cbgr_heatmap", json!({ "path": "cbgr.vr" }))
        .await
        .expect("cbgr heatmap");
    assert_eq!(report["parsed"], true);
    let refs = report["refs"].as_array().unwrap();
    assert_eq!(refs.len(), 6, "expected 6 references: {refs:?}");

    // `data: &List<Int>` and `acc: &mut Int` in `safe_sum` are Tier 0 and promotable.
    assert_eq!(report["summary"]["promotable_count"], 2);
    assert_eq!(report["summary"]["tier0_count"], 4);
    assert_eq!(report["summary"]["tier1_count"], 1);
    assert_eq!(report["summary"]["tier2_count"], 1);
    assert_eq!(report["summary"]["estimated_saved_ns"], 30);

    // `returns_ref`'s parameter and return ref are conservatively non-promotable.
    let returns_ref_entries: Vec<_> = refs
        .iter()
        .filter(|r| r["function"] == "returns_ref")
        .collect();
    assert_eq!(returns_ref_entries.len(), 2);
    assert!(returns_ref_entries.iter().all(|r| r["promotable"] == false));

    // Exact byte offset verification for promotable entries.
    for r in refs.iter().filter(|r| r["promotable"] == true) {
        let from = r["from_offset"].as_u64().unwrap() as usize;
        let to = r["to_offset"].as_u64().unwrap() as usize;
        assert!(src[from..to].starts_with('&'));
        assert!(r["replacement"].as_str().unwrap().starts_with("&checked"));
    }
}

#[tokio::test]
async fn s4_proof_infoview_extracts_goals_honesty_and_zero_solver_leaks() {
    let dir = tempfile::tempdir().unwrap();
    let src = r#"module proof_demo;

@verify(formal)
fn abs_nonneg(x: Int) -> Int
    requires x > -1000
    ensures result >= 0
{
    if x < 0 { -x } else { x }
}

fn vacuous_fn(x: Int) -> Int
    ensures true
{
    x
}

theorem refl_int(x: Int): x == x {
    proof {
        show x == x by trivial;
    }
}
"#;
    std::fs::write(dir.path().join("proofs.vr"), src).unwrap();
    let studio = open_studio(dir.path());

    let report = studio
        .call(
            "inspect.proof_infoview",
            json!({ "path": "proofs.vr", "line": 6 }),
        )
        .await
        .expect("proof infoview");
    assert_eq!(report["parsed"], true);
    assert_eq!(report["summary"]["theorems"], 1);
    assert_eq!(report["summary"]["contract_fns"], 2);
    assert!(report["summary"]["honesty_blocks"].as_u64().unwrap() >= 1);

    let items = report["items"].as_array().unwrap();
    let abs = items.iter().find(|i| i["name"] == "abs_nonneg").unwrap();
    assert_eq!(abs["active"], true);
    assert_eq!(abs["honesty_status"], "sound");
    assert_eq!(abs["verify_mode"], "formal");
    assert_eq!(abs["obligations"].as_array().unwrap().len(), 2);

    let vacuous = items.iter().find(|i| i["name"] == "vacuous_fn").unwrap();
    assert_eq!(vacuous["honesty_status"], "blocked");
    assert!(
        vacuous["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["code"] == "ARH-002")
    );

    let th = items.iter().find(|i| i["name"] == "refl_int").unwrap();
    assert_eq!(th["kind"], "theorem");
    assert_eq!(th["proof_profile"], "verum-source-pi-id/1");

    // Invariant: third-party SMT backend names must never appear in Studio API output.
    let serialized = report.to_string().to_lowercase();
    assert!(!serialized.contains("z3"), "solver leak: {serialized}");
    assert!(!serialized.contains("cvc5"), "solver leak: {serialized}");
}
