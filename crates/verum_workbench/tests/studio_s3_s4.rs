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

#[tokio::test]
async fn t5585_in_process_check_snapshot_succeeds_fails_and_preserves_open_buffer() {
    let dir = tempfile::tempdir().unwrap();
    let valid_src = "fn main() -> Int { 42 }\n";
    let broken_src = "fn main() -> Int { missing_symbol_xyz }\n";
    std::fs::write(dir.path().join("check.vr"), valid_src).unwrap();
    // Default `verum` executable name routes OperationKind::Check to warm
    // in-process `verum/checkSnapshot` instead of spawning a cold subprocess.
    let studio = open_studio(dir.path());

    // 1. Open/warm the document with valid_src via language.request first.
    let analysis = studio
        .call(
            "language.request",
            json!({ "path": "check.vr", "source": valid_src, "method": "analyze" }),
        )
        .await
        .expect("warm analyze");
    let open_hash = analysis["source_hash"].as_str().unwrap().to_owned();

    // 2. Run in-process check on valid_src.
    let started = studio
        .call(
            "operation.start",
            json!({ "kind": "check", "path": "check.vr", "source": valid_src }),
        )
        .await
        .expect("start valid check");
    let id = started["id"].as_str().unwrap().to_owned();
    let receipt = loop {
        let r = studio
            .call("operation.read", json!({ "id": id }))
            .await
            .expect("read valid check receipt");
        if r["status"] != "running" {
            break r;
        }
        tokio::time::sleep(std::time::Duration::from_millis(5)).await;
    };
    assert_eq!(receipt["status"], "succeeded", "receipt: {receipt:?}");
    assert_eq!(receipt["exit_code"], 0);
    assert!(receipt["check_snapshot"].is_null(), "in-process check must not create sibling tempfile");
    assert!(receipt["evidence_path"].as_str().is_some());
    assert!(
        std::path::Path::new(receipt["evidence_path"].as_str().unwrap())
            .join("receipt.json")
            .exists(),
        "in-process receipt.json must be persisted for Jobs::restore()"
    );

    // 3. Run in-process transient check on broken_src without clobbering the warm open buffer.
    let started_bad = studio
        .call(
            "operation.start",
            json!({ "kind": "check", "path": "check.vr", "source": broken_src }),
        )
        .await
        .expect("start failing check");
    let bad_id = started_bad["id"].as_str().unwrap().to_owned();
    let bad_receipt = loop {
        let r = studio
            .call("operation.read", json!({ "id": bad_id }))
            .await
            .expect("read failing check receipt");
        if r["status"] != "running" {
            break r;
        }
        tokio::time::sleep(std::time::Duration::from_millis(5)).await;
    };
    assert_eq!(bad_receipt["status"], "failed", "receipt: {bad_receipt:?}");
    assert_eq!(bad_receipt["exit_code"], 1);
    let stderr = bad_receipt["stderr"].as_str().unwrap_or("");
    assert!(
        stderr.contains("-->") && stderr.contains("check.vr:"),
        "stderr must include clickable source span for Studio UI: {stderr}"
    );
    let lower = bad_receipt.to_string().to_lowercase();
    assert!(!lower.contains("z3") && !lower.contains("cvc5"), "solver leak: {lower}");

    // 4. Confirm the previously warm open editor buffer was NOT overwritten by the transient check.
    let after_analysis = studio
        .call(
            "language.request",
            json!({ "path": "check.vr", "source": valid_src, "method": "analyze" }),
        )
        .await
        .expect("re-analyze open buffer");
    assert_eq!(after_analysis["source_hash"], open_hash);
    assert!(
        after_analysis["result"]["diagnostics"]
            .as_array()
            .is_some_and(|d| d.is_empty()),
        "open buffer diagnostics must stay clean after transient check: {after_analysis:?}"
    );
}

#[tokio::test]
async fn t5592_impl_honesty_cbgr_escape_negative_controls_and_semantic_proposal_gate() {
    let dir = tempfile::tempdir().unwrap();
    let src = r#"module gate_controls;

type Foo is { v: Int };
type Bar is { v: Int };

implement Foo {
    fn bad(x: Int) -> Int
        ensures true
    {
        x
    }
    fn len(&self) -> Int
        ensures result >= 0
    {
        self.v
    }
}

implement Bar {
    fn len(&self) -> Int
        ensures result >= 0
    {
        self.v
    }
}

fn stash(x: &Int, out: &mut List<&Int>) {
    out.push(x);
}
"#;
    std::fs::write(dir.path().join("controls.vr"), src).unwrap();
    let studio = open_studio(dir.path());

    // 1. Impl method `Foo.bad` with `ensures true` MUST be blocked in BOTH proposal.verify AND proof_infoview.
    let infoview = studio
        .call("inspect.proof_infoview", json!({ "path": "controls.vr" }))
        .await
        .expect("proof infoview");
    let items = infoview["items"].as_array().unwrap();
    let foo_bad = items
        .iter()
        .find(|i| i["name"] == "Foo.bad")
        .expect("qualified Foo.bad item must exist");
    assert_eq!(
        foo_bad["honesty_status"], "blocked",
        "implement method with `ensures true` must never report sound: {foo_bad:?}"
    );
    assert!(
        items.iter().any(|i| i["name"] == "Foo.len")
            && items.iter().any(|i| i["name"] == "Bar.len"),
        "Foo.len and Bar.len must remain distinct: {items:?}"
    );

    // 2. CBGR escape negative control: `stash(x: &Int, out: &mut List<&Int>) { out.push(x); }`
    // MUST NOT mark `x` as promotable.
    let cbgr = studio
        .call("inspect.cbgr_heatmap", json!({ "path": "controls.vr" }))
        .await
        .expect("cbgr heatmap");
    let stash_refs: Vec<_> = cbgr["refs"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|r| r["function"] == "stash")
        .collect();
    assert!(!stash_refs.is_empty(), "expected stash ref entries");
    let first_param = stash_refs[0];
    assert_eq!(
        first_param["promotable"], false,
        "reference passed into out.push(x) must NOT be falsely marked promotable: {first_param:?}"
    );

    // 3. Semantic proposal.verify catches hallucinated symbol via warm checkSnapshot delta.
    let proposed = "module gate_controls;\nfn main() -> Int { nonexistent_hallucinated_api(1) }\n";
    let verdict = studio
        .call(
            "proposal.verify",
            json!({ "path": "controls.vr", "before": "module gate_controls;\nfn main() -> Int { 1 }\n", "source": proposed }),
        )
        .await
        .expect("proposal verify");
    let tc = &verdict["type_check"];
    assert_eq!(tc["ok"], false, "hallucinated API must fail proposal type_check: {verdict:?}");
    assert!(
        tc["errors_after"].as_u64().unwrap_or(0) > 0
            && !tc["new_diagnostics"].as_array().unwrap().is_empty(),
        "new_diagnostics must report the hallucinated API: {verdict:?}"
    );

    // 4. Zero solver leaks across all Studio responses & new agent tool catalog.
    let catalog = verum_workbench::agent_tools::catalog();
    let names: Vec<_> = catalog
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|t| t["name"].as_str())
        .collect();
    for expected in [
        "verum_grep",
        "verum_cbgr",
        "verum_proof_view",
        "verum_verify_proposal",
        "verum_explain",
    ] {
        assert!(names.contains(&expected), "missing Verum agent tool {expected}");
    }
    for payload in [&infoview, &cbgr, &verdict, &catalog] {
        let lower = payload.to_string().to_lowercase();
        assert!(!lower.contains("z3") && !lower.contains("cvc5"), "solver leak: {lower}");
    }
}

#[test]
fn proof_infoview_exposes_cursor_goal_refinement_sites_and_axiom_dependencies() {
    let source = r#"
axiom base_nonneg(x: Int): x * x >= 0;

theorem sq_nonneg(x: Int)
    requires x >= 0
    ensures x * x >= 0
{
    proof {
        have h1: x >= 0 by assumption;
        show x * x >= 0 by base_nonneg
    }
}

fn safe_div(a: Int, b: Int{!= 0}) -> Int {
    a / b
}
"#;
    let report = verum_workbench::inspect::proof_infoview(source, Some(10));
    assert!(report.parsed);
    let th = report
        .items
        .iter()
        .find(|i| i.name.as_str() == "sq_nonneg")
        .expect("sq_nonneg theorem");
    assert!(th.active);
    let cg = th.cursor_goal.as_ref().expect("cursor_goal");
    assert!(
        cg.hypotheses.iter().any(|h| h.as_str().contains("requires x >= 0")),
        "expected requires hypothesis, got {:?}",
        cg.hypotheses
    );
    assert!(
        cg.hypotheses.iter().any(|h| h.as_str().contains("have h1")),
        "expected preceding have hypothesis, got {:?}",
        cg.hypotheses
    );
    assert!(th.uses_axiom, "expected axiom dependency flag");
    assert!(
        th.dependencies
            .iter()
            .any(|d| d.name.as_str() == "base_nonneg" && d.kind == "axiom"),
        "expected base_nonneg axiom dependency, got {:?}",
        th.dependencies
    );

    let div = report
        .items
        .iter()
        .find(|i| i.name.as_str() == "safe_div")
        .expect("safe_div refined fn");
    assert_eq!(div.refinement_sites.len(), 1);
    assert!(
        div.refinement_sites[0].character > 0,
        "expected non-zero refinement column, got {:?}",
        div.refinement_sites[0]
    );

    let serialized = serde_json::to_string(&report).unwrap().to_lowercase();
    assert!(!serialized.contains("z3") && !serialized.contains("cvc5"));
}
