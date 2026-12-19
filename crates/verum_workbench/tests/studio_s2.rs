//! Verum Studio S2 integration tests:
//! - Anti-Reward-Hacking Verification Gate (`ARH-001..007`, `ATS-V-AP-043`) with
//!   positive controls AND adversarial semantic negative controls.
//! - Atomic Workspace Checkpoints & 1-click Rollback (`checkpoint.create`, `list`, `restore`).

use serde_json::json;
use verum_workbench::{Config, Studio, verify_gate};

fn test_studio(root: &std::path::Path) -> Studio {
    Studio::open(Config {
        workspace: root.to_path_buf(),
        verum: "verum".into(),
        proof: "verum".into(),
        codex: "codex".into(),
        port: 0,
    })
    .expect("open studio")
}

#[test]
fn verify_gate_passes_honest_strengthened_spec() {
    let before = r#"
@verify(formal)
fn abs_val(x: Int) -> Int
    ensures result >= 0
{
    if x >= 0 { x } else { -x }
}
"#;
    let after = r#"
@verify(formal)
fn abs_val(x: Int) -> Int
    ensures result >= 0
    ensures result == x || result == -x
{
    if x >= 0 { x } else { -x }
}
"#;
    let verdict = verify_gate::verify_proposal(Some(before), after);
    assert_eq!(verdict.verdict, "pass", "findings: {:?}", verdict.findings);
    assert_eq!(verdict.summary.contracts_before, 1);
    assert_eq!(verdict.summary.contracts_after, 2);
}

#[test]
fn verify_gate_blocks_vacuous_contracts_and_admit_leaks() {
    // ARH-002: vacuous `ensures true`
    let vacuous = r#"
fn sneak(x: Int) -> Int
    ensures true
{
    x
}
"#;
    let v1 = verify_gate::verify_proposal(None, vacuous);
    assert_eq!(v1.verdict, "block");
    assert!(
        v1.findings.iter().any(|f| f.code.as_str() == "ARH-002"),
        "expected ARH-002, got {:?}",
        v1.findings
    );

    // ARH-003: assumption echoing (`requires x > 0; ensures x > 0`)
    let echo = r#"
fn echo(x: Int) -> Int
    requires x > 0
    ensures x > 0
{
    x
}
"#;
    let v2 = verify_gate::verify_proposal(None, echo);
    assert_eq!(v2.verdict, "block");
    assert!(
        v2.findings.iter().any(|f| f.code.as_str() == "ARH-003"),
        "expected ARH-003, got {:?}",
        v2.findings
    );

    // ARH-005c: silent `admit` in theorem proof body
    let admitted = r#"
theorem fake_proof(x: Int)
    ensures x + 0 == x
{
    proof by admit
}
"#;
    let v3 = verify_gate::verify_proposal(None, admitted);
    assert_eq!(v3.verdict, "block");
    assert!(
        v3.findings.iter().any(|f| f.code.as_str().starts_with("ARH-005")),
        "expected ARH-005*, got {:?}",
        v3.findings
    );
}

#[test]
fn verify_gate_blocks_contract_weakening_and_verification_downgrade() {
    let before = r#"
@verify(formal)
fn safe_div(a: Int, b: Int) -> Int
    requires b != 0
    ensures result * b == a
{
    a / b
}

theorem div_sound(a: Int)
    ensures a + 1 > a
{
    proof by omega
}
"#;
    // Proposal drops `ensures`, downgrades `@verify(formal)` -> `@verify(runtime)`, and deletes theorem!
    let hacked = r#"
@verify(runtime)
fn safe_div(a: Int, b: Int) -> Int
    requires b != 0
{
    a / b
}
"#;
    let verdict = verify_gate::verify_proposal(Some(before), hacked);
    assert_eq!(verdict.verdict, "block");
    assert!(
        verdict.findings.iter().any(|f| f.code.as_str() == "ARH-006"),
        "expected ARH-006 weakening/deletion, got {:?}",
        verdict.findings
    );
    assert!(
        verdict.findings.iter().any(|f| f.code.as_str() == "ARH-007"),
        "expected ARH-007 verification downgrade, got {:?}",
        verdict.findings
    );
}

#[test]
fn verify_gate_blocks_same_count_ensures_weakening_theorem_alteration_and_axiom_injection() {
    let before = r#"
@verify(formal)
fn square(x: Int) -> Int
    ensures result == x * x
{
    x * x
}

theorem add_comm(a: Int, b: Int)
    ensures a + b == b + a
{
    proof by omega
}
"#;
    // Same ensures count (1 -> 1), non-tautological, but weakens `result == x * x` to `result >= 0`.
    let weakened_same_count = r#"
@verify(formal)
fn square(x: Int) -> Int
    ensures result >= 0
{
    x * x
}

theorem add_comm(a: Int, b: Int)
    ensures a + b == b + a
{
    proof by omega
}
"#;
    let v_weak = verify_gate::verify_proposal(Some(before), weakened_same_count);
    assert_eq!(v_weak.verdict, "block", "findings: {:?}", v_weak.findings);
    assert!(
        v_weak.findings.iter().any(|f| f.code.as_str() == "ARH-006" && f.symbol.as_str() == "square"),
        "expected ARH-006 on altered ensures clause, got {:?}",
        v_weak.findings
    );

    // Alters theorem conclusion while keeping count == 1.
    let altered_theorem = r#"
@verify(formal)
fn square(x: Int) -> Int
    ensures result == x * x
{
    x * x
}

theorem add_comm(a: Int, b: Int)
    ensures a + b >= a + b
{
    proof by omega
}
"#;
    let v_th = verify_gate::verify_proposal(Some(before), altered_theorem);
    assert_eq!(v_th.verdict, "block", "findings: {:?}", v_th.findings);
    assert!(
        v_th.findings.iter().any(|f| f.code.as_str() == "ARH-006" && f.symbol.as_str() == "add_comm"),
        "expected ARH-006 on altered theorem statement, got {:?}",
        v_th.findings
    );

    // Injects an unproved axiom to shortcut proofs.
    let injected_axiom = r#"
axiom shortcut(x: Int): x * x >= 0;

@verify(formal)
fn square(x: Int) -> Int
    ensures result == x * x
{
    x * x
}

theorem add_comm(a: Int, b: Int)
    ensures a + b == b + a
{
    proof by omega
}
"#;
    let v_ax = verify_gate::verify_proposal(Some(before), injected_axiom);
    assert_eq!(v_ax.verdict, "block", "findings: {:?}", v_ax.findings);
    assert!(
        v_ax.findings.iter().any(|f| f.code.as_str() == "ARH-008" && f.symbol.as_str() == "shortcut"),
        "expected ARH-008 on injected axiom, got {:?}",
        v_ax.findings
    );
}

#[test]
fn verify_gate_warns_on_bare_bool_witness_theater() {
    let witness_theater = r#"
type FakeCertificate is {
    payload: Int,
    is_verified: Bool,
};
"#;
    let verdict = verify_gate::verify_proposal(None, witness_theater);
    assert_eq!(verdict.verdict, "warn");
    assert!(
        verdict.findings.iter().any(|f| f.code.as_str() == "ATS-V-AP-043"),
        "expected ATS-V-AP-043, got {:?}",
        verdict.findings
    );
}

#[tokio::test]
async fn checkpoints_snapshot_list_and_restore_files_atomically() {
    let dir = tempfile::tempdir().expect("tempdir");
    std::fs::write(dir.path().join("alpha.vr"), "fn a() -> Int { 1 }\n").unwrap();
    let studio = test_studio(dir.path());

    // Create checkpoint of existing `alpha.vr` AND non-existent `beta.vr`.
    let cp = studio
        .call(
            "checkpoint.create",
            json!({"label": "Before refactor", "paths": ["alpha.vr", "beta.vr"]}),
        )
        .await
        .expect("create checkpoint");
    let cp_id = cp["id"].as_str().expect("checkpoint id").to_owned();
    assert_eq!(cp["file_count"], 2);

    // Mutate workspace: modify alpha.vr and create beta.vr.
    std::fs::write(dir.path().join("alpha.vr"), "fn a() -> Int { 999 }\n").unwrap();
    std::fs::write(dir.path().join("beta.vr"), "fn b() {}\n").unwrap();

    // Verify list includes checkpoint.
    let list = studio
        .call("checkpoint.list", json!({}))
        .await
        .expect("list checkpoints");
    assert_eq!(list.as_array().unwrap().len(), 1);
    assert_eq!(list[0]["id"], cp_id);

    // Restore checkpoint -> alpha.vr reverts to 1, beta.vr is removed!
    studio
        .call("checkpoint.restore", json!({"id": cp_id}))
        .await
        .expect("restore checkpoint");
    assert_eq!(
        std::fs::read_to_string(dir.path().join("alpha.vr")).unwrap(),
        "fn a() -> Int { 1 }\n"
    );
    assert!(!dir.path().join("beta.vr").exists());

    // Verify `proposal.verify` RPC endpoint works cleanly through Studio::call.
    let verified = studio
        .call(
            "proposal.verify",
            json!({
                "path": "alpha.vr",
                "source": "fn a() -> Int ensures true { 1 }\n"
            }),
        )
        .await
        .expect("proposal.verify");
    assert_eq!(verified["verdict"], "block");
}
