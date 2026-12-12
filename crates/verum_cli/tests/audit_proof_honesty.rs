//! End-to-end CLI integration tests for `verum audit --proof-honesty` and
//! `verum audit --framework-soundness` (ARH-007 & HOLON Rule 0).

use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use tempfile::TempDir;

fn create_project(name: &str, files: &[(&str, &str)]) -> (TempDir, PathBuf) {
    let temp = TempDir::new().expect("create tempdir");
    let dir = temp.path().join(name);
    fs::create_dir_all(&dir).expect("create project dir");
    let manifest = format!(
        "[cog]\nname = \"{name}\"\nversion = \"0.1.0\"\n\n[language]\nprofile = \"application\"\n\n[dependencies]\n"
    );
    fs::write(dir.join("Verum.toml"), manifest).expect("write Verum.toml");
    for (rel, body) in files {
        let path = dir.join(rel);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("create parent dirs");
        }
        fs::write(&path, body).expect("write source file");
    }
    (temp, dir)
}

fn run_verum(args: &[&str], cwd: &PathBuf) -> Output {
    Command::new(env!("CARGO_BIN_EXE_verum"))
        .args(args)
        .current_dir(cwd)
        .output()
        .expect("spawn verum CLI")
}

#[test]
fn proof_honesty_cli_classifies_admitted_vacuous_and_multi_step_theorems() {
    let body = r#"
public theorem fake_admit(x: Int)
    ensures x + 1 > x
    proof {
        admit;
        admit;
    }

public theorem vac_true(x: Int)
    ensures true
    proof by trivial;

public theorem vac_echo(x: Int)
    requires x > 0
    ensures x > 0
    proof by assumption;

public theorem genuine_multi(x: Int)
    requires x > 0
    ensures x + 1 > 1
    proof {
        intro;
        omega;
    }
"#;
    let (_temp, dir) = create_project("ph_cli", &[("src/main.vr", body)]);
    let out = run_verum(&["audit", "--proof-honesty", "--format", "json"], &dir);
    assert!(
        out.status.success(),
        "valid project should exit 0; stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let payload: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("valid JSON output");
    assert_eq!(payload["scanned_files"], 1);
    assert_eq!(payload["parsed_files"], 1);
    assert_eq!(payload["parse_errors"], 0);
    assert_eq!(payload["totals"]["theorem_admitted"], 1);
    assert_eq!(payload["totals"]["theorem_vacuous"], 2);
    assert_eq!(payload["totals"]["theorem_multi_step"], 1);
}

#[test]
fn proof_honesty_and_framework_soundness_fail_nonzero_on_parse_error_holon_rule_0() {
    let broken = "public theorem broken( {{{ invalid syntax ???";
    let (_temp, dir) = create_project("ph_broken", &[("src/broken.vr", broken)]);

    let ph = run_verum(&["audit", "--proof-honesty", "--format", "json"], &dir);
    assert!(
        !ph.status.success(),
        "HOLON Rule 0: proof-honesty MUST fail non-zero on parse error"
    );
    let ph_json: serde_json::Value =
        serde_json::from_slice(&ph.stdout).expect("valid JSON output");
    assert_eq!(ph_json["scanned_files"], 1);
    assert_eq!(ph_json["parsed_files"], 0);
    assert_eq!(ph_json["parse_errors"], 1);

    let fs_out = run_verum(&["audit", "--framework-soundness", "--format", "json"], &dir);
    assert!(
        !fs_out.status.success(),
        "HOLON Rule 0: framework-soundness MUST fail non-zero on parse error"
    );
    let fs_json: serde_json::Value =
        serde_json::from_slice(&fs_out.stdout).expect("valid JSON output");
    assert_eq!(fs_json["scanned_files"], 1);
    assert_eq!(fs_json["parsed_files"], 0);
    assert_eq!(fs_json["parse_errors"], 1);
}

#[test]
fn framework_soundness_cli_flags_tautological_echo_axioms() {
    let body = r#"
public axiom good_ax(x: Int)
    requires x > 0
    ensures x >= 1;

public axiom echo_ax(x: Int)
    requires x > 0
    ensures x > 0;
"#;
    let (_temp, dir) = create_project("fs_echo", &[("src/axioms.vr", body)]);
    let out = run_verum(&["audit", "--framework-soundness", "--format", "json"], &dir);
    assert!(
        out.status.success(),
        "valid project should exit 0; stderr:\n{}",
        String::from_utf8_lossy(&out.stderr),
    );
    let payload: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("valid JSON output");
    assert_eq!(payload["scanned_files"], 1);
    assert_eq!(payload["parsed_files"], 1);
    assert_eq!(payload["parse_errors"], 0);
    assert_eq!(payload["totals"]["sound"], 1);
    assert_eq!(payload["totals"]["tautological_echo"], 1);
}

#[test]
fn proof_honesty_distinguishes_named_applications_from_parameters_and_nested_terms() {
    // Replace the proof head alone or shadow its binding. The proposition,
    // condition and the number of tactics do not identify an axiom.
    let source = r#"
axiom trusted(x: Int) ensures x + 1 > x;
theorem helper(x: Int) ensures x + 1 > x proof by omega;
theorem direct(x: Int) ensures x + 1 > x proof { apply trusted(x); }
theorem indirect(x: Int) ensures x + 1 > x proof { apply helper(x); }
theorem unbound(x: Int) ensures x + 1 > x proof { apply unavailable(x); }
theorem shadow(x: Int, trusted: fn(Int) -> Bool)
    requires x > 0 ensures x + 1 > x proof = trusted(x);
theorem bare(x: Int, premise: Bool) ensures x + 1 > x proof = premise;
theorem composed(x: Int) ensures x + 1 > x proof = project(construct(x), x);
theorem observed(x: Int) ensures x + 1 > x proof by exact(read_label(x, compose(x, x)));
theorem lifted(x: Int) ensures x + 1 > x proof = |consume| consume(x);
theorem weakened(x: Int) ensures x + 1 > x proof { apply helper(x); admit; }
"#;
    let (_temp, dir) = create_project("ph_shape", &[("src/math/terms.vr", source)]);
    let out = run_verum(&["audit", "--proof-honesty", "--format", "json"], &dir);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let payload: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(payload["schema_version"], 3);
    assert_eq!(payload["evidence"], "syntax-only");
    assert_eq!(payload["kernel_replayed"], false);
    assert_eq!(payload["totals"]["theorem_axiom_only"], 1);
    let rows = payload["rows"].as_array().unwrap();
    let row = |name: &str| rows.iter().find(|r| r["name"] == name).unwrap();
    assert_eq!(row("trusted")["kind"], "axiom-placeholder");
    assert_eq!(row("helper")["kind"], "theorem-single-step");
    assert_eq!(row("direct")["kind"], "theorem-axiom-only");
    assert_eq!(row("direct")["head_origin"], "file-axiom");
    assert_eq!(row("direct")["head"], "trusted");
    assert_eq!(row("indirect")["head_origin"], "file-theorem");
    assert_eq!(row("unbound")["head_origin"], "unresolved");
    for name in ["indirect", "unbound", "shadow"] {
        assert_eq!(row(name)["kind"], "theorem-single-application", "{name}");
        assert_eq!(row(name)["review_required"], true);
    }
    assert_eq!(row("shadow")["parameter_count"], 2);
    assert_eq!(row("shadow")["requires_count"], 1);
    assert_eq!(row("shadow")["head_origin"], "theorem-parameter");
    assert_eq!(row("bare")["head_origin"], "theorem-parameter");
    assert_eq!(row("weakened")["kind"], "theorem-admitted");
    for name in ["observed", "lifted", "composed"] {
        assert_eq!(row(name)["kind"], "theorem-multi-step", "{name}");
        assert_eq!(row(name)["proof_body_steps"], 2, "{name}");
    }
}

#[test]
fn proof_inventory_preserves_rejected_declarations_and_fails_closed() {
    let source = r#"
@arch_module(
    strict: true,
    lifecycle: Lifecycle.Definition,
    cve_closure_C: test.guards.guarded,
    cve_closure_V_strategy: VerifyStrategy.certified,
    cve_closure_E: test.guards.guarded
)
@no_implicit_prelude
module test.guards;
fn guarded(x: Int) -> Int requires x > 0 ensures result > x { x + 1 }
public axiom boundary(x: Int) ensures x + 1 > x;
"#;
    let (_temp, dir) = create_project(
        "ph_guarded",
        &[
            ("src/guards.vr", source),
            ("src/broken.vr", "theorem broken( {{{ invalid syntax ???"),
        ],
    );
    let out = run_verum(&["audit", "--proof-honesty", "--format", "json"], &dir);
    assert!(!out.status.success());
    let payload: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(payload["scanned_files"], 2);
    assert_eq!(payload["parsed_files"], 1);
    assert_eq!(payload["parse_errors"], 1);
    assert_eq!(payload["parse_error_details"][0]["file"], "src/broken.vr");
    assert_eq!(payload["rejected_files"], 1);
    assert_eq!(payload["totals"]["axiom_placeholder"], 1);
    assert_eq!(payload["rows"][0]["name"], "boundary");
    assert!(
        payload["source_error_details"]
            .as_array()
            .unwrap()
            .iter()
            .any(|e| e["file"] == "src/guards.vr"
                && e["line"].is_number()
                && e["error"]
                    .as_str()
                    .unwrap_or_default()
                    .contains("ATS-V-AP-044"))
    );
    fs::remove_file(dir.join("src/broken.vr")).unwrap();
    let out = run_verum(&["audit", "--proof-honesty", "--format", "json"], &dir);
    assert!(
        !out.status.success(),
        "post-parse rejection alone must block the audit"
    );
    let payload: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(payload["parse_errors"], 0);
    assert_eq!(payload["rejected_files"], 1);
}
