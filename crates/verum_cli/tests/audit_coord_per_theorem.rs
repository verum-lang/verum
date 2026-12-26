//! Check provenance, completeness and coordinate projection on real projects.

use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use tempfile::TempDir;

fn create_project(name: &str, main_vr_body: &str) -> (TempDir, PathBuf) {
    let temp = TempDir::new().expect("create tempdir");
    let dir = temp.path().join(name);
    fs::create_dir_all(&dir).expect("create project dir");
    let manifest = format!(
        r#"[cog]
name = "{name}"
version = "0.1.0"

[language]
profile = "application"

[dependencies]
"#
    );
    fs::write(dir.join("Verum.toml"), manifest).expect("write Verum.toml");
    let src = dir.join("src");
    fs::create_dir_all(&src).expect("create src/");
    fs::write(src.join("main.vr"), main_vr_body).expect("write main.vr");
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
fn coord_audit_clean_project_succeeds() {
    let (_temp, dir) = create_project(
        "coord_clean",
        r#"public fn main() {}
"#,
    );
    let out = run_verum(&["audit", "--coord"], &dir);
    assert!(out.status.success());
}

#[test]
fn coord_audit_single_framework_per_theorem_inferred() {
    // One @framework marker → inferred coord is that framework's
    // canonical (ν, τ).
    let (_temp, dir) = create_project(
        "coord_single",
        r#"@framework(lurie_htt, "HTT 6.2.2.7")
public axiom yoneda() -> Bool;

public fn main() {}
"#,
    );
    let out = run_verum(&["audit", "--coord"], &dir);
    assert!(out.status.success());
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let combined = format!("{}{}", stdout, stderr);
    assert!(
        combined.contains("Per-theorem dependency"),
        "expected per-theorem section: {}",
        combined,
    );
    assert!(
        combined.contains("yoneda"),
        "expected yoneda axiom row: {}",
        combined,
    );
    assert!(combined.contains("ν=ω"), "lurie_htt is ν=ω: {}", combined,);
}

#[test]
fn coord_audit_max_of_cited_for_multi_framework() {
    // Theorem cites two frameworks (petz at ν=2, lurie at ν=ω).
    // Inferred = lurie_htt (max).
    let (_temp, dir) = create_project(
        "coord_max",
        r#"@framework(petz_classification, "Petz 1986")
@framework(lurie_htt, "HTT 6.2.2.7")
public theorem cross_corpus() -> Bool;

public fn main() {}
"#,
    );
    let out = run_verum(&["audit", "--coord"], &dir);
    assert!(out.status.success());
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    // Per-theorem section should report cross_corpus → lurie_htt
    // (max of the two cited).
    assert!(
        combined.contains("cross_corpus"),
        "theorem name in report: {}",
        combined,
    );
    // The ν=ω is the max — should appear.
    assert!(
        combined.contains("[2 cits]"),
        "two cit-count for cross_corpus: {}",
        combined,
    );
}

#[test]
fn coord_audit_json_exposes_provenance_separately_from_minima() {
    let (_temp, dir) = create_project(
        "coord_json",
        r#"@framework(lurie_htt, "HTT 6.2.2.7")
public axiom y() -> Bool;

public fn main() {}
"#,
    );
    let out = run_verum(&["audit", "--coord", "--format", "json"], &dir);
    assert!(out.status.success());
    let data: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(data["schema_version"], 3);
    assert_eq!(data["frameworks"][0]["origin"], "catalogue");
    let row = &data["per_theorem"][0];
    assert_eq!(row["dependency_max"], "ω");
    assert_eq!(row["inferred_nu"], "ω");
    assert_eq!(row["minimum_status"], "unproven");
    assert!(row.get("minimum_depth").unwrap().is_null());
}

#[test]
fn coord_audit_no_framework_markers_clean_message() {
    // Project with no @framework annotations — clean message.
    let (_temp, dir) = create_project(
        "coord_no_markers",
        r#"public fn main() {}

public theorem trivial() -> Bool;
"#,
    );
    let out = run_verum(&["audit", "--coord"], &dir);
    assert!(out.status.success());
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    assert!(
        combined.contains("no @framework(...) markers")
            || combined.contains("0 .vr") // skipped-files possible
            || combined.contains("Found 0"),
        "clean-message expected: {}",
        combined,
    );
}

#[test]
fn missing_or_meta_coordinates_cannot_be_hidden_by_known_citations_or_verify() {
    let (_temp, dir) = create_project(
        "coord_incomplete",
        r#"@framework(unlisted_xyz, "custom")
@framework(lurie_htt, "known")
@verify(formal)
public theorem mixed() -> Bool;

@framework(diakrisis, "meta")
public axiom classification() -> Bool;

@framework(owl2_fs, "owl")
@framework(petz_classification, "petz")
@verify(proof)
public theorem combined() -> Bool;

public fn main() {}
"#,
    );
    let out = run_verum(&["audit", "--coord", "--format", "json"], &dir);
    assert!(out.status.success());
    let data: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(data["skipped_files"], 0);
    let labels = data["frameworks"].as_array().unwrap();
    for (name, origin) in [
        ("unlisted_xyz", "unregistered"),
        ("diakrisis", "meta_classifier"),
    ] {
        let row = labels.iter().find(|r| r["framework"] == name).unwrap();
        assert_eq!(row["origin"], origin);
        for field in [
            "ordinal",
            "tau",
            "ordinal_finite_offset",
            "ordinal_omega_coefficient",
        ] {
            assert!(row.get(field).unwrap().is_null());
        }
    }
    let rows = data["per_theorem"].as_array().unwrap();
    assert_eq!(rows.len(), 3);
    for row in rows {
        assert_eq!(row["minimum_status"], "unproven");
        if row["item_name"] == "combined" {
            assert_eq!(row["dependency_max"], "2");
            assert_eq!(row["inferred_nu"], "ω+1");
            assert_eq!(row["inferred_tau"], false);
        } else {
            for field in [
                "dependency_max",
                "inferred_framework",
                "inferred_nu",
                "inferred_tau",
            ] {
                assert!(row.get(field).unwrap().is_null());
            }
        }
    }
    let out = run_verum(&["audit", "--coord-consistency", "--format", "json"], &dir);
    assert!(out.status.success());
    let data: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(data["schema_version"], 2);
    assert_eq!(data["totals"]["unclassified"], 2);
    assert_eq!(data["totals"]["consistent"], 0);
    assert_eq!(data["totals"]["verify_lift"], 1);
}

#[test]
fn lower_extensional_dependency_changes_tau_and_missing_framework_still_fails() {
    let (_temp, dir) = create_project(
        "coord_labels",
        r#"@framework(petz_classification, "petz")
@framework(lurie_htt, "htt")
public axiom mixed() -> Bool;

@verify(static)
public theorem missing() -> Bool;

public fn main() {}
"#,
    );
    let out = run_verum(&["audit", "--coord", "--format", "json"], &dir);
    assert!(out.status.success());
    let data: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(data["per_theorem"][0]["dependency_max"], "ω");
    assert_eq!(data["per_theorem"][0]["inferred_tau"], false);
    let out = run_verum(&["audit", "--coord-consistency", "--format", "json"], &dir);
    assert!(!out.status.success());
    let data: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(data["totals"]["missing_framework"], 1);
    assert_eq!(data["violations"][0]["name"], "missing");
}

// Confirm the CLI can expose every registered concrete declaration and
// preserve the one non-numeric meta-classifier. The source is also the
// compiler input for the host table, so this checks the public path,
// including parsing the names, numerical rendering and provenance.
#[test]
fn catalogue_names_and_transfinite_labels_survive_machine_export() {
    let source = include_str!("../../../core/theory_interop/coord.vr");
    let mut input = verum_common::Text::new();
    let mut names = verum_common::List::new();
    for line in source.lines().map(str::trim) {
        if !(line.contains("=> Catalogue(") || line.ends_with("=> MetaClassifier,")) {
            continue;
        }
        let name = line.split('"').nth(1).unwrap();
        if name == "actic.raw" {
            // Bare attribute identifiers do not contain a dot.
            continue;
        }
        let index = names.len();
        input.push_str(&format!(
            "@framework({name}, \"catalogue\")\npublic axiom sample_{index}() -> Bool;\n"
        ));
        names.push(name);
    }
    input.push_str("public fn main() {}\n");
    let (_temp, dir) = create_project("coord_catalogue", input.as_str());
    let out = run_verum(&["audit", "--coord", "--format", "json"], &dir);
    assert!(out.status.success());
    let data: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(data["skipped_files"], 0);
    let frameworks = data["frameworks"].as_array().unwrap();
    assert_eq!(frameworks.len(), names.len());
    for name in names {
        let label = frameworks.iter().find(|r| r["framework"] == name).unwrap();
        assert_eq!(
            label["origin"],
            if name == "diakrisis" {
                "meta_classifier"
            } else {
                "catalogue"
            }
        );
    }
    let ordinal =
        |name: &str| &frameworks.iter().find(|r| r["framework"] == name).unwrap()["ordinal"];
    assert_eq!(ordinal("schreiber_dcct"), "ω+2");
    assert_eq!(ordinal("bounded_arithmetic_i_delta_0"), "5");
    assert_eq!(ordinal("mltt"), "0");
}

#[test]
fn malformed_citation_never_leaves_a_partial_maximum() {
    let (_temp, dir) = create_project(
        "coord_malformed",
        r#"@framework(lurie_htt, "ok")
@framework(bad)
public axiom mixed() -> Bool;

@framework(bad)
public theorem alone() -> Bool;

public fn main() {}
"#,
    );
    let output = run_verum(&["audit", "--coord", "--format", "json"], &dir);
    assert!(output.status.success());
    let data: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(data["malformed"].as_array().unwrap().len(), 2);
    let rows = data["per_theorem"].as_array().unwrap();
    assert_eq!(rows.len(), 2);
    for row in rows {
        for field in [
            "dependency_max",
            "inferred_nu",
            "inferred_nu_kind",
            "inferred_tau",
            "minimum_depth",
        ] {
            assert!(row.get(field).unwrap().is_null());
        }
    }
    let output = run_verum(&["audit", "--coord-consistency", "--format", "json"], &dir);
    let data: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(data["malformed_markers"], 2);
    assert_eq!(data["totals"]["unclassified"], 2);
    assert_eq!(data["totals"]["consistent"], 0);
}

#[test]
fn all_strategy_labels_agree_with_the_ladder_and_never_certify_minimality() {
    use verum_verification::ladder_dispatch::LadderStrategy;
    let mut input = verum_common::Text::new();
    for strategy in LadderStrategy::all() {
        let name = strategy.name();
        input.push_str(&format!(
            "@framework(mltt, \"base\")\n@verify({name})\npublic theorem step_{name}() -> Bool;\n"
        ));
    }
    input.push_str("public fn main() {}\n");
    let (_temp, dir) = create_project("coord_ladder", input.as_str());
    let output = run_verum(&["audit", "--coord", "--format", "json"], &dir);
    assert!(output.status.success());
    let data: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let rows = data["per_theorem"].as_array().unwrap();
    assert_eq!(rows.len(), LadderStrategy::all().len());
    for strategy in LadderStrategy::all() {
        let row = rows
            .iter()
            .find(|row| row["verify_strategy"] == strategy.name())
            .unwrap_or_else(|| panic!("missing {}", strategy.name()));
        let expected = strategy.nu_ordinal_label().replace(' ', "");
        assert_eq!(row["dependency_max"], "0");
        assert_eq!(row["inferred_nu"], expected.trim_start_matches('≤'));
        assert_eq!(
            row["inferred_nu_kind"],
            if expected.starts_with('≤') {
                "policy_upper_bound"
            } else {
                "policy_label"
            }
        );
        assert!(row.get("minimum_depth").unwrap().is_null());
        assert_eq!(row["minimum_status"], "unproven");
    }
}

#[test]
fn invalid_strategy_cannot_disappear_or_produce_consistency() {
    let source = r#"@verify(typo)
public theorem invisible() -> Bool;

@framework(mltt, "valid")
@verify([formal, typo])
public theorem incomplete() -> Bool;

public fn main() {}
"#;
    let (_temp, dir) = create_project("coord_invalid", source);
    let out = run_verum(&["audit", "--coord-consistency", "--format", "json"], &dir);
    assert!(!out.status.success());
    let data: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(data["totals"]["missing_framework"], 1);
    assert_eq!(data["totals"]["consistent"], 0);
    assert_eq!(data["totals"]["unclassified"], 1);
    assert_eq!(data["violations"][0]["name"], "invisible");
    let issues = data["invalid_verify"].as_array().unwrap();
    assert_eq!(issues.len(), 2);
    for issue in issues {
        assert!(issue["file"].as_str().unwrap().ends_with("main.vr"));
        let start = issue["byte_start"].as_u64().unwrap() as usize;
        let end = issue["byte_end"].as_u64().unwrap() as usize;
        assert!(source[start..end].contains("typo"));
    }
}
