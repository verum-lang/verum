//! T6299. Ontology attribution is independent of foreign proof admission.

use serde_json::{Value, json};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use tempfile::TempDir;
use verum_common::{List, Text};

fn create_project(name: &str, main_vr: &str) -> (TempDir, PathBuf) {
    let temp = TempDir::new().expect("tempdir");
    let dir = temp.path().join(name);
    fs::create_dir_all(&dir).expect("project dir");
    let manifest = format!(
        r#"[cog]
name = "{name}"
version = "0.1.0"

[language]
profile = "application"

[dependencies]
"#
    );
    fs::write(dir.join("Verum.toml"), manifest).expect("Verum.toml");
    let src = dir.join("src");
    fs::create_dir_all(&src).expect("src/");
    fs::write(src.join("main.vr"), main_vr).expect("main.vr");
    (temp, dir)
}

fn run_verum(args: &[&str], cwd: &Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_verum"))
        .args(args)
        .current_dir(cwd)
        .output()
        .expect("verum CLI")
}

fn export(dir: &Path, command: &str) -> Output {
    run_verum(
        &[
            command,
            "--to",
            "owl2-fs",
            "--output",
            "out.ofn",
            "--with-provenance",
        ],
        dir,
    )
}

fn successful(output: Output) -> Output {
    assert!(
        output.status.success(),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    output
}

fn sidecar(dir: &Path) -> Value {
    let bytes = fs::read(dir.join("out.ofn.provenance.json")).expect("sidecar");
    serde_json::from_slice(&bytes).expect("valid JSON")
}

fn diagnostics(output: &Output) -> Text {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
    .into()
}

#[test]
fn export_without_flag_does_not_emit_sidecar_or_require_attribution() {
    let (_t, dir) = create_project(
        "without",
        "@framework(bad)\npublic axiom tagged() -> Bool;\n",
    );
    successful(run_verum(
        &["export", "--to", "owl2-fs", "--output", "out.ofn"],
        &dir,
    ));
    assert!(dir.join("out.ofn").is_file());
    assert!(!dir.join("out.ofn.provenance.json").exists());
}

#[test]
fn single_and_absent_citations_keep_the_v1_shape_in_both_commands() {
    let (_t, dir) = create_project(
        "basic",
        r#"@framework(lurie_htt, "HTT 6.2.2.7")
public theorem yoneda() -> Bool;
public axiom ax_a() -> Bool;
public fn main() -> Int { 0 }
"#,
    );
    for command in ["export", "export-proofs"] {
        successful(export(&dir, command));
        assert_eq!(
            sidecar(&dir),
            json!({
                "schema_version": 1, "target_format": "owl2-fs", "declaration_count": 2,
                "declarations": [
                    {
                        "name": "yoneda", "kind": "theorem", "source_file": Path::new("src").join("main.vr"),
                        "framework_name": "lurie_htt", "framework_citation": "HTT 6.2.2.7",
                        "discharge_strategy": "statement_only", "obligation_hash": null, "proof_term": null
                    },
                    {
                        "name": "ax_a", "kind": "axiom", "source_file": Path::new("src").join("main.vr"),
                        "framework_name": null, "framework_citation": null,
                        "discharge_strategy": "statement_only", "obligation_hash": null, "proof_term": null
                    }
                ]
            })
        );
        fs::remove_file(dir.join("out.ofn.provenance.json")).unwrap();
        fs::remove_file(dir.join("out.ofn")).unwrap();
    }
}

#[test]
fn full_document_upgrades_when_any_declaration_has_multiple_citations() {
    let (_t, dir) = create_project(
        "multiple",
        r#"public axiom unattested() -> Bool;
@framework(unlisted_xyz, "custom")
public lemma unlisted() -> Bool;

@framework(petz_classification, "Petz 1986")
@framework(lurie_htt, "HTT 6.2.2.7")
public theorem cross_corpus() -> Bool;

@framework(lurie_htt, "HTT 6.2.2.7")
@framework(petz_classification, "Petz 1986")
public axiom reversed() -> Bool;

@framework(lurie_htt, "HTT")
@framework(unlisted_xyz, "§9, α")
@framework(lurie_htt, "HTT")
public theorem repeated() -> Bool
    @framework(diakrisis, "meta")
    ensures true;
"#,
    );
    successful(export(&dir, "export"));
    let doc = sidecar(&dir);
    assert_eq!(doc["schema_version"], 2);
    assert_eq!(doc["target_format"], "owl2-fs");
    assert_eq!(doc["declaration_count"], 5);
    let rows = doc["declarations"].as_array().unwrap();
    assert_eq!(rows.len(), 5);
    let petz = json!({"name":"petz_classification", "citation":"Petz 1986"});
    let lurie = json!({"name":"lurie_htt", "citation":"HTT 6.2.2.7"});
    assert_eq!(rows[0]["frameworks"], json!([]));
    assert_eq!(
        rows[1]["frameworks"],
        json!([{"name":"unlisted_xyz", "citation":"custom"}])
    );
    assert_eq!(rows[1]["framework_name"], "unlisted_xyz");
    assert_eq!(rows[1]["framework_citation"], "custom");
    assert_eq!(rows[2]["name"], "cross_corpus");
    assert_eq!(rows[2]["frameworks"], json!([petz, lurie]));
    assert_eq!(rows[3]["name"], "reversed");
    assert_eq!(rows[3]["frameworks"], json!([lurie, petz]));
    assert_eq!(
        rows[4]["frameworks"],
        json!([
            {"name":"lurie_htt","citation":"HTT"},
            {"name":"unlisted_xyz","citation":"§9, α"},
            {"name":"lurie_htt","citation":"HTT"},
            {"name":"diakrisis","citation":"meta"}
        ])
    );
    for row in rows {
        assert_eq!(row["discharge_strategy"], "statement_only");
        assert_eq!(row.get("proof_term"), Some(&Value::Null));
        assert_eq!(row.get("obligation_hash"), Some(&Value::Null));
        if row["frameworks"].as_array().unwrap().len() != 1 {
            assert_eq!(row.get("framework_name"), Some(&Value::Null));
            assert_eq!(row.get("framework_citation"), Some(&Value::Null));
        }
    }
    // The audit sorts its projection for label calculation. Both surfaces
    // must account for the same multiset, including unregistered references.
    let audit = successful(run_verum(&["audit", "--coord", "--format", "json"], &dir));
    let report: Value = serde_json::from_slice(&audit.stdout).unwrap();
    assert_eq!(report["skipped_files"], 0);
    let audited = report["per_theorem"].as_array().unwrap();
    assert_eq!(audited.len(), rows.len() - 1);
    for row in &rows[1..] {
        let found = audited
            .iter()
            .find(|a| a["item_name"] == row["name"])
            .unwrap();
        let mut names: List<_> = row["frameworks"]
            .as_array()
            .unwrap()
            .iter()
            .map(|fw| fw["name"].as_str().unwrap())
            .collect();
        names.sort();
        assert_eq!(found["frameworks_cited"], json!(names.as_slice()));
        assert_eq!(found["minimum_depth"], Value::Null);
        assert_eq!(found["minimum_status"], "unproven");
    }
}

#[test]
fn hidden_project_root_keeps_descendant_filters_and_matches_the_audit() {
    let (temp, original) = create_project(
        "hidden_root",
        "@framework(mltt, \"base\")\npublic axiom root_item() -> Bool;\n",
    );
    let dir = temp.path().join(".hidden");
    fs::rename(&original, &dir).unwrap();
    fs::create_dir_all(dir.join("examples")).unwrap();
    fs::write(
        dir.join("examples/extra.vr"),
        "@framework(unlisted_xyz, \"extra\")\npublic axiom extra_item() -> Bool;\n",
    )
    .unwrap();
    for ignored in [
        "src/.hidden.vr",
        ".private/hidden.vr",
        "src/target/ignored.vr",
        "examples/node_modules/ignored.vr",
    ] {
        let path = dir.join(ignored);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, "@framework(bad)\npublic axiom ignored() -> Bool;\n").unwrap();
    }
    successful(export(&dir, "export"));
    let doc = sidecar(&dir);
    assert_eq!(doc["schema_version"], 1);
    let rows = doc["declarations"].as_array().unwrap();
    assert_eq!(rows.len(), 2);
    assert!(rows.iter().any(|row| row["name"] == "root_item"));
    assert!(rows.iter().any(|row| row["name"] == "extra_item"));
    let out = successful(run_verum(&["audit", "--coord", "--format", "json"], &dir));
    let audit: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(audit["parsed_files"], 2);
    assert_eq!(audit["malformed"], json!([]));
    let classified = audit["per_theorem"].as_array().unwrap();
    assert_eq!(classified.len(), rows.len());
    for row in classified {
        assert!(rows.iter().any(|exported| {
            exported["name"] == row["item_name"] && exported["source_file"] == row["file"]
        }));
    }
}

#[test]
fn malformed_marker_anywhere_rejects_before_creating_or_replacing_outputs() {
    for bad in [
        "@framework(bad)",
        "@framework(local.lurie_htt, \"shadow\")",
        "@framework(tag, 1)",
    ] {
        let src = format!(
            "@framework(lurie_htt, \"ok\")\n{bad}\n@framework(mltt, \"also ok\")\npublic axiom mixed() -> Bool;\n"
        );
        let (_t, dir) = create_project("bad_marker", &src);
        let out = dir.join("out.ofn");
        let meta = dir.join("out.ofn.provenance.json");
        let result = export(&dir, "export");
        let msg = diagnostics(&result);
        assert!(!result.status.success(), "{msg}");
        assert!(
            msg.contains("main.vr") && msg.contains("mixed") && msg.contains("invalid @framework"),
            "{msg}"
        );
        let start = src.find(bad).unwrap();
        assert!(
            msg.contains(&format!("bytes {start}..{}", start + bad.len())),
            "{msg}"
        );
        assert!(!out.exists() && !meta.exists());
        fs::write(&out, "prior ontology").unwrap();
        fs::write(&meta, "prior provenance").unwrap();
        assert!(!export(&dir, "export-proofs").status.success());
        assert_eq!(fs::read_to_string(&out).unwrap(), "prior ontology");
        assert_eq!(fs::read_to_string(&meta).unwrap(), "prior provenance");
    }
}

#[test]
fn malformed_file_cannot_be_omitted_from_a_successful_sidecar() {
    let (_t, dir) = create_project("bad_source", "public axiom valid() -> Bool;\n");
    fs::write(
        dir.join("src/broken.vr"),
        "@framework(,)\npublic axiom damaged() -> Bool;\n",
    )
    .unwrap();
    let result = export(&dir, "export");
    let msg = diagnostics(&result);
    assert!(!result.status.success(), "{msg}");
    assert!(
        msg.contains("broken.vr") && msg.contains("provenance"),
        "{msg}"
    );
    assert!(!dir.join("out.ofn").exists());
    assert!(!dir.join("out.ofn.provenance.json").exists());
}

#[test]
fn alias_and_flag_do_not_authorize_foreign_proof_export() {
    let (_t, dir) = create_project(
        "foreign",
        "@framework(lurie_htt, \"HTT\")\n@framework(mltt, \"base\")\npublic axiom mixed() -> Bool;\n",
    );
    let result = run_verum(
        &[
            "export-proofs",
            "--to",
            "lean",
            "--output",
            "out.lean",
            "--with-provenance",
        ],
        &dir,
    );
    let msg = diagnostics(&result);
    assert!(
        !result.status.success() && msg.contains("exact source statement"),
        "{msg}"
    );
    assert!(!dir.join("out.lean").exists());
    assert!(!dir.join("out.lean.provenance.json").exists());
}
