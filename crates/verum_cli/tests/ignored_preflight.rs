//! The intentionally ill-typed sibling is a negative control, even when
//! the ordinary conformance run only exercises the healthy declaration.
use serde_json::Value;
use std::process::Command;
use verum_common::List;

#[test]
fn explicitly_selected_bad_body_is_checked_and_never_contaminates_its_sibling() {
    let app = tempfile::tempdir().unwrap();
    let path = app.path().join("tests");
    std::fs::create_dir(&path).unwrap();
    std::fs::write(
        app.path().join("verum.toml"),
        "[cog]\nname=\"probe\"\nversion=\"0.1.0\"\nedition=\"2026\"\n",
    )
    .unwrap();
    std::fs::write(
        path.join("preflight.vr"),
        include_str!("fixtures/ignored_preflight.vr"),
    )
    .unwrap();
    for tier in ["--interp", "--aot"] {
        for selected in [false, true] {
            let mut command = Command::new(env!("CARGO_BIN_EXE_verum"));
            command
                .current_dir(app.path())
                .args(["test", tier, "--test-threads", "1", "--format", "json"])
                .env_remove("VERUM_TEST_INTERP_CHILD")
                .env_remove("VERUM_TEST_NO_ISOLATE");
            if selected {
                command.arg("--ignored");
            }
            let output = command.output().unwrap();
            let text = std::str::from_utf8(&output.stdout).unwrap();
            let rows: List<Value> = text
                .lines()
                .map(|line| serde_json::from_str(line).unwrap())
                .collect();
            assert_eq!(output.status.success(), !selected, "{tier}: {text}");
            assert_eq!(rows[0]["selected"], 1, "{text}");
            let last = rows.last().unwrap();
            assert_eq!(last["event"], "summary");
            if selected {
                assert_eq!(rows.len(), 3);
                assert_eq!(rows[1]["name"], "preflight::deliberately_broken_pinned");
                assert_eq!(rows[1]["outcome"], "compile-error");
                let report = if tier == "--aot" { "stderr" } else { "error" };
                let error = rows[1][report].as_str().unwrap();
                assert!(
                    error.contains("error<E400>") && error.contains("expected 'Int', found 'Text'"),
                    "{text}"
                );
                assert!(error.contains("preflight.vr:18:"), "{text}");
                assert_eq!(last["failed"], 1);
                assert_eq!(last["ignored"], 0);
            } else {
                assert_eq!(rows.len(), 4);
                assert!(
                    rows.iter()
                        .any(|r| r["name"] == "preflight::healthy_sibling_passes"
                            && r["outcome"] == "ok")
                );
                assert!(
                    rows.iter()
                        .any(|r| r["name"] == "preflight::deliberately_broken_pinned"
                            && r["outcome"] == "ignored")
                );
                assert_eq!(last["passed"], 1);
                assert_eq!(last["ignored"], 1);
                assert_eq!(last["failed"], 0);
            }
        }
    }
}
