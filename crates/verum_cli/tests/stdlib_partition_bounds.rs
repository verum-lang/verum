//! Exercise the actual integer claims without importing tensor implementations.
//! A refusal to translate a term or a timeout must not count as a counterexample.
use std::{fs, process::Command};
use verum_common::Text;

fn verify(source: &str, success: bool) -> Text {
    let root = tempfile::tempdir().unwrap();
    fs::write(root.path().join("bounds.vr"), source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_verum"))
        .current_dir(root.path())
        .args(["verify", "bounds.vr", "--color", "never"])
        .output()
        .unwrap();
    let report = Text::from_utf8(output.stdout).unwrap();
    assert_eq!(
        output.status.success(),
        success,
        "{report}\n{}",
        Text::from_utf8_lossy(&output.stderr)
    );
    report
}

#[test]
fn actual_bounds_check_and_each_mutation_has_a_counterexample() {
    let advanced = include_str!("../../../core/math/advanced.vr");
    let distributed = include_str!("../../../core/math/distributed.vr");
    let cases = [
        (
            advanced,
            "workspace_window_fits",
            "length <= count - first",
            "length <= count",
        ),
        (advanced, "matrix_size_non_neg", "3037000499", "3037000500"),
        (
            advanced,
            "checkpoint_replay_index",
            "layer - start < stop - start",
            "layer - start + 1 < stop - start",
        ),
        (
            distributed,
            "active_replica_bounds",
            "devices < rows",
            "devices > rows",
        ),
        (
            distributed,
            "shard_prefix_step",
            "width + if worker < extra",
            "width + if worker <= extra",
        ),
    ];
    // These integer laws use only built-in types. Exercise the same CLI
    // proof path in a source-only checkout without resolving a prelude.
    let mut original = Text::from("@no_implicit_prelude\nmodule bounds;\n");
    let mut mutated = original.clone();
    for (source, name, from, to) in cases {
        let start = source.find(&format!("theorem {name}(")).unwrap();
        let marker = "proof by auto;";
        let tail = &source[start..];
        let law = &tail[..tail.find(marker).unwrap() + marker.len()];
        assert!(law.contains(from), "{name}");
        original.push_str(law);
        original.push_str("\n\n");
        mutated.push_str(&law.replace(from, to));
        mutated.push_str("\n\n");
    }
    let checked = verify(&original, true);
    let refused = verify(&mutated, false);
    for (_, name, _, _) in cases {
        assert!(
            checked.contains(&format!("theorem {name}: tactic_checked")),
            "{checked}"
        );
        let failed = format!("theorem {name}: Failed");
        let mut lines = refused.as_str().lines();
        assert!(
            lines.any(|line| line.contains(failed.as_str())),
            "{refused}"
        );
        assert!(
            lines.next().is_some_and(
                |line| line.contains("counterexample in signed 64-bit source arithmetic")
            ),
            "{refused}"
        );
    }
}
