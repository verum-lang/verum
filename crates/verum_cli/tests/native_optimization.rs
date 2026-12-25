//! A rejected pass pipeline must not publish an artifact with weaker settings.
use std::{fs, process::Command};

#[test]
fn bad_pipeline_is_a_build_error_and_a_corrected_build_succeeds() {
    let project = tempfile::tempdir().unwrap();
    let input = project.path().join("pass_probe.vr");
    let assembly = input.with_extension("s");
    fs::write(&input, "fn main() {}\n").unwrap();
    let build = |passes: &str| {
        let output = Command::new(env!("CARGO_BIN_EXE_verum"))
            .current_dir(project.path())
            .args(["build", "--emit-asm"])
            .arg(&input)
            .env("NO_COLOR", "1")
            .env("VERUM_PASSES_OVERRIDE", passes)
            .output()
            .unwrap();
        let message = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stderr),
            String::from_utf8_lossy(&output.stdout)
        );
        (output.status, message)
    };
    for (pipeline, diagnostic) in [
        (" ", "VERUM_PASSES_OVERRIDE"),
        ("globaldce,verum-missing-pass", "LLVM optimization failed"),
    ] {
        let (status, message) = build(pipeline);
        assert!(status.code().is_some() && !status.success(), "{message}");
        assert!(message.contains(diagnostic), "{message}");
        if !pipeline.trim().is_empty() {
            assert!(message.contains(pipeline), "{message}");
            assert!(message.contains("unknown"), "{message}");
        }
        assert!(!assembly.exists(), "{message}");
    }
    let (status, message) = build("globaldce,default<O2>");
    assert!(status.success(), "{message}");
    assert!(assembly.metadata().unwrap().len() > 0);
}
