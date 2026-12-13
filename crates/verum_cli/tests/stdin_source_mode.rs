//! Entry mode remains explicit even when the same source has cached script VBC.
use std::{io::Write, process::{Command, Stdio}};

#[test]
fn named_stdin_preserves_declared_mode_across_cached_runs() {
    let root = tempfile::tempdir().unwrap();
    let path = root.path().join("entry.vr");
    let source = format!("print(42); // {}\n", uuid::Uuid::new_v4());
    for (mode, accepted) in [("source", false), ("script", true), ("source", false)] {
        let mut child = Command::new(env!("CARGO_BIN_EXE_verum"))
            .args(["run", "--interp", "--stdin-filepath"])
            .arg(&path).args(["--stdin-mode", mode, "-"])
            .stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped())
            .spawn().unwrap();
        child.stdin.take().unwrap().write_all(source.as_bytes()).unwrap();
        let result = child.wait_with_output().unwrap();
        let diagnostic = String::from_utf8_lossy(&result.stderr);
        assert_eq!(result.status.success(), accepted, "{mode}: {diagnostic}");
        if accepted {
            assert_eq!(String::from_utf8_lossy(&result.stdout).trim(), "42");
        } else {
            assert!(diagnostic.contains("expected item"), "must be a real syntax refusal: {diagnostic}");
        }
        assert!(!path.exists(), "stdin overlay must not write the project source");
    }
}

#[test]
fn run_reports_the_stdin_expression_instead_of_the_saved_file() {
    let root = tempfile::tempdir().unwrap();
    let path = root.path().join("entry.vr");
    let saved = "fn main() {\n    print(123456);\n}\n";
    std::fs::write(&path, saved).unwrap();
    let mut child = Command::new(env!("CARGO_BIN_EXE_verum"))
        .current_dir(root.path())
        .env("NO_COLOR", "1")
        .args(["run", "--interp", "--stdin-filepath"])
        .arg(&path).args(["--stdin-mode", "source", "-"])
        .stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped())
        .spawn().unwrap();
    child.stdin.take().unwrap().write_all(
        b"fn main() {\n    let x: Bool = 42; print(x);\n}\n"
    ).unwrap();
    let result = child.wait_with_output().unwrap();
    let text = verum_common::Text::from_utf8_lossy(&result.stderr);
    assert!(!result.status.success(), "{text}");
    for expected in ["error<E400>", "entry.vr:2:19", "let x: Bool = 42;", "^^"] {
        assert!(text.contains(expected), "{text}");
    }
    assert!(!text.contains("123456"), "{text}");
    assert_eq!(std::fs::read_to_string(path).unwrap(), saved);
}
