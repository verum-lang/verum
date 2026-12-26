//! Keep the graphical workspace and terminal REPL independently usable.

use std::io::Write;
use std::process::{Command, Stdio};

// Local command discovery needs only Cargo's CLI. The release gate supplies
// both Studio inputs and must prove they belong to that same build.
fn studio_cli() -> std::path::PathBuf {
    use std::io::Read;
    let cli = std::path::PathBuf::from(env!("CARGO_BIN_EXE_verum"));
    let formatter = std::env::var_os("VERUM_TEST_FORMATTER");
    let metadata = std::env::var_os("VERUM_TEST_LIBRARY_METADATA");
    if formatter.is_none() && metadata.is_none() {
        return cli;
    }
    let formatter = std::path::PathBuf::from(formatter.expect("release formatter path"));
    assert_eq!(
        formatter.canonicalize().unwrap(),
        cli.canonicalize().unwrap()
    );
    let mut file = std::fs::File::open(metadata.expect("release metadata path")).unwrap();
    let embedded = verum_compiler::embedded_stdlib_metadata::runtime_metadata_bytes();
    assert!(!embedded.is_empty(), "missing embedded release metadata");
    let size = file.metadata().unwrap().len();
    assert_eq!(size, embedded.len() as u64, "Studio sidecar size");
    let mut buffer = [0; 8192];
    for expected in embedded.chunks(buffer.len()) {
        let block = &mut buffer[..expected.len()];
        file.read_exact(block).unwrap();
        assert!(block == expected, "Studio sidecar contents");
    }
    println!("Verified Studio release inputs");
    formatter
}

#[test]
fn supported_interactive_commands_remain_discoverable() {
    let cli = studio_cli();
    for command in ["studio", "repl", "proof-repl"] {
        let output = Command::new(&cli)
            .args([command, "--help"])
            .output()
            .unwrap();
        assert!(output.status.success(), "{command}: {output:?}");
    }
    let output = Command::new(&cli).arg("--help").output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let help = String::from_utf8(output.stdout).unwrap();
    assert!(help.contains("verum studio ."), "{help}");
    assert!(!help.to_lowercase().contains("playbook"), "{help}");
}

#[test]
fn explicit_empty_studio_token_is_never_treated_as_omitted() {
    // A missing workspace prevents opening a listener even on regression.
    let root = tempfile::tempdir().unwrap();
    let fallback = "valid-environment-credential";
    for args in [&["--token", ""][..], &["--token="][..], &["--token", "  "][..], &[]] {
        let output = Command::new(env!("CARGO_BIN_EXE_verum"))
            .current_dir(root.path())
            .args(["studio", "missing-workspace"])
            .args(args)
            .env_remove("VERUM_STUDIO_HOST")
            .env_remove("VERUM_STUDIO_PUBLIC_ORIGIN")
            .env(
                "VERUM_STUDIO_TOKEN",
                if args.is_empty() { "" } else { fallback },
            )
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1), "{args:?}: {output:?}");
        assert!(output.stdout.is_empty(), "unexpected Studio banner");
        let error = std::str::from_utf8(&output.stderr).unwrap();
        assert!(
            error.contains("Studio session token must not be empty"),
            "{error}"
        );
        assert!(!error.contains(fallback));
    }
}

#[test]
fn removed_notebook_commands_are_rejected() {
    for command in ["playbook", "play", "playbook-convert"] {
        let output = Command::new(env!("CARGO_BIN_EXE_verum"))
            .args([command, "--help"])
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(2), "{command}: {output:?}");
        let error = String::from_utf8(output.stderr).unwrap();
        assert!(error.contains("unrecognized subcommand"), "{error}");
    }
}

#[test]
fn terminal_repl_retains_declarations_and_evaluates_them() {
    let workspace = tempfile::tempdir().unwrap();
    let mut child = Command::new(env!("CARGO_BIN_EXE_verum"))
        .arg("repl")
        .current_dir(workspace.path())
        .env_remove("VERUM_STDLIB_PATH")
        .env("NO_COLOR", "1")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(b"fn twice(x: Int) -> Int { x * 2 }\nprint(twice(21));\n:quit\n")
        .unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert!(stdout.contains("42"), "{stdout}");
    assert!(stdout.contains("Goodbye!"), "{stdout}");
    assert!(!stdout.contains("error:"), "{stdout}");
}
