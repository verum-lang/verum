//! The private channel must fail before initialization on a mismatched
//! component, malformed request, or an attempt to change the launch policy.
use std::process::{Command, Stdio};

fn studio() -> Command {
    let mut process = Command::new(env!("CARGO_BIN_EXE_verum-studio"));
    process
        .env("PATH", "")
        .env("TOKIO_WORKER_THREADS", "1")
        .env_remove("VERUM_STUDIO_TOKEN")
        .stdin(Stdio::null());
    process
}

fn rejected(args: &[&str], message: &str) {
    let output = studio().arg("--from-verum-v1").args(args).output().unwrap();
    assert!(!output.status.success());
    assert!(output.stdout.is_empty(), "unexpected Studio banner");
    let error = std::str::from_utf8(&output.stderr).unwrap();
    assert!(error.contains(message), "{error}");
    assert!(!error.contains("panicked"), "{error}");
}

#[test]
fn help_needs_no_runtime_or_sdk() {
    let result = studio().arg("--help").output().unwrap();
    assert!(result.status.success(), "{result:?}");
    let help = std::str::from_utf8(&result.stdout).unwrap();
    assert!(help.contains("--stdlib-metadata FILE"));
    assert!(!help.contains("--from-verum-v1"));
}

#[test]
fn reject_mismatched_version_and_sdk_before_serving() {
    rejected(&["different-version"], "versions differ");
    rejected(
        &[env!("CARGO_PKG_VERSION"), "different-bake"],
        "different standard libraries",
    );
}

#[test]
fn hosted_mode_never_falls_back_to_standalone_configuration() {
    let version = env!("CARGO_PKG_VERSION");
    #[cfg(feature = "release-sdk")]
    let bake = verum_compiler::embedded_stdlib_vbc::runtime_bake_identity().unwrap_or("bootstrap");
    #[cfg(not(feature = "release-sdk"))]
    let bake = "bootstrap";
    rejected(&[version, bake, "24"], "Incomplete Studio credential");
    rejected(
        &[version, bake, "1000000000"],
        "Oversized Studio credential",
    );
    rejected(&[version, bake, "0"], "absolute Verum runtime");
    rejected(
        &[version, bake, "0", "--verum", "verum"],
        "absolute Verum runtime",
    );
    for option in ["--token", "--stdlib-metadata"] {
        rejected(&[version, bake, "0", option, "untrusted"], "Unknown option");
    }
}
