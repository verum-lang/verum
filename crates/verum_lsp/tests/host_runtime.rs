//! A host-owned runtime must outlive any number of editor configuration changes.
use serde_json::json;
use std::path::PathBuf;
use verum_lsp::lsp_config::{LspConfig, PinnedRuntime, SharedLspConfig};

#[test]
fn only_absolute_executables_can_be_pinned() {
    for value in ["", "verum", "./verum", "dir/verum", "../verum"] {
        let error = PinnedRuntime::from_absolute(value.into()).unwrap_err();
        assert_eq!(error.kind(), std::io::ErrorKind::InvalidInput);
    }
    let binary = std::env::current_exe().unwrap();
    assert!(PinnedRuntime::from_absolute(binary.ancestors().last().unwrap().to_owned()).is_err());
    assert_eq!(
        PinnedRuntime::from_absolute(binary.clone()).unwrap().path(),
        binary
    );
}

#[test]
fn host_owns_both_executables_across_initialization_reconfiguration_and_reset() {
    let host = std::env::current_exe()
        .unwrap()
        .with_file_name("Verum SDK 🛠");
    let peer = host.with_file_name("other-runtime");
    let pinned = SharedLspConfig::for_runtime(PinnedRuntime::from_absolute(host.clone()).unwrap());
    let assert_host = || {
        let cfg = pinned.snapshot();
        assert_eq!(cfg.fmt_binary.as_deref(), Some(host.as_path()));
        assert_eq!(cfg.lint_binary.as_deref(), Some(host.as_path()));
    };
    assert_host();
    pinned.apply_json(&json!({
        "fmt":{"enabled":false,"binary":"verum"},
        "lint":{"binary":"./verum","profile":"strict"}
    }));
    assert_host();
    assert!(!pinned.snapshot().fmt_enabled);
    assert_eq!(pinned.snapshot().lint_profile.as_deref(), Some("strict"));
    pinned.apply_json(&json!({"fmtBinary":peer,"lintBinary":peer,"lintEnabled":false}));
    assert_host();
    assert!(!pinned.snapshot().lint_enabled);
    pinned.apply_json(&json!({"format":{"binary":peer},"lint":{"binary":null}}));
    assert_host();
    pinned.set(LspConfig::default());
    assert_host();
    assert!(pinned.snapshot().lint_enabled);
}

#[test]
fn independent_clients_retain_separate_editor_overrides() {
    let client = SharedLspConfig::new();
    assert_eq!(client.snapshot().fmt_binary, None);
    assert_eq!(client.snapshot().lint_binary, None);
    client.apply_json(&json!({"fmt":{"binary":"formatter"},"lintBinary":"linter"}));
    assert_eq!(
        client.snapshot().fmt_binary,
        Some(PathBuf::from("formatter"))
    );
    assert_eq!(client.snapshot().lint_binary, Some(PathBuf::from("linter")));
    client.apply_json(&json!({"lint":{"binary":"next"}}));
    assert_eq!(
        client.snapshot().fmt_binary,
        Some(PathBuf::from("formatter"))
    );
    assert_eq!(client.snapshot().lint_binary, Some(PathBuf::from("next")));
}

#[cfg(unix)]
#[test]
fn runtime_path_does_not_round_trip_through_json() {
    use std::{ffi::OsString, os::unix::ffi::OsStringExt};
    let native = PathBuf::from(OsString::from_vec(b"/sdk/\xff/verum".to_vec()));
    let cfg = SharedLspConfig::for_runtime(PinnedRuntime::from_absolute(native.clone()).unwrap());
    cfg.apply_json(&json!({"fmtBinary":"verum"}));
    assert_eq!(cfg.snapshot().fmt_binary.as_deref(), Some(native.as_path()));
    assert_eq!(
        cfg.snapshot().lint_binary.as_deref(),
        Some(native.as_path())
    );
}

#[cfg(unix)]
#[tokio::test]
async fn both_subprocesses_use_the_host_and_fail_if_it_disappears() {
    use std::{fs, os::unix::fs::PermissionsExt};
    use verum_lsp::{cli_format::format_via_cli, lint_report::inspect};

    let root = tempfile::tempdir().unwrap();
    let binary = root.path().join("Host runtime 🛠");
    fs::write(
        &binary,
        r#"#!/bin/sh
if [ "$1" = fmt ] && [ "$2" = --stdin ]; then
    IFS= read -r line || exit 1
    printf 'host %s\n' "$line"
elif [ "$1" = lint ] && [ "$2" = --inspect ] && [ "$3" = --profile ] && [ "$4" = strict ]; then
    printf '%s\n' '{"schema_version":1,"files":[]}'
else
    exit 1
fi
"#,
    )
    .unwrap();
    fs::set_permissions(&binary, fs::Permissions::from_mode(0o700)).unwrap();
    let cfg = SharedLspConfig::for_runtime(PinnedRuntime::from_absolute(binary.clone()).unwrap());
    let replacement = root.path().join("other");
    cfg.apply_json(&json!({
        "fmtBinary":replacement,
        "lint":{"binary":replacement,"profile":"strict"}
    }));
    let fmt = cfg.fmt_settings();
    let lint = cfg.lint_settings();
    let pinned = lint.binary.as_deref().unwrap();
    assert_eq!(pinned, binary);
    assert_eq!(fmt.binary.as_deref(), Some(binary.as_path()));
    let text = format_via_cli("source\n", &fmt, None).await.unwrap();
    assert_eq!(text.as_deref(), Some("host source\n"));
    assert!(
        inspect(pinned, root.path(), lint.profile.as_deref())
            .await
            .unwrap()
            .files
            .is_empty()
    );
    fs::rename(&binary, &replacement).unwrap();
    cfg.apply_json(&json!({"fmtBinary":replacement, "lintBinary":replacement}));
    assert!(
        format_via_cli("source\n", &cfg.fmt_settings(), None)
            .await
            .is_err()
    );
    let lint = cfg.lint_settings();
    assert!(
        inspect(
            lint.binary.as_deref().unwrap(),
            root.path(),
            lint.profile.as_deref()
        )
        .await
        .is_err()
    );
}
