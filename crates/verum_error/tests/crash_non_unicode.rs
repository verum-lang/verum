//! Exercise the actual process boundary before any Unicode argument parser.

use std::ffi::OsString;
use std::path::PathBuf;
use std::{env, fs, process};
use verum_error::crash::{self, CrashReporterConfig};

fn malformed(prefix: &str) -> OsString {
    let mut value = OsString::from(prefix);
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        value.push(std::ffi::OsStr::from_bytes(b"\xff"));
    }
    #[cfg(windows)]
    {
        use std::os::windows::ffi::OsStringExt;
        value.push(OsString::from_wide(&[0xd800]));
    }
    value
}

fn main() {
    if !cfg!(any(unix, windows)) {
        return;
    }
    if env::args_os().nth(1).as_deref() == Some("--verum-crash-probe".as_ref()) {
        check_install(env::args_os().nth(2).unwrap() == "redact");
        return;
    }

    for mode in ["redact", "raw"] {
        let dir = env::temp_dir().join(format!("verum-os-input-{}-{mode}", process::id()));
        fs::create_dir(&dir).unwrap();
        let child = process::Command::new(env::current_exe().unwrap())
            .current_dir(&dir)
            .arg("--verum-crash-probe")
            .arg(mode)
            .arg("α.vr")
            .arg(malformed("input-"))
            .env_clear()
            .env("HOME", dir.join(malformed("home-")))
            .env("VERUM_INPUT", malformed("path-"))
            .env("VeRuM_aPi_KeY", malformed("private-marker"))
            .env("VERUM_LOCALE", "日本語")
            .env(malformed("VERUM_"), "unknown-marker")
            .env("UNRELATED", malformed("ignored-marker"))
            .output()
            .unwrap();
        fs::remove_dir_all(&dir).unwrap();
        assert!(
            child.status.success(),
            "child {mode} failed ({})\n{}",
            child.status,
            std::str::from_utf8(&child.stderr).unwrap_or("<non-UTF-8 stderr>")
        );
    }
}

fn check_install(redact: bool) {
    let home = PathBuf::from(env::var_os("HOME").unwrap());
    assert_eq!(crash::default_report_dir(), home.join(".verum/crashes"));
    let dir = env::current_dir().unwrap().join("reports");
    crash::install(CrashReporterConfig {
        report_dir: Some(dir),
        capture_backtrace: false,
        install_signal_handlers: false,
        redact_sensitive_env: redact,
        ..Default::default()
    });
    let snap = crash::env_snapshot().expect("installed");
    assert_eq!(snap.argv[4], format!("{:?}", malformed("input-")));
    assert_eq!(snap.argv[3], "α.vr");
    let find = |key: &str| {
        snap.env_vars
            .iter()
            .find(|(k, _)| k == key)
            .map(|(_, v)| v.as_str())
    };
    assert_eq!(find("VERUM_LOCALE"), Some("日本語"));
    assert_eq!(
        find("VERUM_INPUT").unwrap(),
        format!("{:?}", malformed("path-"))
    );
    let secret = find("VeRuM_aPi_KeY").unwrap();
    if redact {
        assert_eq!(secret, "<redacted>");
        assert!(find("UNRELATED").is_none());
        assert!(!snap.env_vars.iter().any(|(_, v)| v == "unknown-marker"));
    } else {
        assert!(secret.contains("private-marker"));
        assert!(find("UNRELATED").unwrap().contains("ignored-marker"));
        assert!(snap.env_vars.iter().any(|(_, v)| v == "unknown-marker"));
    }

    #[cfg(panic = "unwind")]
    {
        assert!(std::panic::catch_unwind(|| panic!("controlled test crash")).is_err());
        let reports = crash::list_reports().unwrap();
        assert_eq!(reports.len(), 1);
        for path in [&reports[0], &reports[0].with_extension("json")] {
            let body = fs::read_to_string(path).unwrap();
            assert!(body.contains("controlled test crash"));
            assert!(body.contains("input-") && body.contains("path-"));
            for marker in ["private-marker", "unknown-marker", "ignored-marker"] {
                assert_eq!(body.contains(marker), !redact);
            }
            #[cfg(feature = "serde_json")]
            if path.extension().is_some_and(|ext| ext == "json") {
                let report: serde_json::Value = serde_json::from_str(&body).unwrap();
                let environment = &report["environment"];
                assert_eq!(environment["argv"][4], snap.argv[4]);
                assert_eq!(environment["env"]["VeRuM_aPi_KeY"], secret);
            }
        }
    }
}
