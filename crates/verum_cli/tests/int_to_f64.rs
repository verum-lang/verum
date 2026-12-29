//! T6708. Resolve the standard signed method and a same-named user method
//! through the packaged library. Require each requested execution tier.
#![cfg(feature = "embedded-aot")]

use std::{
    fs,
    process::{Command, Output},
};

const SOURCE: &str = include_str!("fixtures/int_to_f64.vr");

fn run(source: &str, flag: &str) -> Output {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let home = root.join("home");
    fs::create_dir(&home).unwrap();
    fs::write(root.join("main.vr"), source).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_verum"));
    command
        .current_dir(root)
        .env("HOME", &home)
        .env("USERPROFILE", &home)
        .env("XDG_CACHE_HOME", home.join(".cache"))
        .env("VERUM_HOME", home.join(".verum"))
        .env("NO_COLOR", "1")
        .env("VERUM_STRICT_MONO", "1")
        .args(["run", flag, "--timings"]);
    if flag == "--aot" {
        command.arg("--release");
    }
    command.arg("main.vr").output().unwrap()
}

#[test]
fn signed_int_and_user_conversion_select_their_own_bodies() {
    for (flag, route) in [("--interp", "Interpreter"), ("--aot", "CompiledAot")] {
        let output = run(SOURCE, flag);
        assert_eq!(output.status.code(), Some(0), "{flag}: {output:?}");
        assert_eq!(output.stdout, b"conversion ok\n", "{flag}: {output:?}");
        let detail = std::str::from_utf8(&output.stderr).unwrap();
        assert_eq!(detail.matches("Run route ").count(), 1, "{detail}");
        assert!(detail.contains(&format!("Run route {route} ")), "{detail}");
    }
}

#[test]
fn same_named_methods_do_not_authorize_wrong_receivers_or_extra_arguments() {
    for replacement in ["n.to_f64(1)", r#""7".to_f64()"#] {
        let source = SOURCE.replace("n.to_f64()", replacement);
        assert_ne!(source, SOURCE);
        let output = run(&source, "--interp");
        let detail = std::str::from_utf8(&output.stderr).unwrap();
        assert!(
            !output.status.success() && output.stdout.is_empty(),
            "{output:?}"
        );
        assert!(
            detail.contains("error<E") && detail.contains("to_f64"),
            "{detail}"
        );
        assert!(!detail.contains("Run route "), "{detail}");
    }
}
