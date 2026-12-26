//! The three project entry points must report the same independent source
//! errors, even when either file can fail before its sibling is examined.
use std::{fs, process::Command};
use tempfile::TempDir;
use verum_common::{List, Text};

fn project(refinement: bool, mutation: bool) -> TempDir {
    let dir = tempfile::tempdir().unwrap();
    let src = dir.path().join("src");
    fs::create_dir(&src).unwrap();
    fs::write(
        dir.path().join("verum.toml"),
        "[cog]\nname=\"firstapp\"\nversion=\"0.1.0\"\n[language]\nprofile=\"application\"\n[dependencies]\nstdlib=\"0.1\"\n",
    )
    .unwrap();
    fs::write(
        src.join("main.vr"),
        r#"module firstapp.main;
mount firstapp.measurements.answer;
mount firstapp.counters.read;
fn main() {
    let mut x = 41;
    print(read(&mut x) + answer());
}
"#,
    )
    .unwrap();
    let declaration = if refinement {
        "public type Measured is Int where missing_threshold > 0;\n"
    } else {
        ""
    };
    fs::write(
        src.join("measurements.vr"),
        format!("module firstapp.measurements;\n{declaration}public fn answer() -> Int {{ 1 }}\n"),
    )
    .unwrap();
    let write = if mutation { "*x = 0; " } else { "" };
    fs::write(
        src.join("counters.vr"),
        format!(
            "module firstapp.counters;\npublic pure fn read(x: &mut Int) -> Int {{ {write}*x }}\n"
        ),
    )
    .unwrap();
    dir
}

fn invoke(dir: &TempDir, args: &[&str], success: bool) -> Text {
    let output = Command::new(env!("CARGO_BIN_EXE_verum"))
        .current_dir(dir.path())
        .env("NO_COLOR", "1")
        .env("XDG_CACHE_HOME", dir.path().join(".cache"))
        .args(args)
        .output()
        .unwrap();
    let log: Text = format!(
        "{}\n{}",
        Text::from_utf8_lossy(&output.stdout),
        Text::from_utf8_lossy(&output.stderr)
    )
    .into();
    assert!(
        output.status.code().is_some(),
        "{args:?} terminated by signal\n{log}"
    );
    assert_eq!(output.status.success(), success, "{args:?}\n{log}");
    log
}

fn diagnostics(dir: &TempDir, args: &[&str]) -> List<Text> {
    let log = invoke(dir, args, false);
    let mut messages: List<Text> = log
        .as_str()
        .lines()
        .map(str::trim)
        .filter(|line| line.starts_with("error<"))
        .map(Text::from)
        .collect();
    assert!(
        !messages.is_empty(),
        "{args:?} failed without a diagnostic\n{log}"
    );
    messages.sort();
    messages
}

#[test]
fn independently_invalid_modules_keep_both_diagnostics_in_all_three_commands() {
    let refinement = diagnostics(&project(true, false), &["check"]);
    let mutation = diagnostics(&project(false, true), &["check"]);
    assert!(
        refinement
            .iter()
            .any(|s| s.starts_with("error<E100>") && s.contains("missing_threshold")),
        "{refinement:?}"
    );
    assert!(
        mutation
            .iter()
            .any(|s| s.starts_with("error<E503>") && s.contains("read")),
        "{mutation:?}"
    );

    let both = project(true, true);
    let checked = diagnostics(&both, &["check"]);
    for message in refinement.iter().chain(mutation.iter()) {
        assert!(
            checked.contains(message),
            "missing {message} in {checked:?}"
        );
    }
    for args in [
        &["run", "--tier", "interpret"][..],
        &["build", "--release"][..],
    ] {
        let emitted = diagnostics(&both, args);
        for message in &checked {
            assert!(
                emitted.contains(message),
                "{args:?} lost {message} in {emitted:?}"
            );
        }
    }
}

#[test]
fn layout_error_names_the_sibling_in_check_and_run() {
    let dir = project(false, false);
    fs::write(
        dir.path().join("src/measurements.vr"),
        "module firstapp.measurements;\n@repr(C) public fn answer() -> Int { 1 }\n",
    )
    .unwrap();
    for args in [&["check"][..], &["run", "--tier", "interpret"]] {
        let log = invoke(&dir, args, false);
        assert!(
            log.contains("measurements.vr:2:1") && log.contains("@repr"),
            "{args:?} lost the attribute location\n{log}"
        );
    }
}

#[test]
fn valid_project_still_executes_the_imported_bodies() {
    let dir = project(false, false);
    invoke(&dir, &["check"], true);
    let result = invoke(&dir, &["run", "--tier", "interpret"], true);
    assert_eq!(
        result.as_str().lines().filter(|line| *line == "42").count(),
        1,
        "{result}"
    );
    invoke(&dir, &["build", "--release"], true);
    let file = format!("firstapp{}", std::env::consts::EXE_SUFFIX);
    let output = Command::new(dir.path().join("target/release").join(file))
        .current_dir(dir.path())
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(Text::from_utf8_lossy(&output.stdout).trim(), "42");
}
