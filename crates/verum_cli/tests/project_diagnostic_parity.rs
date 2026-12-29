//! Check and interpret must agree on independent source errors. The default
//! build also exercises native compilation. Standalone runtime builds need a
//! separately installed native component to reach the compiler via `build`.
use std::{fs, process::Command};
use tempfile::TempDir;
use verum_common::{List, Text};

#[path = "project_diagnostic_parity/context_errors.rs"]
mod context_errors;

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
    let mut command = Command::new(env!("CARGO_BIN_EXE_verum"));
    // Project cache admission excludes invocations with developer overrides.
    for (name, _) in std::env::vars_os() {
        if name
            .to_string_lossy()
            .to_ascii_uppercase()
            .starts_with("VERUM_")
        {
            command.env_remove(name);
        }
    }
    let output = command
        .current_dir(dir.path())
        .env("NO_COLOR", "1")
        .env("HOME", dir.path())
        .env("USERPROFILE", dir.path())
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
    if !success && args.first() == Some(&"run") {
        assert!(output.stdout.is_empty(), "invalid project ran\n{log}");
    }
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
fn independently_invalid_modules_keep_both_diagnostics_across_entry_points() {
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
        #[cfg(feature = "embedded-aot")]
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
fn module_path_collision_and_both_sibling_errors_are_reported_once() {
    let dir = project(true, true);
    let src = dir.path().join("src");
    fs::create_dir(src.join("measurements")).unwrap();
    // Both discovery orders must still see the refinement error.
    fs::copy(src.join("measurements.vr"), src.join("measurements/mod.vr")).unwrap();

    for args in [
        &["check"][..],
        &["run", "--tier", "interpret"],
        #[cfg(feature = "embedded-aot")]
        &["build", "--release"],
    ] {
        let log = invoke(&dir, args, false);
        let errors: List<_> = log
            .as_str()
            .lines()
            .map(str::trim)
            .filter(|line| line.starts_with("error<"))
            .collect();
        assert_eq!(errors.len(), 3, "{args:?}\n{log}");
        for (code, subject) in [
            ("error<E_MODULE_PATH_COLLISION>", "firstapp.measurements"),
            ("error<E503>", "read"),
            ("error<E100>", "missing_threshold"),
        ] {
            assert!(
                errors
                    .iter()
                    .any(|line| line.starts_with(code) && line.contains(subject)),
                "{args:?} missing {code} for {subject}\n{log}"
            );
        }
        // The first error exists before either module body has been checked.
        // Reporting that earlier count after the full pass is misleading.
        let mut summaries = log
            .as_str()
            .lines()
            .filter(|line| line.contains("compilation failed with "));
        assert!(
            summaries
                .next()
                .is_some_and(|line| line.ends_with("compilation failed with 3 errors"))
                && summaries.next().is_none(),
            "{args:?} expected a single final count of three\n{log}"
        );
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
fn module_path_collisions_block_warm_projects_until_the_duplicate_is_removed() {
    let dir = project(false, false);
    let run = &["run", "--tier", "interpret", "--timings"][..];
    invoke(&dir, &["check"], true);
    let first = invoke(&dir, run, true);
    assert!(first.as_str().lines().any(|line| line == "42"), "{first}");
    let warm = invoke(&dir, run, true);
    assert!(warm.contains("ProjectCachedVbc"), "{warm}");

    // Check both a mounted sibling and the entry file, which is loaded
    // separately and therefore absent from sibling discovery.
    for (name, source) in [
        (
            "measurements",
            "module firstapp.measurements;\npublic fn answer() -> Int { 58 }\n",
        ),
        ("main", "module firstapp.main;\nfn main() { print(99); }\n"),
    ] {
        let folder = dir.path().join("src").join(name);
        fs::create_dir(&folder).unwrap();
        let duplicate = folder.join("mod.vr");
        fs::write(&duplicate, source).unwrap();
        for args in [
            &["check"][..],
            run,
            #[cfg(feature = "embedded-aot")]
            &["build", "--release"],
        ] {
            let log = invoke(&dir, args, false);
            let normalized = log.as_str().replace('\\', "/");
            assert_eq!(
                normalized.matches("error<E_MODULE_PATH_COLLISION>").count(),
                1,
                "{args:?}\n{log}"
            );
            assert!(
                normalized.contains(&format!("firstapp.{name}"))
                    && normalized.contains(&format!("src/{name}.vr"))
                    && normalized.contains(&format!("src/{name}/mod.vr")),
                "{args:?}\n{log}"
            );
            assert!(!log.contains("ProjectCachedVbc"), "{log}");
            assert!(
                !log.as_str().lines().any(|s| matches!(s, "42" | "99")),
                "{log}"
            );
        }
        fs::remove_file(duplicate).unwrap();
        invoke(&dir, &["check"], true);
        let repaired = invoke(&dir, run, true);
        assert!(
            repaired.as_str().lines().any(|line| line == "42"),
            "{repaired}"
        );
    }

    // A directory-form sibling alone is valid. An explicit entry header
    // and an inline module in the same file do not create extra sources.
    let src = dir.path().join("src");
    fs::rename(src.join("measurements.vr"), src.join("measurements/mod.vr")).unwrap();
    let entry = src.join("main.vr");
    let mut body = fs::read_to_string(&entry).unwrap();
    body.push_str("module nested { public fn extra() -> Int { 7 } }\n");
    fs::write(entry, body).unwrap();
    invoke(&dir, &["check"], true);
    let directory = invoke(&dir, run, true);
    assert!(
        directory.as_str().lines().any(|line| line == "42"),
        "{directory}"
    );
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
}

#[cfg(feature = "embedded-aot")]
#[test]
fn native_project_still_executes_the_imported_bodies() {
    let dir = project(false, false);
    invoke(&dir, &["build", "--release"], true);
    let file = format!("firstapp{}", std::env::consts::EXE_SUFFIX);
    let output = Command::new(dir.path().join("target/release").join(file))
        .current_dir(dir.path())
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(Text::from_utf8_lossy(&output.stdout).trim(), "42");
}

#[test]
fn rejected_map_entries_do_not_change_later_index_diagnostics() {
    for (entry, expected, column, wrong_key) in [
        ("73: 7", "expected 'Text', found 'Int'", 36, false),
        (r#""Ada": false"#, "expected 'Int', found 'Bool'", 43, false),
        (r#""Ada": false"#, "expected 'Int', found 'Bool'", 43, true),
    ] {
        let dir = tempfile::tempdir().unwrap();
        fs::create_dir(dir.path().join("src")).unwrap();
        fs::write(
            dir.path().join("verum.toml"),
            "[cog]\nname=\"tabletest\"\nversion=\"0.1.0\"\n[language]\nprofile=\"research\"\n",
        )
        .unwrap();
        let later = if wrong_key {
            "let bad = scores[19];"
        } else {
            ""
        };
        fs::write(
            dir.path().join("src/main.vr"),
            format!(
                r#"
fn main() -> Int {{
    let scores: Map<Text, Int> = {{ {entry} }};
    {later}
    if scores["Ada"] == 7 && scores["Lin"] == 11 {{ 73 }} else {{ 11 }}
}}
"#
            ),
        )
        .unwrap();
        for args in [&["check"][..], &["run", "--interp", "."]] {
            let log = invoke(&dir, args, false);
            assert_eq!(
                log.matches("error<").count(),
                1 + usize::from(wrong_key),
                "{log}"
            );
            assert!(
                log.contains(&format!("error<E400>: Type mismatch: {expected}")),
                "{log}"
            );
            assert!(log.contains(&format!("main.vr:3:{column}")), "{log}");
            assert_eq!(log.contains("main.vr:4:"), wrong_key, "{log}");
            assert!(!log.contains("main.vr:5:"), "{log}");
        }
    }
}
