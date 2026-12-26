//! The stream a user or a tool receives must agree with the session.
//! Counting stored diagnostics alone misses repeated rendering.
use std::{env, fs, process::Command};
use verum_common::{List, Text};
use verum_compiler::{
    CompilationPipeline, CompilerOptions, OutputFormat, Session, lint::LintLevel,
};

const CHILD: &str = "VERUM_TEST_RUN_DIAGNOSTIC_CHILD";

fn run_project(route: &str, case: &str, output_format: OutputFormat) {
    let dir = tempfile::tempdir().unwrap();
    let src = dir.path().join("src");
    fs::create_dir(&src).unwrap();
    fs::write(
        dir.path().join("verum.toml"),
        "[cog]\nname = \"demo\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    // Deliberately identical diagnostics at the same position in two files.
    for file in ["main", "other"] {
        let value = if case == "both" || case == file {
            "\"wrong\""
        } else {
            "1"
        };
        let entry = if file == "main" {
            "fn main() -> Int { 42 }"
        } else {
            ""
        };
        fs::write(
            src.join(format!("{file}.vr")),
            format!(
                "module demo.{file};\npublic fn sample() {{ let count: Int = {value}; }}\n{entry}\n"
            ),
        )
        .unwrap();
    }
    let mut options = CompilerOptions {
        input: src.join("main.vr"),
        output: dir.path().join("out"),
        output_format,
        continue_on_error: route == "collect",
        ..Default::default()
    };
    options.lint_config.missing_docs = LintLevel::Warn;
    let mut session = Session::new(options);
    let mut pipeline = CompilationPipeline::new_interpreter(&mut session);
    let result = if route == "run" {
        pipeline
            .run_interpreter(List::new())
            .map(|()| session.take_exit_code())
    } else {
        pipeline.run_for_test().map(|report| Some(report.exit_code))
    };
    let errors = match case {
        "none" => 0,
        "both" => 2,
        "main" | "other" => 1,
        _ => unreachable!(),
    };
    assert_eq!(
        session.error_count(),
        errors,
        "{}",
        session.format_diagnostics()
    );
    assert_eq!(
        session.warning_count(),
        2,
        "{}",
        session.format_diagnostics()
    );
    if errors == 0 {
        assert_eq!(result.unwrap(), Some(42));
    } else {
        assert_eq!(
            result.unwrap_err().to_string(),
            verum_diagnostics::compilation_failure_summary(errors)
        );
        assert!(session.take_exit_code().is_none());
    }
}

#[test]
fn project_reports_each_location_once() {
    if let Ok(case) = env::var(CHILD) {
        let (route, case) = case.split_once('/').unwrap();
        let (case, format) = case.split_once('/').unwrap();
        return run_project(
            route,
            case,
            if format == "json" {
                OutputFormat::Json
            } else {
                OutputFormat::Human
            },
        );
    }
    for (case, errors) in [("none", 0), ("main", 1), ("other", 1), ("both", 2)] {
        for (route, format) in [
            ("run", "human"),
            ("run", "json"),
            ("harness", "json"),
            ("collect", "human"),
        ] {
            let out = Command::new(env::current_exe().unwrap())
                .args([
                    "--exact",
                    "project_reports_each_location_once",
                    "--nocapture",
                ])
                .env(CHILD, format!("{route}/{case}/{format}"))
                .output()
                .unwrap();
            let log = Text::from_utf8_lossy(&out.stderr);
            assert!(out.status.success(), "{route}/{case}/{format}: {log}");
            if format == "human" {
                assert_eq!(log.matches("error<E400>").count(), errors, "{log}");
                assert_eq!(log.matches("warning<DOC001>").count(), 2, "{log}");
                continue;
            }
            let records = serde_json::Deserializer::from_slice(&out.stderr)
                .into_iter::<serde_json::Value>()
                .collect::<Result<List<_>, _>>()
                .unwrap_or_else(|err| panic!("{err}: {log}"));
            assert_eq!(records.len(), errors + 2, "{log}");
            for file in ["main", "other"] {
                let expected_error = case == "both" || case == file;
                for (code, count) in [("DOC001", 1), ("E400", usize::from(expected_error))] {
                    let matches = records.iter().filter(|record| {
                        let at = &record["spans"][0]["location"];
                        record["code"] == code
                            && at["line"] == 2
                            && at["file"]
                                .as_str()
                                .is_some_and(|s| s.ends_with(&format!("{file}.vr")))
                    });
                    assert_eq!(matches.count(), count, "{log}");
                }
            }
        }
    }
}
