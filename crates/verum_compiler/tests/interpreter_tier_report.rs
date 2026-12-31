//! Executing a program needs VBC promotion decisions. The full source-level
//! CBGR report is separately observable through diagnostics and Session.
use std::{env, fs, process::Command};
use verum_cbgr::tier_analysis::TierAnalysisResult;
use verum_common::List;
use verum_compiler::{
    CompilationPipeline, CompilerOptions, Session, hash::ContentHash, session::FunctionId,
};

const SOURCE: &str = "
    @no_implicit_prelude module app;
    fn inspect(value: &Int) -> Int { *value }
    fn main() -> Int { let value = 42; inspect(&value) }
";

fn inspect_id() -> FunctionId {
    let mut hash = ContentHash::new();
    hash.update_str("inspect");
    FunctionId(hash.finalize().to_u64())
}

fn run() -> Session {
    let dir = tempfile::tempdir().unwrap();
    let input = dir.path().join("main.vr");
    fs::write(&input, SOURCE).unwrap();
    let mut session = Session::new(CompilerOptions {
        input,
        output: dir.path().join("out"),
        ..Default::default()
    });
    session.set_jit_reporting(true);
    let result = CompilationPipeline::new_interpreter(&mut session).run_interpreter(List::new());
    if verum_compiler::embedded_stdlib_vbc::has_runtime_archive() {
        result.unwrap();
        let report = session.take_jit_report().unwrap();
        assert!(report.run_ok && !report.runtime_diagnostics);
        assert_eq!(session.take_exit_code(), Some(42));
    } else {
        // Source-only bootstrap still type checks and builds the VBC tier
        // context before requesting the archive. It cannot publish or run.
        let error = result.unwrap_err().to_string();
        assert!(
            error.starts_with("no precompiled stdlib archive embedded in this verum binary")
                && error.contains("target/precompiled-stdlib/runtime.vbca"),
            "{error}"
        );
        assert_eq!(session.take_exit_code(), None);
        assert!(session.take_compiled_vbc().is_none());
        assert!(session.take_jit_report().is_none());
    }
    assert_eq!(session.error_count(), 0);
    // No file or reparse is available when a report is requested.
    session
}

fn inspect_report(session: &Session) {
    let id = inspect_id();
    let report = session.get_tier_analysis(id).unwrap();
    assert!(report.stats.total_refs > 0);
    assert!(report.ownership.is_some());
    assert!(report.concurrency.is_some());
    assert!(report.lifetime.is_some());
    assert!(report.nll.is_some());
    assert!(session.has_tier_analysis(id));
    assert_eq!(session.tier_cache_size(), 2);
    let reports = session.all_tier_analyses();
    let totals = session.tier_statistics();
    assert_eq!(reports.len(), 2);
    assert_eq!(
        totals.total_refs,
        reports.values().map(|r| r.stats.total_refs).sum::<u64>()
    );
    assert_eq!(
        totals.functions_analyzed,
        reports
            .values()
            .map(|r| r.stats.functions_analyzed)
            .sum::<u64>()
    );
}

#[test]
fn only_quiet_execution_defers_the_full_source_report() {
    const CHILD: &str = "VERUM_TEST_INTERPRETER_TIER_REPORT";
    if env::var_os(CHILD).is_some() {
        let mut session = run();
        // A changed setting cannot retroactively erase an earlier report.
        session.options_mut().language_features.runtime.cbgr_mode = "unsafe".into();
        std::thread::scope(|scope| {
            let first = scope.spawn(|| inspect_report(&session));
            inspect_report(&session);
            first.join().unwrap();
        });
        return;
    }

    for diagnostics in [false, true] {
        let mut child = Command::new(env::current_exe().unwrap());
        child
            .args([
                "--exact",
                "only_quiet_execution_defers_the_full_source_report",
                "--nocapture",
            ])
            .env(CHILD, "1")
            .env("VERUM_TRACE_PHASES", "1")
            .env_remove("VERUM_NO_PARALLEL_CBGR")
            .env_remove("VERUM_CBGR_DIAGNOSTICS");
        if diagnostics {
            child.env("VERUM_CBGR_DIAGNOSTICS", "1");
        }
        let output = child.output().unwrap();
        let log = std::str::from_utf8(&output.stderr).unwrap();
        assert!(output.status.success(), "{log}");
        let mut phases = log.lines();
        for expected in [
            "[run_interpreter] phase_type_check:",
            "[run_interpreter] phase_cbgr_analysis:",
            "[phase_interpret] ffi_validation:",
        ] {
            assert!(phases.any(|line| line.starts_with(expected)), "{log}");
        }
        assert_eq!(
            log.contains("deferred source CBGR report"),
            !diagnostics,
            "{log}"
        );
        assert_eq!(
            log.contains("[T1102] cbgr diagnostics"),
            diagnostics,
            "{log}"
        );
    }
}

#[test]
fn later_cache_writes_take_precedence_and_clear_discards_pending_work() {
    let session = run();
    let id = inspect_id();
    session.cache_tier_analysis(id, TierAnalysisResult::empty());
    assert_eq!(session.get_tier_analysis(id).unwrap().stats.total_refs, 0);
    assert!(session.tier_statistics().total_refs > 0);
    assert_eq!(session.tier_cache_size(), 2);

    let session = run();
    session.clear_tier_cache();
    assert_eq!(session.tier_cache_size(), 0);
    assert_eq!(session.tier_statistics().total_refs, 0);
    assert!(!session.has_tier_analysis(id));
}
