//! Round-trip the worker's real argv through the same parser used by main.
use crate::commands::test::{
    TestOptions,
    worker::{Child, Workers},
};
use crate::feature_overrides::LanguageFeatureOverrides;
use crate::tier::Tier;
use crate::{Cli, Commands};
use clap::Parser;
use std::path::Path;
use std::process::Command;
use verum_common::Text;
use verum_compiler::options::VerifyMode;

fn parse(cmd: &Command) -> Commands {
    Cli::try_parse_from(std::iter::once(cmd.get_program()).chain(cmd.get_args()))
        .unwrap()
        .command
        .unwrap()
}

fn child(cmd: &Command) -> Child {
    let Commands::Test { child, .. } = parse(cmd) else {
        panic!("expected test worker");
    };
    child
}

#[test]
fn native_worker_round_trips_selection_overrides_and_private_verify() {
    let root = Path::new("/tmp/a project");
    let file = root.join("tests/group/case.vr");
    let opts = TestOptions {
        release: true,
        coverage: true,
        verify: Some("proof".into()),
        ignored_only: true,
        filter: Some("^group/".into()),
        test_threads: Some(8),
        skip: vec!["slow".into(), "--prefix".into()],
        ..Default::default()
    };
    let features = LanguageFeatureOverrides {
        tier: Some("aot".into()),
        gpu: true,
        gpu_backend: Some("metal".into()),
        cbgr: Some("checked".into()),
        scheduler: Some("default".into()),
        no_refinement: true,
        no_cubical: true,
        no_dependent: true,
        universe_poly: true,
        no_unsafe: true,
        capabilities: true,
        mls: Some("secret".into()),
        no_compile_time: true,
        no_derive: true,
        dap: true,
        dap_port: Some(3141),
        raw_overrides: vec![
            "test.property_seed=0x40bcc236d2644c70".into(),
            "verify.solver_timeout_ms=5000".into(),
            "test.timeout_secs=12".into(),
            "test.timeout_secs=31".into(),
        ],
        ..Default::default()
    };
    let workers = Workers::new(root, &opts, Some(&features), false);
    let cmd = workers.command(Path::new("verum"), &file, Some("group/case::row[1]"));
    assert_eq!(cmd.get_current_dir(), Some(root));
    let tag = child(&cmd);
    assert!(tag.native());
    assert!(tag.selects(&file));
    assert_eq!(tag.verify, Some(VerifyMode::Proof));
    let Commands::Test {
        aot,
        interp,
        test_threads,
        format,
        exact,
        filter,
        ignored,
        include_ignored,
        skip,
        release,
        coverage,
        feature_overrides: f,
        ..
    } = parse(&cmd)
    else {
        panic!()
    };
    assert!(aot && !interp && exact && ignored && !include_ignored && release && coverage);
    assert_eq!(test_threads, Some(1));
    assert_eq!(filter.unwrap().as_str(), "group/case::row[1]");
    assert_eq!(skip, opts.skip);
    assert_eq!(format.as_str(), "json");
    assert_eq!(f.raw_overrides, features.raw_overrides);
    assert_eq!(
        (
            f.tier,
            f.gpu_backend,
            f.cbgr,
            f.scheduler,
            f.mls,
            f.dap_port
        ),
        (
            features.tier,
            features.gpu_backend,
            features.cbgr,
            features.scheduler,
            features.mls,
            features.dap_port
        )
    );
    assert!(
        f.gpu
            && f.no_refinement
            && f.no_cubical
            && f.no_dependent
            && f.universe_poly
            && f.no_unsafe
            && f.capabilities
            && f.no_compile_time
            && f.no_derive
            && f.dap
    );
}

#[test]
fn interpreter_batch_and_retry_keep_file_and_parent_selection() {
    let root = Path::new("/tmp/project");
    let opts = TestOptions {
        tier: Tier::Interpret,
        filter: Some("^unit".into()),
        test_threads: Some(3),
        include_ignored: true,
        ..Default::default()
    };
    let features = LanguageFeatureOverrides {
        no_gpu: true,
        no_dap: true,
        raw_overrides: vec!["test.differential=false".into()],
        ..Default::default()
    };
    let workers = Workers::new(root, &opts, Some(&features), false);
    assert!(!workers.native);
    for file in [root.join("tests/unit.vr"), root.join("core-tests/unit.vr")] {
        for name in [None, Some("unit::case")] {
            let cmd = workers.command(Path::new("verum"), &file, name);
            let tag = child(&cmd);
            assert!(!tag.native() && tag.file().is_some());
            for other in [root.join("tests/unit.vr"), root.join("core-tests/unit.vr")] {
                assert_eq!(tag.selects(&other), other == file);
            }
            assert!(tag.selects(&file));
            assert!(tag.verify.is_none());
            let Commands::Test {
                interp,
                aot,
                filter,
                exact,
                test_threads,
                ignored,
                include_ignored,
                feature_overrides,
                ..
            } = parse(&cmd)
            else {
                panic!()
            };
            assert!(interp && !aot && !ignored && include_ignored);
            assert_eq!(exact, name.is_some());
            assert_eq!(filter.unwrap().as_str(), name.unwrap_or("^unit"));
            assert_eq!(test_threads, Some(1));
            assert!(feature_overrides.no_gpu && feature_overrides.no_dap);
            assert_eq!(feature_overrides.raw_overrides, features.raw_overrides);
        }
    }
}

#[test]
fn isolated_workers_never_recreate_the_parent_pool() {
    let root = Path::new("project");
    for (tier, differential) in [
        (Tier::Interpret, false),
        (Tier::Interpret, true),
        (Tier::Aot, false),
    ] {
        for requested in [None, Some(0), Some(1), Some(4), Some(usize::MAX)] {
            let opts = TestOptions {
                tier,
                test_threads: requested,
                ..Default::default()
            };
            let workers = Workers::new(root, &opts, None, differential);
            let parent = Child::default();
            let limit = requested.unwrap_or(2).clamp(1, 2);
            assert_eq!(workers.parallelism(&parent, true, 3), limit);
            assert_eq!(workers.parallelism(&parent, false, 3), 1);
            assert_eq!(workers.parallelism(&parent, true, 0), 1);
            assert_eq!(workers.parallelism(&parent, true, 1), 1);
            for name in [None, Some("unit")] {
                if workers.native && name.is_none() {
                    continue;
                }
                let cmd = workers.command(Path::new("verum"), Path::new("a.vr"), name);
                assert!(cmd.get_envs().any(|(key, value)| {
                    key == "RAYON_NUM_THREADS" && value == Some(std::ffi::OsStr::new("1"))
                }));
                let Commands::Test { test_threads, .. } = parse(&cmd) else {
                    panic!()
                };
                assert_eq!(test_threads, Some(1));
                // A worker entered with stale parent options still runs serially.
                assert_eq!(workers.parallelism(&child(&cmd), true, 10), 1);
            }
        }
    }
}

#[test]
fn differential_interpreter_uses_native_isolation_and_replays_both_assignments() {
    let opts = TestOptions {
        tier: Tier::Interpret,
        ..Default::default()
    };
    let features = LanguageFeatureOverrides {
        raw_overrides: vec![
            "test.differential=false".into(),
            "test.differential=true".into(),
        ],
        ..Default::default()
    };
    let workers = Workers::new(Path::new("/tmp"), &opts, Some(&features), true);
    assert!(workers.native);
    let cmd = workers.command(Path::new("verum"), Path::new("/tmp/tests/a.vr"), Some("a"));
    let tag = child(&cmd);
    assert!(tag.native());
    assert!(crate::command_may_use_llvm(Some(&parse(&cmd)), None));
    let Commands::Test {
        interp,
        aot,
        test_threads,
        feature_overrides,
        ..
    } = parse(&cmd)
    else {
        panic!()
    };
    assert!(interp && !aot);
    assert_eq!(test_threads, Some(1));
    assert_eq!(feature_overrides.raw_overrides, features.raw_overrides);
}

#[test]
fn defaults_add_no_overrides_or_public_verify_flag() {
    let opts = TestOptions::default();
    let workers = Workers::new(Path::new("/tmp"), &opts, None, false);
    let cmd = workers.command(Path::new("verum"), Path::new("/tmp/tests/a.vr"), Some("a"));
    let Commands::Test {
        release,
        coverage,
        ignored,
        include_ignored,
        feature_overrides,
        ..
    } = parse(&cmd)
    else {
        panic!()
    };
    assert!(!release && !coverage && !ignored && !include_ignored);
    assert!(feature_overrides.raw_overrides.is_empty());
    assert!(child(&cmd).verify.is_none());
    let mut top = Command::new("verum");
    top.args(["test", "--interp"]);
    assert!(child(&top).file().is_none());
    assert!(!crate::command_may_use_llvm(Some(&parse(&top)), None));
    assert!(Cli::try_parse_from(["verum", "test", "--verify", "proof"]).is_err());
    assert!(Cli::try_parse_from(["verum", "test", "--aot", "--interp"]).is_err());
}

#[test]
fn worker_roles_are_exclusive_and_native_workers_require_a_named_test() {
    for args in [
        &["--verum-test-native-file=a.vr", "--exact"][..],
        &["--verum-test-native-file=a.vr", "--filter=case"],
        &["--verum-test-interp-file=a.vr", "--list"],
        &["--verum-test-verify=proof"],
        &[
            "--verum-test-interp-file=a.vr",
            "--verum-test-verify=unknown",
        ],
        &[
            "--verum-test-native-file=a.vr",
            "--verum-test-interp-file=a.vr",
            "--exact",
            "--filter=case",
        ],
    ] {
        let argv = ["verum", "test", "--interp"]
            .into_iter()
            .chain(args.iter().copied());
        assert!(Cli::try_parse_from(argv).is_err(), "{args:?}");
    }
    let help = Cli::try_parse_from(["verum", "test", "--help"])
        .err()
        .unwrap();
    assert_eq!(help.kind(), clap::error::ErrorKind::DisplayHelp);
    assert!(!help.to_string().contains("--verum-test-"));
}

#[cfg(unix)]
#[test]
fn file_selection_preserves_raw_path_bytes() {
    use std::{ffi::OsStr, os::unix::ffi::OsStrExt};
    let opts = TestOptions::default();
    let workers = Workers::new(Path::new("/tmp"), &opts, None, false);
    let file = Path::new(OsStr::from_bytes(b"/tmp/tests/\xfe.vr"));
    let other = Path::new(OsStr::from_bytes(b"/tmp/tests/\xff.vr"));
    let cmd = workers.command(Path::new("verum"), file, Some("same_name"));
    let tag = child(&cmd);
    assert!(tag.selects(file));
    assert!(!tag.selects(other));
}
