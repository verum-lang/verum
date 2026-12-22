//! Source admission must not read files excluded by stdlib discovery.
//! The selected module is the complete production SemVer source; this test
//! observes loader I/O and source identity, not SemVer runtime acceptance.

use super::CompilationPipeline;
use crate::{CompilerOptions, Session};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

const SOURCE: &str = include_str!("../../../../core/base/semver.vr");
const CHILD_ROOT: &str = "VERUM_SOURCE_STDLIB_IO_ROOT";
const TEST: &str =
    "pipeline::source_stdlib_io_tests::source_loader_does_not_read_excluded_artifacts";

#[test]
fn selected_source_failures_report_the_file_before_registering_any_module() {
    let directory = tempfile::tempdir().unwrap();
    let root = directory.path().join("core");
    std::fs::create_dir(&root).unwrap();
    std::fs::write(root.join("a.vr"), "module core.a; public type A is {};").unwrap();
    // Create the later owner first. Parallel parsing must report the same
    // invalid owner regardless of directory order and worker scheduling.
    std::fs::write(root.join("c.vr"), "fn broken(").unwrap();
    let invalid = root.join("b.vr");
    for contents in [b"fn bad(".as_slice(), &[0xff]] {
        std::fs::write(&invalid, contents).unwrap();
        let mut session = Session::new(CompilerOptions::default());
        let mut pipeline = CompilationPipeline::new_core(&mut session, super::CoreConfig::new(root.clone()));
        let error = pipeline.load_stdlib_modules_scoped(None).unwrap_err();
        let message = format!("{error:#}");
        assert!(message.contains("core.b") && message.contains("b.vr"), "{message}");
        assert!(pipeline.session.module_registry().read().is_empty());
    }
}

#[test]
fn source_loader_does_not_read_excluded_artifacts() {
    if let Some(root) = std::env::var_os(CHILD_ROOT) {
        let root = PathBuf::from(root);
        let mut session = Session::new(CompilerOptions::default());
        let mut pipeline = CompilationPipeline::new_interpreter(&mut session);
        pipeline.load_stdlib_modules_scoped(None).unwrap();
        let registry = pipeline.session.module_registry();
        let registry = registry.read();
        assert_eq!(registry.len(), 1);
        let module = registry.get_by_path("core.base.semver").unwrap();
        assert_eq!(module.source.as_str(), SOURCE);
        let source = pipeline.session.get_source(module.ast.file_id).unwrap();
        assert_eq!(source.source.as_str(), SOURCE);
        assert_eq!(source.path.as_ref(), Some(&root.join("base/semver.vr")));
        return;
    }

    let directory = tempfile::tempdir().unwrap();
    let root = directory.path().join("core");
    std::fs::create_dir_all(root.join("base")).unwrap();
    std::fs::create_dir_all(root.join("target")).unwrap();
    std::fs::write(root.join("base/semver.vr"), SOURCE).unwrap();
    // A read of this excluded build artifact cannot finish: no process opens
    // the FIFO for writing. Supervise a child so regressions fail boundedly.
    assert!(
        Command::new("mkfifo")
            .arg(root.join("target/excluded.vr"))
            .status()
            .unwrap()
            .success()
    );
    let mut child = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", TEST, "--nocapture", "--test-threads=1"])
        .env(CHILD_ROOT, &root)
        .env("VERUM_STDLIB_PATH", &root)
        .env_remove("VERUM_NO_DISK_CACHE")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let deadline = Instant::now() + Duration::from_secs(5);
    let timed_out = loop {
        if child.try_wait().unwrap().is_some() {
            break false;
        }
        if Instant::now() >= deadline {
            child.kill().unwrap();
            break true;
        }
        std::thread::sleep(Duration::from_millis(10));
    };
    let output = child.wait_with_output().unwrap();
    assert!(
        !timed_out && output.status.success(),
        "source loader read an excluded artifact or lost source identity: timeout={timed_out}, status={}\n{}\n{}",
        output.status,
        verum_common::Text::from_utf8_lossy(&output.stdout),
        verum_common::Text::from_utf8_lossy(&output.stderr),
    );
}

#[test]
fn transitive_mounts_respect_the_selected_stdlib() {
    const CHILD: &str = "VERUM_TEST_MOUNT_STDLIB";
    const AMBIENT: &str = "public type Token is (Int);";
    const SELECTED: &str = "public type Token is (Bool);";

    if let Ok(mode) = std::env::var(CHILD) {
        let directory = std::env::current_dir().unwrap();
        let mut session = Session::new(CompilerOptions::default());
        let mut pipeline = if mode == "bootstrap" {
            CompilationPipeline::new_core(
                &mut session,
                super::CoreConfig::new(directory.join("selected")),
            )
        } else {
            let mut pipeline = CompilationPipeline::new_interpreter(&mut session);
            if mode == "discover" {
                pipeline.stdlib_metadata = super::StdlibMetadataState::Eager(None);
            } else {
                pipeline.set_stdlib_metadata(Default::default());
            }
            pipeline
        };
        let entry = verum_fast_parser::Parser::new("mount core.probe.Token;")
            .parse_module()
            .unwrap();
        let registry = pipeline.session.module_registry();
        let (snapshot, reads) = registry.read().observe_snapshot();
        assert!(snapshot.get_by_path("core.probe").is_none());
        let dependencies = reads.finish();
        pipeline
            .load_imported_modules(&entry, "entry", &directory, &mut Default::default())
            .unwrap();
        let current = registry.read();
        if mode == "archive" {
            dependencies.check(&current).unwrap();
            assert!(current.get_by_path("core.probe").is_none());
        } else {
            let module = current.get_by_path("core.probe").unwrap();
            assert_eq!(
                module.source.as_str(),
                if mode == "discover" {
                    AMBIENT
                } else {
                    SELECTED
                }
            );
            assert_eq!(
                dependencies.check(&current).unwrap_err().as_str(),
                "the lookup of module `core.probe` changed"
            );
        }
        drop(current);

        // A relative mount reaches the same owner as an absolute mount.
        // Use a distinct sibling so a prior lookup cannot mask the bug.
        let entry = verum_fast_parser::Parser::new("mount super.sibling.Token;")
            .parse_module()
            .unwrap();
        pipeline
            .load_imported_modules(&entry, "core.consumer", &directory, &mut Default::default())
            .unwrap();
        let current = registry.read();
        let sibling = current.get_by_path("core.sibling");
        if mode == "archive" {
            assert!(sibling.is_none(), "an archive must not read the adjacent SDK");
        } else {
            assert_eq!(
                sibling.unwrap().source.as_str(),
                if mode == "discover" { AMBIENT } else { SELECTED }
            );
        }
        std::fs::write(directory.join("verified-mode"), mode).unwrap();
        return;
    }

    let directory = tempfile::tempdir().unwrap();
    let root = directory.path();
    for (name, source) in [("core", AMBIENT), ("selected", SELECTED)] {
        std::fs::create_dir(root.join(name)).unwrap();
        std::fs::write(root.join(name).join("probe.vr"), source).unwrap();
        std::fs::write(root.join(name).join("sibling.vr"), source).unwrap();
    }
    for mode in ["archive", "bootstrap", "override", "discover"] {
        let mut command = Command::new(std::env::current_exe().unwrap());
        command
            .current_dir(root)
            .args([
                "--exact",
                "pipeline::source_stdlib_io_tests::transitive_mounts_respect_the_selected_stdlib",
                "--test-threads=1",
            ])
            .env(CHILD, mode)
            .env("VERUM_WORKSPACE_ROOT", root)
            .env_remove("VERUM_STDLIB_PATH");
        if mode == "override" {
            command.env("VERUM_STDLIB_PATH", root.join("selected"));
        }
        assert!(command.status().unwrap().success(), "{mode}");
        // An exact test filter matching zero tests also exits successfully.
        assert_eq!(
            std::fs::read_to_string(root.join("verified-mode")).unwrap(),
            mode
        );
    }
}
