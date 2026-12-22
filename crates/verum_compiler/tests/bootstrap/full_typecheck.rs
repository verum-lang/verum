//! The full check ends at the same semantic barrier as archive production.
//! Run with cargo test -p verum_compiler --lib test_stdlib_full_typecheck -- --ignored --nocapture
use super::{BootstrapSources, CompilationPipeline, CoreConfig, Session, StdlibModuleResolver};
use crate::CompilerOptions;
use anyhow::{Result, ensure};
use std::{
    fs,
    path::{Path, PathBuf},
};
use verum_common::{List, Set};

/// Freeze the target's file inventory before checking any bodies. Inactive
/// subtrees are deliberately absent. A deleted input must not disappear
/// from the expected set when the compiler discovers the tree again.
fn inventory(root: &Path, session: &Session) -> Result<Set<PathBuf>> {
    let entry = root.join("mod.vr");
    ensure!(entry.is_file(), "missing stdlib root {}", entry.display());
    let mut resolver = StdlibModuleResolver::with_target(root, session.target_config().clone());
    resolver
        .discover()
        .map_err(|error| anyhow::anyhow!("discovering {}: {error}", root.display()))?;
    let groups = resolver.modules_in_order();
    ensure!(
        groups.len() == resolver.module_count(),
        "incomplete stdlib compilation order"
    );
    let mut expected = Set::new();
    for group in groups {
        for path in &group.source_files {
            ensure!(
                expected.insert(path.clone()),
                "duplicate input {}",
                path.display()
            );
        }
    }
    ensure!(
        expected.contains(&entry),
        "stdlib root excluded from target: {}",
        entry.display()
    );
    Ok(expected)
}

fn check(root: &Path, session: &mut Session, mut expected: Set<PathBuf>) -> Result<()> {
    ensure!(!expected.is_empty(), "empty stdlib input");
    for path in &expected {
        ensure!(path.is_file(), "missing stdlib input {}", path.display());
    }
    let config = CoreConfig::new(root);
    let mut pipeline = CompilationPipeline::new_core(session, config.clone());
    let mut phase = pipeline.session.measure_phase("Stdlib discovery");
    let BootstrapSources { mut selected, .. } =
        pipeline.read_bootstrap_sources(&config, None, None, &mut phase)?;
    let count = expected.len();
    for (owner, path, _) in &selected {
        ensure!(
            expected.remove(&PathBuf::from(path.as_str())),
            "unexpected or repeated stdlib input {owner} ({path})"
        );
    }
    let mut missing: List<_> = expected.into_iter().collect();
    missing.sort_unstable();
    ensure!(missing.is_empty(), "skipped stdlib inputs: {missing:?}");
    phase.next("Stdlib source admission");
    let result = pipeline
        .bootstrap_semantics()
        .admit_selected_sources(&mut selected, pipeline.session);
    eprintln!("Stdlib admission roster ({count} files)");
    for (owner, path, _) in &selected {
        eprintln!("{owner}\t{path}");
    }
    result?;
    ensure!(
        pipeline.session.error_count() == 0,
        "{}",
        pipeline.session.format_diagnostics()
    );
    eprintln!("Checked all {count} selected stdlib files");
    Ok(())
}

#[test]
#[ignore = "T2117: check every target-selected source body in the workspace core tree"]
fn test_stdlib_full_typecheck() -> Result<()> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../core")
        .canonicalize()?;
    let target = env!("VERUM_BAKE_TARGET");
    eprintln!("Checking {} for {target}", root.display());
    let mut session = Session::new(CompilerOptions::default().with_target(target));
    let expected = inventory(&root, &session)?;
    ensure!(
        expected.len() > 1,
        "stdlib has no source files beyond mod.vr"
    );
    check(&root, &mut session, expected)
}

#[test]
fn full_check_rejects_missing_corrupt_and_ill_typed_sources() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let fresh = || Session::new(CompilerOptions::default().with_target("x86_64-unknown-linux-gnu"));
    assert!(
        inventory(root, &fresh())
            .unwrap_err()
            .to_string()
            .contains("mod.vr")
    );
    fs::write(
        root.join("mod.vr"),
        r#"module core;
        public module child;
        @cfg(target_os = "windows") public module inactive;"#,
    )?;
    fs::write(
        root.join("inactive.vr"),
        "module core.inactive; fn bad() -> Int { missing }",
    )?;
    let child = root.join("child.vr");
    fs::write(
        &child,
        "module core.child; public fn answer() -> Int { 42 }",
    )?;
    let expected = inventory(root, &fresh())?;
    assert_eq!(expected.len(), 2);
    assert!(expected.contains(&child));
    check(root, &mut fresh(), expected.clone())?;

    // Changing target selection after discovery cannot silently shorten the run.
    fs::write(
        root.join("mod.vr"),
        r#"module core;
        @cfg(target_os = "windows") public module child;
        @cfg(target_os = "windows") public module inactive;"#,
    )?;
    let err = check(root, &mut fresh(), expected.clone()).unwrap_err();
    assert!(
        err.to_string().contains("skipped stdlib inputs") && err.to_string().contains("child.vr"),
        "{err:#}"
    );
    fs::write(
        root.join("mod.vr"),
        r#"module core;
        public module child;
        @cfg(target_os = "windows") public module inactive;"#,
    )?;
    fs::remove_file(&child)?;
    let err = check(root, &mut fresh(), expected.clone()).unwrap_err();
    assert!(
        err.to_string().contains("missing stdlib input") && err.to_string().contains("child.vr"),
        "{err:#}"
    );
    fs::write(&child, "module core.child; fn broken(")?;
    let err = check(root, &mut fresh(), expected.clone()).unwrap_err();
    assert!(err.to_string().contains("child.vr"), "{err:#}");
    fs::write(
        &child,
        "module core.child; fn answer() -> Int { missing_value }",
    )?;
    let err = check(root, &mut fresh(), expected).unwrap_err();
    let message = err.to_string();
    assert!(
        message.contains("semantic checking failed")
            && message.contains("core.child")
            && !message.contains("core.inactive"),
        "{err:#}"
    );
    Ok(())
}
