//! A check consumes the exact target-selected sources used for its mount graph.
use super::{CompilationPipeline, Session, StdlibModuleResolver};
use std::fs;
use verum_ast::cfg::TargetConfig;

const FIRST: &str = "module core.sample.value; public fn read() -> Int { 1 }";
const SECOND: &str = "module core.sample.value; public fn read() -> Int { 2 }";

#[test]
fn selected_dependencies_are_read_once_and_consumed_by_the_parser() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    let sample = root.join("sample");
    fs::create_dir(&sample).unwrap();
    let header = sample.join("mod.vr");
    let dep = sample.join("value.vr");
    let entry = sample.join("caller.vr");
    let excluded = sample.join("other.vr");
    fs::write(
        &header,
        "module core.sample; public module value; public module caller;
        @cfg(target_os = \"windows\") public module other;",
    )
    .unwrap();
    fs::write(&dep, FIRST).unwrap();
    fs::write(
        &entry,
        "module core.sample.caller; mount core.sample.value.read;",
    )
    .unwrap();
    fs::write(&excluded, [0xff]).unwrap();
    let mut resolver =
        StdlibModuleResolver::with_target(&root, TargetConfig::for_target("aarch64-apple-darwin"));
    let session = Session::new(Default::default());
    let id = session.load_file(&entry).unwrap();
    let mut inputs = resolver.discover_with_origin(None, true).unwrap();
    let module = resolver.get_module("core.sample").unwrap();
    assert_eq!(module.source_files.len(), 3);
    // A dependency cannot switch revisions between the mount pass and parsing.
    fs::write(&dep, SECOND).unwrap();
    let files = CompilationPipeline::parse_stdlib_module_files(
        &session,
        &resolver,
        module,
        Some(&entry),
        &mut inputs,
    )
    .unwrap();
    assert_eq!(inputs.reads.get(&header), Some(&1));
    assert_eq!(inputs.reads.get(&dep), Some(&1));
    assert_eq!(inputs.reads.get(&entry), Some(&2));
    assert!(!inputs.reads.contains_key(&excluded));
    let caller = files.iter().find(|(path, _)| path == &entry).unwrap();
    assert_eq!(caller.1.file_id, id);
    let value = files.iter().find(|(path, _)| path == &dep).unwrap();
    assert_eq!(
        session.get_source(value.1.file_id).unwrap().source.as_str(),
        FIRST
    );
    assert!(inputs.consume(&dep, false).is_err());
    assert_eq!(inputs.reads.get(&dep), Some(&1));
    let mut next = resolver.discover_with_origin(None, true).unwrap();
    assert_eq!(next.consume(&dep, false).unwrap().as_str(), SECOND);
}

#[test]
fn entry_changes_are_rejected_on_both_sides_of_discovery() {
    assert_eq!(FIRST.len(), SECOND.len());
    for change_before_discovery in [false, true] {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().canonicalize().unwrap();
        let sample = root.join("sample");
        fs::create_dir(&sample).unwrap();
        let entry = sample.join("value.vr");
        fs::write(&entry, FIRST).unwrap();
        let session = Session::new(Default::default());
        let id = session.load_file(&entry).unwrap();
        let mut resolver = StdlibModuleResolver::new(&root);
        if change_before_discovery {
            fs::write(&entry, SECOND).unwrap();
        }
        let mut inputs = resolver.discover_with_origin(None, true).unwrap();
        if !change_before_discovery {
            fs::write(&entry, SECOND).unwrap();
        }
        let result = CompilationPipeline::parse_stdlib_module_files(
            &session,
            &resolver,
            resolver.get_module("core.sample").unwrap(),
            Some(&entry),
            &mut inputs,
        );
        let message = result.unwrap_err().to_string();
        assert!(
            message.contains("source changed during compilation"),
            "{message}"
        );
        assert!(message.contains("value.vr"), "{message}");
        assert_eq!(session.get_source(id).unwrap().source.as_str(), FIRST);
    }
}

#[test]
fn failed_read_keeps_its_origin_and_cannot_publish_a_previous_discovery() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    let entry = root.join("value.vr");
    fs::write(&entry, FIRST).unwrap();
    let mut resolver = StdlibModuleResolver::new(&root);
    let mut inputs = resolver.discover_with_origin(None, true).unwrap();
    fs::remove_file(&entry).unwrap();
    assert!(inputs.consume(&entry, true).is_err());
    fs::write(&entry, [0xff]).unwrap();
    let logical = root.join("original");
    let error = resolver
        .discover_with_origin(Some(&logical), true)
        .unwrap_err();
    assert!(
        error
            .to_string()
            .contains(&logical.join("value.vr").display().to_string())
    );
    assert_eq!(resolver.module_count(), 0);
    assert!(resolver.modules_in_order().is_empty());
}

#[test]
fn archive_builds_continue_reading_the_live_source_at_parse_time() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    let entry = root.join("value.vr");
    fs::write(&entry, FIRST).unwrap();
    let mut resolver = StdlibModuleResolver::new(&root);
    let mut inputs = resolver.discover_with_origin(None, false).unwrap();
    fs::write(&entry, SECOND).unwrap();
    assert_eq!(inputs.consume(&entry, false).unwrap().as_str(), SECOND);
}
