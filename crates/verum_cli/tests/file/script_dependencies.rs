use super::{CompilationPipeline, CompilerOptions, Session, script_cache_deps};
use std::fs;
use std::path::Path;

fn load_project(entry: &Path) -> Session {
    let mut session = Session::new(CompilerOptions {
        input: entry.to_owned(),
        ..CompilerOptions::default()
    });
    CompilationPipeline::new(&mut session)
        .load_project_modules_for_testing()
        .unwrap();
    session
}

#[test]
fn published_dependencies_require_the_observed_files_and_the_original_discovery() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let entry = root.join("main.vr");
    let helper = root.join("helper.vr");
    fs::write(
        root.join("verum.toml"),
        "[cog]\nname = \"selected\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    )
    .unwrap();
    fs::write(&entry, "fn main() {}\n").unwrap();
    let initial = CompilationPipeline::script_project_inputs(&entry).unwrap();
    assert!(initial.requires_entry_check());
    assert!(!initial.has_siblings);
    let empty = initial.membership;
    fs::write(&helper, "fn answer() -> Int { 42 }\n").unwrap();
    let discovered = CompilationPipeline::script_project_inputs(&entry).unwrap();
    assert!(discovered.has_siblings);
    let selected = discovered.membership;
    assert_ne!(empty, selected);
    let session = load_project(&entry);
    // Discovery changed between lookup and compilation. Publishing under
    // the old key would allow a future rollback to reuse the wrong program.
    assert!(script_cache_deps(&session, empty).is_none());
    session
        .load_source_string("fn virtual_fn() {}", root.join("buffer.vr"))
        .unwrap();
    let deps = script_cache_deps(&session, selected).unwrap();
    assert_eq!(deps.len(), 1);
    assert_eq!(Path::new(deps[0].path()), helper.canonicalize().unwrap());
    // Deletion after compilation must cancel publication, not drop a dep.
    fs::remove_file(helper).unwrap();
    assert!(script_cache_deps(&session, selected).is_none());
}
