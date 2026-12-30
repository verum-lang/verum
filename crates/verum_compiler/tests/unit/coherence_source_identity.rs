//! T2800: declaration owners and source units survive public checking.
//! Coherence diagnostics are currently advisory, even in strict mode. These
//! controls assert their presence, not a compile refusal that does not exist.

use super::*;
use crate::{CompilerOptions, Session, VerifyMode};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use tempfile::TempDir;
use verum_fast_parser::VerumParser;
use verum_modules::ModuleInfo;

const IMPLEMENTATION: &str = r#"
module fixture.model;
public type Tagged is protocol { fn tag(&self) -> Int; };
public type Token is { public value: Int };
implement Tagged for Token { fn tag(&self) -> Int { self.value } }
"#;

fn fixture() -> TempDir {
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(
        directory.path().join("Verum.toml"),
        "[cog]\nname = \"fixture\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    std::fs::create_dir(directory.path().join("src")).unwrap();
    directory
}

fn write(directory: &TempDir, name: &str, source: &str) -> PathBuf {
    let path = directory.path().join("src").join(name);
    std::fs::write(&path, source).unwrap();
    path
}

fn new_session(input: &Path) -> Session {
    Session::new(CompilerOptions {
        input: input.to_owned(),
        check_only: true,
        verify_mode: VerifyMode::Runtime,
        ..Default::default()
    })
}

fn load(session: &Session, path: &Path) -> Module {
    let id = session.load_file(path).unwrap();
    let source = session.get_source(id).unwrap();
    VerumParser::new()
        .parse_module_str(source.source.as_str(), id)
        .unwrap()
}

fn coherence_messages(session: &Session) -> List<Text> {
    session
        .diagnostics()
        .iter()
        .filter(|diagnostic| diagnostic.message().contains("[coherence]"))
        .map(|diagnostic| diagnostic.message().into())
        .collect()
}

#[test]
fn linker_only_manifests_keep_owners_relative_to_the_source_root() {
    let temp = tempfile::tempdir().unwrap();
    let plain = verum_fast_parser::Parser::new("fn main() {}")
        .parse_module()
        .unwrap();
    let named = verum_fast_parser::Parser::new("module chosen.api;")
        .parse_module()
        .unwrap();
    for directory in [".work", "work..copy", "checkout"] {
        let root = temp.path().join(directory);
        std::fs::create_dir_all(root.join("src/nested")).unwrap();
        let manifest = root.join("Verum.toml");
        let probe = root.join("pass_probe.vr");
        let nested = root.join("src/nested/helper.vr");
        std::fs::write(&manifest, "[linker]\nuse_lld = false\n").unwrap();
        assert_eq!(CompilationPipeline::project_prefix_for(&root), "");
        for (module, file, expected) in [
            (&plain, &probe, "pass_probe"),
            (&plain, &nested, "nested.helper"),
            (&named, &nested, "chosen.api"),
        ] {
            let owner = CompilationPipeline::source_owner_for_path(module, file).unwrap();
            assert_eq!(owner.as_str(), expected);
            verum_vbc::module::declaration_origin(owner.as_str(), None, |_| None).unwrap();
        }
    }
}

#[test]
fn only_inferred_directory_names_can_lose_invalid_segments() {
    let temp = tempfile::tempdir().unwrap();
    let hidden = temp.path().join(".work");
    std::fs::create_dir(&hidden).unwrap();
    assert_eq!(CompilationPipeline::project_prefix_for(&hidden), "");
    assert_eq!(
        CompilationPipeline::project_prefix_for(&temp.path().join("checkout")),
        "checkout"
    );
    let manifest = hidden.join("Verum.toml");
    std::fs::write(&manifest, "[cog]\nname = 'named-cog'\n").unwrap();
    assert_eq!(CompilationPipeline::project_prefix_for(&hidden), "named_cog");

    // A malformed explicit name must reach the strict metadata validator.
    std::fs::write(&manifest, "[cog]\nname = '.broken'\n").unwrap();
    let prefix = CompilationPipeline::project_prefix_for(&hidden);
    assert_eq!(prefix, ".broken");
    let owner =
        CompilationPipeline::project_module_path_for(&hidden, &prefix, &hidden.join("main.vr"));
    let err = verum_vbc::module::declaration_origin(&owner, None, |_| None).unwrap_err();
    assert!(err.as_str().contains("malformed source module"), "{err}");
}

#[test]
fn declared_owner_preserves_qualified_short_and_headerless_sources() {
    for (source, selected, expected) in [
        ("module actual.model;", "fixture.physical", "actual.model"),
        ("module model;", "fixture.model", "fixture.model"),
        (
            "public type Token is Int;",
            "fixture.model",
            "fixture.model",
        ),
    ] {
        let module = verum_fast_parser::Parser::new(source)
            .parse_module()
            .unwrap();
        assert_eq!(
            crate::owned_source_semantics::declared_owner(&module, selected).as_str(),
            expected
        );
    }
}

#[test]
fn one_physical_source_is_registered_once_across_entry_and_both_maps() {
    let directory = fixture();
    let path = write(&directory, "model.vr", IMPLEMENTATION);
    let mut session = new_session(&path);
    let module = load(&session, &path);
    std::fs::create_dir(path.parent().unwrap().join("alias")).unwrap();
    let alias_path = path.parent().unwrap().join("alias/../model.vr");
    assert_eq!(session.load_file(&alias_path).unwrap(), module.file_id);
    // Independent in-memory snapshots may still reach coherence under distinct IDs.
    let alias_id = session.load_source_string(IMPLEMENTATION, alias_path).unwrap();
    let alias = VerumParser::new().parse_module_str(IMPLEMENTATION, alias_id).unwrap();
    assert_ne!(module.file_id, alias_id);
    let mut pipeline = CompilationPipeline::new_check(&mut session);
    pipeline
        .modules
        .insert("library.model".into(), Arc::new(module.clone()));
    pipeline
        .project_modules
        .insert("project.model".into(), Arc::new(alias));
    pipeline
        .check_protocol_coherence(&module, "fixture.model")
        .unwrap();
    assert!(
        coherence_messages(pipeline.session).is_empty(),
        "{}",
        pipeline.session.format_diagnostics()
    );
}

#[test]
fn an_unsaved_document_uses_its_project_identity_without_a_cli_input() {
    let directory = fixture();
    let path = directory.path().join("src/draft.vr");
    let source = "public fn answer() -> Int { 42 }";
    let mut session = Session::new(CompilerOptions::default());
    let file = session.load_source_string(source, path.clone()).unwrap();
    let mut pipeline = CompilationPipeline::new_check(&mut session);
    let mut ast = pipeline.phase_parse(file).unwrap();
    pipeline.check_parsed_module(&mut ast).unwrap();
    assert!(!path.exists());
    let registry = session.module_registry();
    let graph = registry.read();
    let entry = graph.get_by_path("fixture.draft").expect("unsaved project member");
    assert_eq!(entry.file_id, file);
}

#[test]
fn parsed_project_entry_discovers_siblings_for_buffers_and_physical_files() {
    let directory = fixture();
    write(&directory, "peer.vr", "public fn peer() -> Int { 7 }");
    let path = directory.path().join("src/draft.vr");
    let source = "public fn answer() -> Int { 42 }";
    for disk in [false, true] {
        let mut session = Session::new(CompilerOptions::default());
        let file = if disk {
            std::fs::write(&path, source).unwrap();
            session.load_file(&path).unwrap()
        } else {
            session.load_source_string(source, path.clone()).unwrap()
        };
        let mut pipeline = CompilationPipeline::new_check(&mut session);
        pipeline.load_project_modules_for(Some(file)).unwrap();
        let owners: List<_> = pipeline.checked_modules().map(|(name, _)| name).collect();
        assert_eq!(owners.as_slice(), &["fixture.peer"]);
        assert_eq!(path.exists(), disk);
    }
}

#[test]
fn missing_named_revisions_share_one_resolved_parent() {
    let directory = fixture();
    let src = directory.path().join("src");
    let nested = src.join("nested");
    std::fs::create_dir(&nested).unwrap();
    let path = src.join("draft.vr");
    let alias = nested.join("../draft.vr");
    let session = Session::new(CompilerOptions::default());
    let old = session.load_source_string(IMPLEMENTATION, path.clone()).unwrap();
    let current = session.load_source_string(IMPLEMENTATION, alias.clone()).unwrap();
    assert_ne!(old, current);
    let error = session.parsed_entry_path(old).unwrap_err();
    assert!(error.to_string().contains("stale parsed entry"), "{error:#}");
    let identity = Some(src.canonicalize().unwrap().join("draft.vr"));
    assert_eq!(session.parsed_entry_path(current).unwrap(), (alias.clone(), identity.clone()));
    // Saving a named document at the already selected location preserves its identity.
    std::fs::write(&path, IMPLEMENTATION).unwrap();
    assert_eq!(session.parsed_entry_path(current).unwrap(), (alias, identity));
}

#[cfg(unix)]
#[test]
fn missing_named_entry_rejects_a_retargeted_parent_before_loading_siblings() {
    use std::os::unix::fs::symlink;

    let first = fixture();
    let second = fixture();
    let links = tempfile::tempdir().unwrap();
    let alias = links.path().join("sources");
    symlink(first.path().join("src"), &alias).unwrap();
    let source = "public fn answer() -> Int { 42 }";
    let mut session = Session::new(CompilerOptions::default());
    let old = session.load_source_string(source, first.path().join("src/draft.vr")).unwrap();
    let file = session.load_source_string(source, alias.join("draft.vr")).unwrap();
    let mut pipeline = CompilationPipeline::new_check(&mut session);
    let error = pipeline.load_project_modules_for(Some(old)).unwrap_err();
    assert!(error.to_string().contains("stale parsed entry"), "{error:#}");

    // The alias points directly into src. Its own lexical parent has no manifest.
    let mut ast = pipeline.phase_parse(file).unwrap();
    pipeline.check_parsed_module(&mut ast).unwrap();
    let registry = pipeline.session.module_registry();
    assert_eq!(registry.read().get_by_path("fixture.draft").unwrap().file_id, file);

    write(&second, "foreign.vr", "public fn foreign_value() -> Int { 9 }");
    std::fs::remove_file(&alias).unwrap();
    symlink(second.path().join("src"), &alias).unwrap();
    let error = pipeline.load_project_modules_for(Some(file)).unwrap_err();
    assert!(error.to_string().contains("stale parsed entry"), "{error:#}");
    assert!(pipeline.checked_modules().all(|(owner, _)| owner != "fixture.foreign"));
}

#[cfg(unix)]
#[test]
fn inline_labels_and_disk_files_have_separate_revision_keys() {
    let directory = fixture();
    let source = "module probe; mount peer.peer;";
    let path = write(&directory, "<script>", source);
    write(&directory, "peer.vr", "public fn peer() -> Int { 7 }");
    for disk_first in [true, false] {
        let mut session = Session::new(CompilerOptions::default());
        let first = disk_first.then(|| session.load_file(&path).unwrap());
        let previous = session.load_source_string(source, path.clone()).unwrap();
        let latest = session.load_source_string(source, path.clone()).unwrap();
        let physical = first.unwrap_or_else(|| session.load_file(&path).unwrap());
        assert_ne!(latest, physical);
        assert!(session.parsed_entry_path(previous).is_err());
        assert_eq!(session.parsed_entry_path(latest).unwrap(), (path.clone(), None));
        assert_eq!(session.load_file(&path).unwrap(), physical);
        let resolved = path.canonicalize().unwrap();
        assert_eq!(session.parsed_entry_path(physical).unwrap().1.as_ref(), Some(&resolved));

        // Identical bytes and spans do not give the label the file's owner or imports.
        let parse = |id| VerumParser::new().parse_module_str(source, id).unwrap();
        let mut pipeline = CompilationPipeline::new_check(&mut session);
        let disk = parse(physical);
        let inline = parse(latest);
        assert_ne!(pipeline.source_unit_identity(&inline), pipeline.source_unit_identity(&disk));
        assert_ne!(pipeline.source_unit_identity(&parse(previous)), pipeline.source_unit_identity(&disk));
        assert_eq!(pipeline.project_source_owner(&inline).unwrap().unwrap().as_str(), "probe");
        // A short header in a physical file appends to its parent module.
        assert_eq!(
            pipeline.project_source_owner(&disk).unwrap().unwrap().as_str(),
            "fixture.<script>.probe"
        );
        pipeline.load_project_modules_for(Some(latest)).unwrap();
        assert_eq!(pipeline.checked_modules().count(), 0);
        let root = resolved.parent().unwrap();
        let mut loaded = Default::default();
        pipeline.load_imported_modules(&inline, "probe", root, &mut loaded).unwrap();
        assert!(loaded.is_empty());
        pipeline.load_imported_modules(&disk, "fixture.probe", root, &mut loaded).unwrap();
        assert!(loaded.contains("peer"));
        assert!(pipeline.session.get_module_by_path("fixture.peer").is_some());

        let mut configured = new_session(&path);
        let physical = configured.load_file(&path).unwrap();
        let mut pipeline = CompilationPipeline::new_check(&mut configured);
        pipeline.load_project_modules_for(Some(physical)).unwrap();
        assert!(pipeline.checked_modules().any(|(owner, _)| owner == "fixture.peer"));
    }
}

#[test]
fn disk_dependencies_and_named_editor_revisions_coexist_in_either_order() {
    for disk_first in [false, true] {
        let directory = fixture();
        let path = directory.path().join("src/draft.vr");
        let session = new_session(&path);
        let load_disk = || {
            std::fs::write(&path, "physical").unwrap();
            session.load_file(&path).unwrap()
        };
        let first = disk_first.then(load_disk);
        let buffer = session.load_source_string("unsaved", path.clone()).unwrap();
        if !disk_first {
            assert!(session.load_file(&path).is_err());
        }
        let disk = first.unwrap_or_else(load_disk);
        assert_ne!(buffer, disk);
        assert_eq!(session.load_file_snapshot(&path, Some("physical")).unwrap(), disk);
        assert!(session.load_file_snapshot(&path, Some("unsaved")).is_err());
        assert_eq!(session.get_source(buffer).unwrap().source.as_str(), "unsaved");
        assert_eq!(session.parsed_entry_path(buffer).unwrap().1, session.parsed_entry_path(disk).unwrap().1);
        let membership = blake3::hash(b"members");
        session.record_project_membership(Some(membership));
        let dependencies = session.script_dependencies(membership).unwrap();
        assert_eq!(dependencies.len(), 1);
        assert_eq!(dependencies[0].source.as_str(), "physical");
    }
}

#[test]
fn parsed_project_entry_rejects_missing_changed_or_superseded_sources() {
    let directory = fixture();
    let path = write(&directory, "draft.vr", IMPLEMENTATION);
    let mut session = Session::new(CompilerOptions::default());
    let file = session.load_file(&path).unwrap();
    let changed = IMPLEMENTATION.replace("self.value", "self.other");
    assert_eq!(changed.len(), IMPLEMENTATION.len());
    std::fs::write(&path, changed).unwrap();
    let mut pipeline = CompilationPipeline::new_check(&mut session);
    let error = pipeline.load_project_modules_for(Some(file)).unwrap_err();
    assert!(error.to_string().contains("source changed"), "{error:#}");
    std::fs::remove_file(&path).unwrap();
    let error = pipeline.load_project_modules_for(Some(file)).unwrap_err();
    assert_eq!(
        error.downcast_ref::<std::io::Error>().map(|err| err.kind()),
        Some(std::io::ErrorKind::NotFound)
    );
    let old = pipeline.session.load_source_string(IMPLEMENTATION, path.clone()).unwrap();
    let new = pipeline.session.load_source_string(IMPLEMENTATION, path).unwrap();
    assert_ne!(old, new);
    let error = pipeline.load_project_modules_for(Some(old)).unwrap_err();
    assert!(error.to_string().contains("stale parsed entry"), "{error:#}");
    pipeline.load_project_modules_for(Some(new)).unwrap();
}

#[test]
fn distinct_files_with_the_same_owner_keep_their_overlap_diagnostic() {
    let directory = fixture();
    let entry_path = write(
        &directory,
        "main.vr",
        "module fixture.main; fn main() -> Int { 0 }",
    );
    let left = write(&directory, "left.vr", IMPLEMENTATION);
    let right = write(&directory, "right.vr", IMPLEMENTATION);
    let mut session = new_session(&entry_path);
    let entry = load(&session, &entry_path);
    let left = load(&session, &left);
    let right = load(&session, &right);
    assert_ne!(left.file_id, right.file_id);
    let mut pipeline = CompilationPipeline::new_check(&mut session);
    pipeline
        .modules
        .insert("fixture.left".into(), Arc::new(left));
    pipeline
        .project_modules
        .insert("fixture.right".into(), Arc::new(right));
    pipeline
        .check_protocol_coherence(&entry, "fixture.main")
        .unwrap();
    let messages = coherence_messages(pipeline.session);
    assert!(
        messages
            .iter()
            .any(|message| message.contains("Overlapping implementations")
                && message.contains("fixture.model")),
        "{messages:?}"
    );
}

#[test]
fn distinct_virtual_sources_and_same_file_implementations_are_not_deduplicated() {
    let directory = fixture();
    let input = directory.path().join("virtual.vr");
    let mut session = new_session(&input);
    let first = session
        .load_source_string(IMPLEMENTATION, input.clone())
        .unwrap();
    let second = session.load_source_string(IMPLEMENTATION, input).unwrap();
    let parser = VerumParser::new();
    let entry = parser.parse_module_str(IMPLEMENTATION, first).unwrap();
    let other = parser.parse_module_str(IMPLEMENTATION, second).unwrap();
    let mut pipeline = CompilationPipeline::new_check(&mut session);
    pipeline
        .project_modules
        .insert("fixture.model".into(), Arc::new(other));
    pipeline
        .check_protocol_coherence(&entry, "fixture.model")
        .unwrap();
    assert!(
        coherence_messages(pipeline.session)
            .iter()
            .any(|message| message.contains("Overlapping implementations"))
    );

    let path = write(
        &directory,
        "repeated.vr",
        &format!("{IMPLEMENTATION}\nimplement Tagged for Token {{ fn tag(&self) -> Int {{ 0 }} }}"),
    );
    let mut session = new_session(&path);
    let entry = load(&session, &path);
    let pipeline = CompilationPipeline::new_check(&mut session);
    pipeline
        .check_protocol_coherence(&entry, "fixture.model")
        .unwrap();
    assert!(
        coherence_messages(pipeline.session)
            .iter()
            .any(|message| message.contains("Overlapping implementations"))
    );
}

#[test]
fn absolute_public_entry_uses_the_declared_owner_in_registry_and_coherence() {
    let directory = fixture();
    let path = write(&directory, "physical.vr", IMPLEMENTATION);
    assert!(path.is_absolute());
    let mut session = new_session(&path);
    let result = CompilationPipeline::new_check(&mut session).run_check_only();
    assert!(
        result.is_ok() && !session.has_errors(),
        "{result:?}\n{}",
        session.format_diagnostics()
    );
    let registry = session.module_registry();
    let registry = registry.read();
    let actual = registry
        .get_by_path("fixture.model")
        .expect("explicit header owns entry declarations");
    assert_eq!(
        session.get_source(actual.file_id).unwrap().path.as_deref(),
        Some(path.as_path())
    );
    assert!(
        registry.get_by_path("fixture.physical").is_none(),
        "physical filename invented another owner"
    );
    assert!(
        coherence_messages(&session)
            .iter()
            .all(|message| !message.contains("fixture.model")),
        "{}",
        session.format_diagnostics()
    );
}

#[test]
fn public_entry_cannot_replace_a_different_source_with_the_same_owner() {
    for registered_source in [true, false] {
        let directory = fixture();
        let original_path = write(&directory, "original.vr", IMPLEMENTATION);
        let entry_path = write(&directory, "replacement.vr", IMPLEMENTATION);
        let mut session = new_session(&entry_path);
        let original = load(&session, &original_path);
        let registry = session.module_registry();
        let owner = ModulePath::from_str("fixture.model");
        let id = registry.read().allocate_id();
        let mut info = ModuleInfo::new(
            id,
            owner.clone(),
            original.clone(),
            original.file_id,
            session.get_source(original.file_id).unwrap().source.clone(),
        );
        if !registered_source {
            info.ast.file_id = verum_ast::FileId::dummy();
        }
        info.exports = verum_modules::extract_exports_from_module(&original, id, &owner).unwrap();
        registry.write().register(info);
        let result = CompilationPipeline::new_check(&mut session).run_check_only();
        let error = result.expect_err("different source units cannot claim the same owner");
        assert!(
            format!("{error:#}").contains("conflicting source parts for owner fixture.model"),
            "{error:#}"
        );
        assert_eq!(
            registry
                .read()
                .get_by_path("fixture.model")
                .unwrap()
                .file_id,
            original.file_id
        );
    }
}

#[test]
fn prefetched_source_cannot_reuse_another_revisions_spans() {
    let directory = fixture();
    let path = write(&directory, "model.vr", IMPLEMENTATION);
    let session = new_session(&path);
    let id = session.load_file_snapshot(&path, Some(IMPLEMENTATION)).unwrap();
    assert_eq!(session.load_file(&path).unwrap(), id);
    let other = IMPLEMENTATION.replace("self.value", "self.other");
    assert_eq!(IMPLEMENTATION.len(), other.len());
    assert!(session.load_file_snapshot(&path, Some(&other)).is_err());
    assert_eq!(session.get_source(id).unwrap().source.as_str(), IMPLEMENTATION);
    assert_eq!(session.stats().num_files, 1);
}

#[test]
fn different_revisions_at_the_same_physical_path_are_not_deduplicated() {
    let directory = fixture();
    let path = write(&directory, "model.vr", IMPLEMENTATION);
    let mut session = new_session(&path);
    let entry = load(&session, &path);
    let changed = IMPLEMENTATION.replace("self.value", "42        ");
    assert_eq!(changed.len(), IMPLEMENTATION.len());
    let revision = session.load_source_string(&changed, path).unwrap();
    let other = VerumParser::new()
        .parse_module_str(&changed, revision)
        .unwrap();
    let mut pipeline = CompilationPipeline::new_check(&mut session);
    pipeline
        .project_modules
        .insert("fixture.model".into(), Arc::new(other));
    let error = pipeline
        .check_protocol_coherence(&entry, "fixture.model")
        .expect_err("a newer source snapshot must not be discarded as a file alias");
    assert!(format!("{error:#}").contains("conflicting source snapshots"));
}

#[test]
fn inline_declarations_in_the_same_file_are_distinct_source_units() {
    let directory = fixture();
    let path = write(
        &directory,
        "model.vr",
        &format!(
            "{IMPLEMENTATION}\npublic module child {{ implement Tagged for Token {{ fn tag(&self) -> Int {{ 0 }} }} }}"
        ),
    );
    let mut session = new_session(&path);
    let entry = load(&session, &path);
    let item = entry
        .items
        .iter()
        .find(|item| {
            matches!(
                &item.kind, verum_ast::ItemKind::Module(declaration) if declaration.items.is_some()
            )
        })
        .unwrap();
    let verum_ast::ItemKind::Module(declaration) = &item.kind else {
        unreachable!()
    };
    let child = Module::new(declaration.items.clone().unwrap(), entry.file_id, item.span);
    let mut pipeline = CompilationPipeline::new_check(&mut session);
    pipeline
        .project_modules
        .insert("fixture.model.child".into(), Arc::new(child));
    pipeline
        .check_protocol_coherence(&entry, "fixture.model")
        .unwrap();
    assert!(
        coherence_messages(pipeline.session)
            .iter()
            .any(|message| message.contains("Overlapping implementations")
                && message.contains("fixture.model.child")),
        "{}",
        pipeline.session.format_diagnostics()
    );
}

fn source_sdk() -> (TempDir, PathBuf) {
    let dir = fixture();
    let core = dir.path().join("core");
    std::fs::create_dir_all(core.join("math")).unwrap();
    std::fs::write(
        core.join("Verum.toml"),
        "[cog]\nname = \"core\"\nversion = \"0.1.0\"\n",
    ).unwrap();
    std::fs::write(core.join("mod.vr"), "module core; public module math;").unwrap();
    std::fs::write(
        core.join("math/mod.vr"),
        "module core.math; public module provider; public module consumer;",
    ).unwrap();
    std::fs::write(
        core.join("math/provider.vr"),
        "module core.math.provider; public fn value() -> Int { 42 }",
    ).unwrap();
    std::fs::write(
        core.join("math/consumer.vr"),
        "module core.math.consumer; mount super.provider.value; fn f() -> Int { value() }",
    ).unwrap();
    (dir, core)
}

#[test]
fn direct_core_check_uses_the_selected_entry_and_its_own_siblings() {
    let (_dir, core) = source_sdk();
    let entry = core.join("math/consumer.vr");
    let mut session = new_session(&entry);
    let id = session.load_file(&entry).unwrap();
    CompilationPipeline::new_check(&mut session).run_check_only().unwrap();
    let registered = session.get_module_by_path("core.math.consumer").unwrap();
    assert_eq!(registered.file_id, id);
    assert_eq!(session.get_module(id).unwrap().file_id, id);
    assert_eq!(session.load_file(&entry).unwrap(), id);
    assert!(session.get_module_by_path("fixture.core.math.provider").is_none());
    let provider = session.get_module_by_path("core.math.provider").unwrap();
    assert!(provider.source.contains("value() -> Int"));
    std::fs::write(core.join("math/provider.vr"),
        "module core.math.provider; public fn value() -> Bool { true }").unwrap();
    let mut session = new_session(&entry);
    CompilationPipeline::new_check(&mut session).run_check_only()
        .expect_err("a fresh source declaration disagrees with the consumer");
    assert!(session.format_diagnostics().contains("E400"), "{}", session.format_diagnostics());
}

#[test]
fn direct_core_check_refuses_two_real_sources_even_with_identical_bytes() {
    let (_dir, core) = source_sdk();
    let entry = core.join("math/consumer.vr");
    std::fs::copy(&entry, core.join("math/duplicate.vr")).unwrap();
    let mut session = new_session(&entry);
    let error = CompilationPipeline::new_check(&mut session).run_check_only().unwrap_err();
    let msg = format!("{error:#}");
    assert!(msg.contains("conflicting source parts for owner core.math.consumer"), "{msg}");
    assert!(msg.contains("consumer.vr") && msg.contains("duplicate.vr"), "{msg}");
}

#[test]
fn direct_core_check_refuses_a_stale_entry_snapshot() {
    let (_dir, core) = source_sdk();
    let entry = core.join("math/provider.vr");
    let mut session = new_session(&entry);
    session.load_file(&entry).unwrap();
    std::fs::write(&entry, "module core.math.provider; public fn value() -> Int { 24 }").unwrap();
    let error = CompilationPipeline::new_check(&mut session).run_check_only().unwrap_err();
    assert!(format!("{error:#}").contains("source changed during compilation"), "{error:#}");
}

#[test]
fn module_header_does_not_grant_a_file_source_sdk_authority() {
    let dir = fixture();
    let entry = write(&dir, "impersonator.vr", "module core.math.consumer;");
    let mut session = new_session(&entry);
    let id = session.load_file(&entry).unwrap();
    assert!(CompilationPipeline::new_check(&mut session).core_entry_root(id).is_none());
}
