//! The workspace index owns scanned modules and temporary editor overlays.
use std::{fs, path::Path};
use tower_lsp::lsp_types::Url;
use verum_ast::FileId;
use verum_lsp::{DocumentState, workspace_index::WorkspaceIndex};

const SOURCE: &str = "fn answer() -> Int { 42 }";

fn uri(path: &Path) -> Url {
    Url::from_file_path(path).unwrap()
}

fn open(index: &WorkspaceIndex, url: &Url, doc: &DocumentState) {
    index.index_document(url, doc.module.as_ref().unwrap(), &doc.text);
}

#[test]
fn temporary_documents_do_not_accumulate_or_shadow_the_real_unknown_module() {
    let root = tempfile::tempdir().unwrap();
    let external = tempfile::tempdir().unwrap();
    let known = root.path().join("unknown.vr");
    fs::write(&known, SOURCE).unwrap();
    let known = uri(&known);
    let index = WorkspaceIndex::new();
    index.initialize(root.path());
    let doc = DocumentState::new(SOURCE.into(), 1, FileId::new(1));
    for i in 0..128 {
        let name = format!("session{i}");
        let file = uri(&root.path().join(format!("{name}.vr")));
        let outside = uri(&external.path().join(format!("{name}.vr")));
        let scratch = Url::parse(&format!("untitled:temp-{i}")).unwrap();
        for url in [&file, &outside, &scratch] {
            open(&index, url, &doc);
            open(&index, url, &doc);
            assert_eq!(index.find_symbol_across_workspace("answer").len(), 1);
            assert_eq!(index.resolve_mount(url, "unknown").as_ref(), Some(&known));
            if url == &file {
                assert_eq!(index.module_count(), 2);
                assert_eq!(index.get_module_name(url).as_deref(), Some(name.as_str()));
                assert_eq!(index.resolve_mount(url, &name).as_ref(), Some(url));
            } else {
                assert_eq!(index.module_count(), 1);
                assert_eq!(index.get_module_name(url), None);
            }
            index.clear_document(url);
            index.clear_document(url);
            assert!(index.find_symbol_across_workspace("answer").is_empty());
            assert_eq!(index.get_module_name(url), None);
            assert_eq!(index.resolve_mount(url, &name), None);
            assert_eq!(index.module_count(), 1);
        }
    }
}

#[test]
fn a_colliding_overlay_cannot_replace_or_remove_a_discovered_path() {
    let root = tempfile::tempdir().unwrap();
    let folder = root.path().join("src");
    fs::create_dir_all(folder.join("foo")).unwrap();
    let file = folder.join("foo.vr");
    fs::write(&file, SOURCE).unwrap();
    let file = uri(&file);
    let other = uri(&folder.join("foo/mod.vr"));
    let index = WorkspaceIndex::new();
    index.initialize(root.path());
    let doc = DocumentState::new(SOURCE.into(), 1, FileId::new(1));

    open(&index, &other, &doc);
    open(&index, &file, &doc);
    assert_eq!(index.module_count(), 2);
    assert_eq!(index.resolve_mount(&file, "src.foo"), None);
    index.clear_document(&file);
    assert_eq!(index.resolve_mount(&file, "src.foo"), None);
    index.clear_document(&other);
    assert_eq!(index.module_count(), 1);
    assert_eq!(index.get_module_name(&file).as_deref(), Some("src.foo"));
    for mount in ["src.foo", "src/foo"] {
        assert_eq!(index.resolve_mount(&file, mount).as_ref(), Some(&file));
    }

    open(&index, &other, &doc);
    index.initialize(root.path());
    assert_eq!(index.module_count(), 2);
    assert_eq!(index.resolve_mount(&file, "src.foo"), None);
    index.clear_document(&other);
    assert_eq!(index.resolve_mount(&file, "src.foo"), Some(file.clone()));
}

#[test]
fn disk_collisions_are_ambiguous_across_rescans_and_late_creation() {
    let root = tempfile::tempdir().unwrap();
    let file = root.path().join("foo.vr");
    let nested = root.path().join("foo/mod.vr");
    fs::create_dir(root.path().join("foo")).unwrap();
    let index = WorkspaceIndex::new();
    let from = uri(&root.path().join("main.vr"));
    index.initialize(root.path());
    fs::write(&nested, SOURCE).unwrap();
    assert_eq!(index.resolve_mount(&from, "foo"), Some(uri(&nested)));
    fs::write(&file, SOURCE).unwrap();
    assert_eq!(index.resolve_mount(&from, "foo"), None);
    index.initialize(root.path());
    assert_eq!(index.module_count(), 2);
    assert_eq!(index.resolve_mount(&from, "foo"), None);

    fs::remove_file(&file).unwrap();
    assert_eq!(index.resolve_mount(&from, "foo"), Some(uri(&nested)));
    index.initialize(root.path());
    assert_eq!(index.get_module_name(&uri(&file)), None);
    assert_eq!(index.resolve_mount(&from, "foo"), Some(uri(&nested)));
    fs::write(&file, SOURCE).unwrap();
    assert_eq!(index.resolve_mount(&from, "foo"), None);
    let other = tempfile::tempdir().unwrap();
    index.initialize(other.path());
    assert_eq!(index.module_count(), 0);
    assert_eq!(index.resolve_mount(&from, "foo"), None);
}
