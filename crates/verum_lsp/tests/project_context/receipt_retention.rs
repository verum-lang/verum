//! Verify which project data remains live across actual checks and tab changes.
use super::*;
use std::sync::Arc;

const PROVIDER: &str = "public fn answer() -> Int { 42 }";
const CONSUMER: &str = "mount dependency.{answer};\nfn use_answer() -> Int { answer() }";

fn open(documents: &DocumentStore, path: &Path, text: &str) -> FileId {
    documents.open_with_source_mode_deferred(
        Url::from_file_path(path).unwrap(),
        text.into(),
        1,
        SourceMode::Source,
    )
}

#[test]
fn opening_files_separately_shares_project_tables_and_unchanged_close_drops_receipts() {
    let root = tempfile::tempdir().unwrap();
    let dependency = root.path().join("dependency.vr");
    let main = root.path().join("main.vr");
    std::fs::write(&main, CONSUMER).unwrap();
    std::fs::write(&dependency, PROVIDER).unwrap();
    let main_uri = Url::from_file_path(&main).unwrap();
    let dependency_uri = Url::from_file_path(&dependency).unwrap();
    let mut project = ProjectContext::default();
    project.configure(root.path().to_owned(), None);
    let documents = DocumentStore::new();

    let first = open(&documents, &main, CONSUMER);
    assert!(project.refresh(&documents).unwrap());
    let revision = project.revision().to_owned();
    let registry = Arc::downgrade(project.registry.as_ref().unwrap());
    assert_eq!(project.analyses.len(), 1);
    assert_eq!(project.analyses.get(&main).unwrap().file_id, first);
    assert!(documents.get_diagnostics(&main_uri).is_empty());

    open(&documents, &dependency, PROVIDER);
    assert!(project.refresh(&documents).unwrap());
    assert_eq!(project.revision(), revision);
    assert_eq!(project.analyses.len(), 2);
    assert!(Arc::ptr_eq(
        &registry.upgrade().unwrap(),
        project.registry.as_ref().unwrap()
    ));
    let interfaces = &project.analyses.get(&main).unwrap().dep_interfaces;
    assert_eq!(interfaces.len(), 2);
    assert!(std::ptr::eq(
        &**interfaces,
        &*project.analyses.get(&dependency).unwrap().dep_interfaces
    ));
    let interfaces = Shared::downgrade(interfaces);
    let sources = documents
        .with_document(&main_uri, |doc| {
            assert_eq!(
                doc.project_check_count, 1,
                "opening a sibling rechecked the importer"
            );
            assert_eq!(doc.diagnostic_sources.len(), 2);
            Shared::downgrade(&doc.diagnostic_sources)
        })
        .unwrap();
    documents
        .with_document(&dependency_uri, |doc| {
            assert!(std::ptr::eq(
                &*sources.upgrade().unwrap(),
                &*doc.diagnostic_sources
            ));
        })
        .unwrap();

    // Closing an unchanged file takes the no-new-generation return path.
    for (remaining, (path, uri)) in [(1, (&main, &main_uri)), (0, (&dependency, &dependency_uri))] {
        documents.close(uri);
        project.invalidate_disk_path(path);
        assert!(!project.refresh(&documents).unwrap());
        assert_eq!(project.revision(), revision);
        assert_eq!(project.analyses.len(), remaining);
        assert!(!project.analyses.contains_key(path));
        assert_eq!(interfaces.strong_count(), remaining);
        assert_eq!(sources.strong_count(), remaining);
    }
    assert!(interfaces.upgrade().is_none());
    assert!(sources.upgrade().is_none());

    let second = open(&documents, &main, CONSUMER);
    assert_ne!(second, first);
    assert!(project.refresh(&documents).unwrap());
    assert_eq!(project.revision(), revision);
    assert_eq!(project.analyses.get(&main).unwrap().file_id, second);
    assert_eq!(
        documents.with_document(&main_uri, |doc| doc.project_check_count),
        Some(1)
    );
    assert!(documents.get_diagnostics(&main_uri).is_empty());
}

#[test]
fn changed_signature_rechecks_the_importer_and_releases_previous_generation() {
    let root = tempfile::tempdir().unwrap();
    let dependency = root.path().join("dependency.vr");
    let main = root.path().join("main.vr");
    std::fs::write(&main, CONSUMER).unwrap();
    std::fs::write(&dependency, PROVIDER).unwrap();
    let uri = Url::from_file_path(&main).unwrap();
    let mut project = ProjectContext::default();
    project.configure(root.path().to_owned(), None);
    let documents = DocumentStore::new();
    open(&documents, &main, CONSUMER);
    project.refresh(&documents).unwrap();
    assert!(documents.get_diagnostics(&uri).is_empty());
    let revision = project.revision().to_owned();
    let registry = Arc::downgrade(project.registry.as_ref().unwrap());
    let interfaces = Shared::downgrade(&project.analyses.get(&main).unwrap().dep_interfaces);
    let sources = documents
        .with_document(&uri, |doc| Shared::downgrade(&doc.diagnostic_sources))
        .unwrap();

    std::fs::write(&dependency, "public fn answer() -> Bool { true }").unwrap();
    project.invalidate_disk_path(&dependency);
    assert!(project.refresh(&documents).unwrap());
    assert_ne!(project.revision(), revision);
    assert_eq!(
        documents.with_document(&uri, |doc| doc.project_check_count),
        Some(2)
    );
    assert!(
        !documents.get_diagnostics(&uri).is_empty(),
        "Bool cannot satisfy Int"
    );
    assert!(interfaces.upgrade().is_none());
    assert!(sources.upgrade().is_none());
    assert!(registry.upgrade().is_none());

    // Invalid syntax cannot keep the previous successful type-check receipt.
    documents.try_update(&uri, "fn broken(".into(), 2).unwrap();
    project.refresh(&documents).unwrap();
    assert!(!project.analyses.contains_key(&main));
    assert!(!documents.get_diagnostics(&uri).is_empty());
}

#[test]
fn an_interrupted_publication_cannot_supply_tables_to_the_committed_generation() {
    let root = tempfile::tempdir().unwrap();
    let dependency = root.path().join("dependency.vr");
    let main = root.path().join("main.vr");
    let uri = Url::from_file_path(&main).unwrap();
    let provider = Url::from_file_path(&dependency).unwrap();
    std::fs::write(&main, CONSUMER).unwrap();
    std::fs::write(&dependency, PROVIDER).unwrap();
    let documents = DocumentStore::new();
    let mut committed = ProjectContext::default();
    committed.configure(root.path().to_owned(), None);
    open(&documents, &main, CONSUMER);
    committed.refresh(&documents).unwrap();
    let revision = committed.revision().to_owned();
    let definition = || {
        documents
            .with_document(&uri, |doc| {
                doc.project_bindings
                    .iter()
                    .find(|binding| binding.name.as_str() == "answer")
                    .and_then(|binding| binding.definition.clone())
                    .unwrap()
            })
            .unwrap()
    };
    let before = definition();
    assert_eq!(before.uri, provider);
    assert_eq!(before.range.start.line, 0);

    // Reproduce the cancellation boundary deterministically. The document and
    // its receipt have been published, while the project's committed registry
    // and revision still belong to the earlier successful check.
    std::fs::write(&dependency, "\n\npublic fn answer() -> Bool { true }").unwrap();
    let mut interrupted = ProjectContext::default();
    interrupted.configure(root.path().to_owned(), None);
    interrupted.refresh(&documents).unwrap();
    assert_ne!(interrupted.revision(), revision);
    assert_eq!(definition().range.start.line, 2);
    assert!(!documents.get_diagnostics(&uri).is_empty());
    let stale = interrupted.analyses.remove(&main).unwrap();
    let stale_interfaces = Shared::downgrade(&stale.dep_interfaces);
    committed.analyses.insert(main.clone(), stale);
    drop(interrupted);

    std::fs::write(&dependency, PROVIDER).unwrap();
    committed.invalidate_disk_path(&dependency);
    assert!(committed.refresh(&documents).unwrap());
    assert_eq!(committed.revision(), revision);
    assert_eq!(
        committed.analyses.get(&main).unwrap().revision.as_str(),
        revision
    );
    assert!(documents.get_diagnostics(&uri).is_empty());
    assert_eq!(definition(), before);
    assert!(stale_interfaces.upgrade().is_none());
}
