//! Incremental LSP text synchronization through the production document store.
use std::sync::Barrier;
use tower_lsp::lsp_types::{Position, Range, TextDocumentContentChangeEvent, Url};
use verum_lsp::{DocumentStore, document::DocumentUpdateError};

fn edit(start: (u32, u32), end: (u32, u32), text: &str) -> TextDocumentContentChangeEvent {
    TextDocumentContentChangeEvent {
        range: Some(Range::new(
            Position::new(start.0, start.1),
            Position::new(end.0, end.1),
        )),
        range_length: None,
        text: text.into(),
    }
}

#[test]
fn closing_and_reopening_the_same_uri_discards_diagnostics_and_identity() {
    let store = DocumentStore::new();
    let uri = Url::parse("file:///draft.vr").unwrap();
    let first = store.open(uri.clone(), "fn broken(".into(), 7);
    assert_eq!(store.document_count(), 1);
    let snapshot = store.diagnostic_snapshot(&uri).unwrap();
    assert_eq!(snapshot.file_id, first);
    assert_eq!(snapshot.version, 7);
    assert!(!snapshot.diagnostics.is_empty());

    store.close(&uri);
    assert_eq!(store.document_count(), 0);
    assert!(store.diagnostic_snapshot(&uri).is_none());
    assert_eq!(
        store.try_update(&uri, "fn late() {}".into(), 8),
        Err(DocumentUpdateError::NotOpen)
    );

    let second = store.open(uri.clone(), Default::default(), 1);
    assert_ne!(first, second);
    let snapshot = store.diagnostic_snapshot(&uri).unwrap();
    assert_eq!(snapshot.file_id, second);
    assert_eq!(snapshot.version, 1);
    assert!(snapshot.text.is_empty());
    assert!(snapshot.diagnostics.is_empty());
}

#[test]
fn sequential_edits_rebuild_symbols_and_clear_obsolete_diagnostics() {
    let store = DocumentStore::new();
    let uri = Url::parse("file:///changes.vr").unwrap();
    let id = store.open(uri.clone(), "fn old() -> Int {\n    1\n}\n".into(), 1);
    store
        .try_apply_changes(
            &uri,
            vec![
                edit((0, 3), (0, 6), "answer"),
                edit((0, 20), (2, 0), " 42 "),
                edit((0, 21), (0, 22), "5"),
            ],
            2,
        )
        .unwrap();
    store
        .with_document(&uri, |doc| {
            assert_eq!(doc.text, "fn answer() -> Int { 52 }\n");
            assert_eq!(doc.version, 2);
            assert!(doc.get_symbol("old").is_none());
            assert!(doc.get_symbol("answer").is_some());
            assert!(doc.diagnostics.is_empty(), "{:?}", doc.diagnostics);
        })
        .unwrap();

    store.try_update(&uri, "fn replacement(".into(), 3).unwrap();
    store
        .with_document(&uri, |doc| {
            assert!(doc.module.is_none());
            assert!(doc.get_symbol("answer").is_none());
            assert!(!doc.diagnostics.is_empty());
        })
        .unwrap();
    store
        .try_apply_changes(&uri, vec![edit((0, 15), (0, 15), ") -> Int { 9 }")], 4)
        .unwrap();
    assert!(store.try_update(&uri, "fn stale() {}".into(), 3).is_err());
    store
        .with_document(&uri, |doc| {
            assert_eq!(doc.file_id, id);
            assert_eq!(doc.version, 4);
            assert_eq!(doc.text, "fn replacement() -> Int { 9 }");
            assert!(doc.get_symbol("replacement").is_some());
            assert!(doc.diagnostics.is_empty(), "{:?}", doc.diagnostics);
        })
        .unwrap();
}

#[test]
fn concurrent_readers_observe_consistent_revisions_during_edits() {
    let store = DocumentStore::new();
    let uri = Url::parse("file:///concurrent.vr").unwrap();
    let id = store.open(uri.clone(), "fn f1() {}".into(), 1);
    let start = Barrier::new(5);
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                start.wait();
                for _ in 0..64 {
                    store
                        .with_document(&uri, |doc| {
                            let name = format!("f{}", doc.version);
                            assert_eq!(doc.file_id, id);
                            assert_eq!(doc.text, format!("fn {name}() {{}}"));
                            assert!(doc.get_symbol(&name).is_some());
                            assert!(doc.diagnostics.is_empty());
                        })
                        .unwrap();
                }
            });
        }
        start.wait();
        for version in 2..=16 {
            store
                .try_update(&uri, format!("fn f{version}() {{}}"), version)
                .unwrap();
        }
    });
    assert_eq!(store.diagnostic_snapshot(&uri).unwrap().version, 16);
}

#[test]
fn editing_the_middle_of_a_large_document_preserves_surrounding_symbols() {
    let store = DocumentStore::new();
    let uri = Url::parse("file:///large.vr").unwrap();
    let source = (0..1000).map(|i| format!("fn func{i}() {{}}\n")).collect();
    store.open(uri.clone(), source, 1);
    store
        .try_apply_changes(&uri, vec![edit((500, 7), (500, 8), "X")], 2)
        .unwrap();
    store
        .with_document(&uri, |doc| {
            assert!(doc.get_symbol("func500").is_none());
            for name in ["func0", "func499", "funcX00", "func501", "func999"] {
                assert!(doc.get_symbol(name).is_some(), "missing {name}");
            }
            assert!(doc.diagnostics.is_empty(), "{:?}", doc.diagnostics);
        })
        .unwrap();
}
