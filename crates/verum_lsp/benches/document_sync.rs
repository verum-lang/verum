//! Production document synchronization. Both range and full-text edits reparse
//! the complete document and run the standalone type checker.
use criterion::{BatchSize, BenchmarkId, Criterion, criterion_group, criterion_main};
use std::{
    fmt::Write,
    hint::black_box,
    sync::{
        Barrier,
        atomic::{AtomicBool, Ordering},
    },
};
use tower_lsp::{LanguageServer, lsp_types::*};
use verum_common::List;
use verum_lsp::{DocumentStore, service::service};

fn documents(c: &mut Criterion) {
    let uri = Url::parse("file:///bench.vr").unwrap();
    let mut group = c.benchmark_group("document_store");
    for functions in [10, 100, 1000] {
        let mut source = "".to_owned();
        for i in 0..functions {
            writeln!(source, "fn func{i}() -> Int {{ {i} }}").unwrap();
        }
        let open = || {
            let store = DocumentStore::new();
            store.open(uri.clone(), source.clone(), 1);
            store
        };
        let store = open();
        assert!(store.get_diagnostics(&uri).is_empty());
        group.bench_function(BenchmarkId::new("open_and_check", functions), |b| {
            b.iter_batched_ref(
                || (DocumentStore::new(), source.clone()),
                |(store, text)| store.open(uri.clone(), std::mem::take(text), 1),
                BatchSize::PerIteration,
            );
        });
        let middle = functions / 2;
        let start = Position::new(middle, 0);
        let character = Range::new(Position::new(middle, 6), Position::new(middle, 7));
        let insert = Range::new(start, start);
        let replace = Range::new(start, Position::new(middle + 2, 0));
        let replacement = source.replacen(&format!("func{middle}"), &format!("funX{middle}"), 1);
        for (label, range, text) in [
            ("range_one_character_full_reparse", Some(character), "X"),
            (
                "range_insert_line_full_reparse",
                Some(insert),
                "fn inserted() {}\n",
            ),
            (
                "range_replace_lines_full_reparse",
                Some(replace),
                "fn replacement() {}\n",
            ),
            ("full_text_full_reparse", None, replacement.as_str()),
        ] {
            let change = TextDocumentContentChangeEvent {
                range,
                range_length: None,
                text: text.into(),
            };
            // Restore the same input version and text before every measured edit.
            group.bench_function(BenchmarkId::new(label, functions), |b| {
                b.iter_batched_ref(
                    || (open(), vec![change.clone()]),
                    |(store, changes)| {
                        store
                            .try_apply_changes(&uri, std::mem::take(changes), 2)
                            .unwrap()
                    },
                    BatchSize::PerIteration,
                );
            });
        }
        group.bench_function(BenchmarkId::new("diagnostic_snapshot", functions), |b| {
            b.iter(|| store.diagnostic_snapshot(black_box(&uri)).unwrap());
        });
        group.bench_function(BenchmarkId::new("position_to_offset", functions), |b| {
            b.iter(|| {
                store
                    .with_document(&uri, |doc| doc.position_to_offset(black_box(start)))
                    .unwrap()
            });
        });
    }
    group.finish();
}

fn lifecycle(c: &mut Criterion) {
    let mut group = c.benchmark_group("document_store");
    let store = DocumentStore::new();
    let uris: List<_> = (0..100)
        .map(|i| Url::parse(&format!("file:///doc{i}.vr")).unwrap())
        .collect();
    group.bench_function("open_close_100_documents", |b| {
        b.iter(|| {
            for uri in &uris {
                store.open(uri.clone(), "fn answer() -> Int { 42 }".into(), 1);
            }
            for uri in &uris {
                store.close(uri);
            }
        });
    });
    let uri = &uris[0];
    store.open(uri.clone(), "fn answer() -> Int { 42 }".into(), 1);
    // Keep thread startup out of the timed region.
    let barrier = Barrier::new(5);
    let done = AtomicBool::new(false);
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                loop {
                    barrier.wait();
                    if done.load(Ordering::Relaxed) {
                        break;
                    }
                    for _ in 0..100 {
                        black_box(store.diagnostic_snapshot(uri).unwrap());
                    }
                    barrier.wait();
                }
            });
        }
        group.bench_function("four_readers_100_snapshots_each", |b| {
            b.iter(|| {
                barrier.wait();
                barrier.wait();
            });
        });
        done.store(true, Ordering::Relaxed);
        barrier.wait();
    });
    group.finish();
}

fn completion(c: &mut Criterion) {
    let runtime = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();
    let uri = Url::parse("file:///completion.vr").unwrap();
    let (service, _socket) = runtime.block_on(async { service() });
    let server = service.inner();
    runtime.block_on(async {
        server
            .initialize(InitializeParams {
                initialization_options: Some(serde_json::json!({"lint":{"enabled":false}})),
                ..Default::default()
            })
            .await
            .unwrap();
        let text = (0..1000).map(|i| format!("fn func{i}() {{}}\n")).collect();
        server
            .did_open(DidOpenTextDocumentParams {
                text_document: TextDocumentItem::new(uri.clone(), "verum".into(), 1, text),
            })
            .await;
    });
    let params = CompletionParams {
        text_document_position: TextDocumentPositionParams {
            text_document: TextDocumentIdentifier { uri },
            position: Position::new(999, 0),
        },
        work_done_progress_params: Default::default(),
        partial_result_params: Default::default(),
        context: None,
    };
    c.bench_function("backend/completion/1000_functions", |b| {
        b.iter(|| {
            runtime
                .block_on(server.completion(params.clone()))
                .unwrap()
                .unwrap()
        });
    });
}

criterion_group!(benches, documents, lifecycle, completion);
criterion_main!(benches);
