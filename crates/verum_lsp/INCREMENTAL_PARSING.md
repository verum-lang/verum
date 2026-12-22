# Editing a document in the Verum language server

The CLI registers the production [backend](src/backend.rs) through
[`service_with_library`](src/service.rs). Clients can send ranged edits with
`textDocument/didChange`. This is incremental text synchronization. Each
accepted batch still causes one full parse of the resulting source.

## Applying a version

1. `didOpen` gives the document a fresh file identity. The same URL may start
   again at version 1 after a close.
2. [`DocumentState`](src/document.rs) rejects stale versions. It validates
   each change against the text produced by the preceding change. Positions
   and optional range lengths count UTF-16 code units. A change without a
   range replaces all text. A bad range or length rejects the whole batch
   and leaves the previous version available.
3. The [parser adapter](src/source_parsing.rs) selects the module or script
   entry point for the resulting text. An explicit script mode persists
   between edits. A header can also select script mode. Removing it restores
   module rules for a buffer without an explicit script mode.
4. The store rebuilds the syntax and symbol information. A syntax error
   belongs to the new version and carries diagnostics. A standalone buffer
   runs its type check immediately. For a project buffer the backend schedules
   project analysis separately.
5. `didClose` discards the document, clears the workspace entry and removes
   the semantic token snapshot. Token deltas operate on encoded highlighting
   results independently of parsing.

## Verification

Run the document, editor-request and script regressions with

```sh
cargo test -p verum_lsp --test incremental_tests --test incremental_backend_e2e --test source_script_documents --test versioned_documents
```

Run the [Criterion benchmarks](benches/document_sync.rs) with

```sh
cargo bench -p verum_lsp --bench document_sync
```

The edit measurements start from a fresh standalone buffer at version 1,
with setup outside the timed region. The one-character and full-text cases
produce identical source at version 2. Labels specify the full reparse and
input sizes count one-line function declarations. Opening, snapshot reads,
coordinate conversion, document lifetime and backend completion have separate
measurements. Concurrent reads include the synchronization of four existing
threads. The completion measurement includes the in-process request handler
and excludes transport and editor rendering.
