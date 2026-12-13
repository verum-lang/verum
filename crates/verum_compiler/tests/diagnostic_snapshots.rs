//! Human diagnostics belong to the bytes from which their spans were computed.
use verum_ast::Span;
use verum_compiler::{CompilerOptions, Session};
use verum_diagnostics::DiagnosticBuilder;

#[test]
fn the_checked_buffer_survives_disk_edits_and_missing_files() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("entry.vr");
    let session = Session::new(CompilerOptions::default());
    let source = "fn main() {\r\n    let n: Bool = 42;\r\n}\r\n";
    let id = session.load_source_string(source, path.clone()).unwrap();
    let start = source.find("42").unwrap() as u32;
    let span = session.convert_span(Span::new(start, start + 2, id));
    session.emit_diagnostic(DiagnosticBuilder::error().message("wrong type").span(span).build());
    for present in [false, true] {
        if present {
            std::fs::write(&path, "fn main() {\n    let stale = 99;\n}\n").unwrap();
        }
        let rendered = session.format_diagnostics();
        assert!(rendered.contains("entry.vr:2:19"), "{rendered}");
        assert!(rendered.contains("let n: Bool = 42;"), "{rendered}");
        assert!(rendered.contains("^^"), "{rendered}");
        assert!(!rendered.contains("stale"), "{rendered}");
    }

    // Equal snapshots can still supply a snippet. Distinct ones no longer
    // have enough evidence for the renderer to choose a revision.
    session.load_source_string(source, path.clone()).unwrap();
    assert!(session.format_diagnostics().contains("let n: Bool = 42;"));
    session.load_source_string("fn newer() {}", path).unwrap();
    let rendered = session.format_diagnostics();
    assert!(rendered.contains("entry.vr:2:19") && rendered.contains("wrong type"), "{rendered}");
    for stale in ["let n", "stale", "newer"] {
        assert!(!rendered.contains(stale), "{rendered}");
    }
}
