use super::declaration_graph_failure;
use verum_ast::{FileId, SourceFile, Span};
use verum_fast_parser::VerumParser;
use verum_vbc::codegen::{CodegenConfig, CodegenError, CodegenErrorKind, VbcCodegen};

const OWNER: &str = "core.database.mysql.wire.frontend";
const SOURCE: &str = r#"module core.database.mysql.wire.frontend;
@intrinsic("f64_to_bits")
/* α */ fn float_to_bits_double(x: Float64) -> Int64;
"#;

#[test]
fn the_graph_reports_the_declaring_file_even_after_reordering() {
    let id = FileId::new(41);
    let parser = VerumParser::new();
    let declaration = parser.parse_module_str(SOURCE, id).unwrap();
    let sibling = parser
        .parse_module_str(
            "module core.other.frontend; fn other(x: Float64) -> UInt64 { 0 }",
            FileId::new(40),
        )
        .unwrap();
    let mut file = SourceFile::new(id, "frontend.vr".into(), SOURCE.into());
    file.path = Some("mysql/bridge/frontend.vr".into());
    let column = SOURCE
        .lines()
        .nth(2)
        .unwrap()
        .split_once("Int64")
        .unwrap()
        .0
        .chars()
        .count()
        + 1;
    for sources in [
        [("core.other.frontend", &sibling), (OWNER, &declaration)],
        [(OWNER, &declaration), ("core.other.frontend", &sibling)],
    ] {
        let mut graph = VbcCodegen::with_config(CodegenConfig::new("core"));
        let error = graph
            .collect_owned_declaration_interface(&sources)
            .expect_err("the registry requires an unsigned result");
        assert_eq!(
            file.span_text(error.span.unwrap()),
            Some("Int64"),
            "{error}"
        );
        let (diagnostic, report) = declaration_graph_failure(&sources, error, Some(&file));
        let span = diagnostic.primary_span().expect("declaration location");
        assert_eq!(diagnostic.code(), Some("E0701"));
        assert_eq!(span.file.as_str(), "mysql/bridge/frontend.vr");
        assert_eq!(
            (span.line, span.column, span.end_column),
            (3, column, column + 5)
        );
        let report = report.to_string();
        assert!(
            report.contains(&format!("mysql/bridge/frontend.vr:3:{column}")),
            "{report}"
        );
        for text in [diagnostic.message(), &report] {
            assert!(
                text.contains(OWNER) && !text.contains("core.other.frontend"),
                "{text}"
            );
            assert!(
                text.contains("float_to_bits_double") && text.contains("UInt64"),
                "{text}"
            );
        }
    }
}

#[test]
fn missing_ambiguous_and_invalid_evidence_never_borrows_a_location() {
    let id = FileId::new(19);
    let ast = VerumParser::new().parse_module_str(SOURCE, id).unwrap();
    let file = SourceFile::new(id, "selected.vr".into(), SOURCE.into());
    let unrelated = SourceFile::new(FileId::new(20), "other.vr".into(), SOURCE.into());
    let valid = Span::new(1, 3, id);
    let middle = SOURCE.find('α').unwrap() as u32 + 1;
    let selected = [(OWNER, &ast)];
    let ambiguous = [(OWNER, &ast), ("core.other.frontend", &ast)];
    for (sources, span, source) in [
        (&selected[..], None, Some(&file)),
        (&selected, Some(Span::dummy()), Some(&file)),
        (&selected, Some(Span::new(0, 0, id)), Some(&file)),
        (&selected, Some(Span::new(8, 1, id)), Some(&file)),
        (&selected, Some(Span::new(1, u32::MAX, id)), Some(&file)),
        (
            &selected,
            Some(Span::new(middle, middle + 1, id)),
            Some(&file),
        ),
        (
            &selected,
            Some(Span::new(middle - 1, middle, id)),
            Some(&file),
        ),
        (
            &selected,
            Some(Span::new(1, 3, unrelated.id)),
            Some(&unrelated),
        ),
        (&selected, Some(valid), Some(&unrelated)),
        (&selected, Some(valid), None),
        (&ambiguous, Some(valid), Some(&file)),
    ] {
        let mut error = CodegenError::new(CodegenErrorKind::ContextOutsideUsingScope {
            context: "Config".into(),
            function: "read".into(),
            method: "get".into(),
        });
        error.span = span;
        let cause = error.to_string();
        let (diagnostic, report) = declaration_graph_failure(sources, error, source);
        assert_eq!(diagnostic.code(), Some("E0702"));
        assert!(diagnostic.primary_span().is_none(), "{diagnostic:?}");
        assert_eq!(report.to_string(), diagnostic.message());
        assert_eq!(
            diagnostic.message(),
            format!("collecting stdlib declaration graph: {cause}")
        );
    }
}
