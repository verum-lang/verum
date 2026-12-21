//! Incremental edits must preserve the structure of a fresh lossless parse,
//! including all token kinds, trivia and the single file-level EOF.
use verum_ast::FileId;
use verum_parser::{
    EventBasedParser, IncrementalDocument, IncrementalParser, IncrementalParserEngine,
    LosslessParser,
};
use verum_syntax::{GreenNode, LspChange, LspRange, SyntaxKind, TextEdit, TextRange};

fn change(line: u32, col: u32, end_col: u32, text: &str) -> LspChange {
    LspChange {
        range: Some(LspRange {
            start_line: line,
            start_col: col,
            end_line: line,
            end_col,
        }),
        text: text.into(),
    }
}

fn assert_fresh(doc: &IncrementalDocument, expected: &str) {
    assert_eq!(doc.text(), expected);
    let fresh = EventBasedParser::parse_source(expected);
    let actual = doc.tree().unwrap();
    assert_eq!(actual.text(), expected);
    assert_eq!(doc.errors(), fresh.errors);
    assert_eq!(actual, &fresh.green);
}

fn first_item(root: &GreenNode) -> &GreenNode {
    root.children().iter().find_map(|c| c.as_node()).unwrap()
}

#[test]
fn prolonged_renames_reuse_siblings_without_growing_the_tree() {
    let source = "fn stable() {}\n@verify(certified)\n\
        public theorem same(x: Int): x == x { proof by reflexivity }\n\
        public pure fn max2_vr(x: Int) -> Int { x }\n";
    let mut doc = IncrementalDocument::new(source, 1);
    let stable = first_item(doc.tree().unwrap()).clone();
    for step in 0..256 {
        let (line, col, old, new) = match step % 4 {
            0 => (3, 15, "max2_vr", "peak2_vr"),
            1 => (2, 15, "same", "identical"),
            2 => (3, 15, "peak2_vr", "max2_vr"),
            _ => (2, 15, "identical", "same"),
        };
        let expected = doc.text().replace(old, new);
        doc.apply_changes(
            vec![change(line, col, col + old.len() as u32, new)],
            step + 2,
        );
        assert_fresh(&doc, &expected);
        assert!(std::ptr::eq(
            stable.children(),
            first_item(doc.tree().unwrap()).children()
        ));
    }
    assert_eq!(doc.stats().incremental_parses, 256);
    assert!(doc.stats().nodes_reused >= 256);
    assert!(doc.stats().max_depth < 8);
}

#[test]
fn lsp_batch_uses_each_preceding_revision_and_utf16_columns() {
    let mut doc = IncrementalDocument::new("fn end() {}\n", 1);
    doc.apply_changes(
        vec![
            change(0, 0, 0, "// 🧭 α\r\n"),
            change(0, 6, 7, "β"),
            change(1, 3, 6, "after"),
            change(1, 12, 13, " let k = 1; }"),
        ],
        2,
    );
    assert_fresh(&doc, "// 🧭 β\r\nfn after() { let k = 1; }\n");
}

#[test]
fn a_comment_in_trailing_trivia_can_consume_the_next_statement() {
    let source = "fn a() { let k = 1; return k; }\nfn b() {}";
    let offset = source.find(" return").unwrap() as u32;
    for comment in ["//", "/*"] {
        let mut doc = IncrementalDocument::new(source, 1);
        doc.apply_changes(vec![change(0, offset, offset, comment)], 2);
        assert_fresh(
            &doc,
            &source.replace(" return", &format!("{comment} return")),
        );
        doc.apply_changes(vec![change(0, offset, offset + 2, "")], 3);
        assert_fresh(&doc, source);
    }
}

#[test]
fn invalid_proof_edits_recover_without_stale_diagnostics() {
    let source =
        "fn stable() {}\ntheorem same(x: Int): x == x { proof by reflexivity }\nfn next() {}";
    let mut doc = IncrementalDocument::new(source, 1);
    let offset = "theorem same(x: ".len() as u32;
    doc.apply_changes(vec![change(1, offset, offset + 3, "")], 2);
    assert_fresh(&doc, &source.replace(": Int", ": "));
    assert!(!doc.is_valid());
    doc.apply_changes(vec![change(1, offset, offset, "Int")], 3);
    assert_fresh(&doc, source);
    assert!(doc.is_valid());
}

#[test]
fn structural_edits_are_reparsed_in_their_enclosing_context() {
    let mut engine = IncrementalParserEngine::with_source("fn a() {}fn b() {}");
    for (edit, expected) in [
        (
            TextEdit::insert(9, "fn c() {}"),
            "fn a() {}fn c() {}fn b() {}",
        ),
        (
            TextEdit::delete(TextRange::new(8, 9)),
            "fn a() {fn c() {}fn b() {}",
        ),
        (TextEdit::insert(8, "}"), "fn a() {}fn c() {}fn b() {}"),
        (
            TextEdit::insert(27, "// tail 🧭\n"),
            "fn a() {}fn c() {}fn b() {}// tail 🧭\n",
        ),
        (
            TextEdit::insert(0, "@test\n"),
            "@test\nfn a() {}fn c() {}fn b() {}// tail 🧭\n",
        ),
    ] {
        let actual = engine.apply_edit(edit);
        assert_eq!(engine.source(), expected);
        assert_eq!(actual, EventBasedParser::parse_source(expected).green);
        assert_eq!(
            actual
                .tokens()
                .filter(|t| t.kind() == SyntaxKind::EOF)
                .count(),
            1
        );
    }
}

#[test]
fn cached_parser_computes_byte_offsets_only_at_unicode_boundaries() {
    let source = format!(
        "{}\nfn one() {{}}\nfn two() {{}}\n// 🧭",
        "// α🧭\n".repeat(160)
    );
    let id = FileId::new(27);
    let mut parser = IncrementalParser::new();
    let first = parser.parse(&source, id);
    let edited = source.replace("two", "another");
    let result = parser.parse(&edited, id);
    let fresh = LosslessParser::new().parse(&edited, id);
    assert_eq!(result.green, fresh.green);
    assert_eq!(result.module.items.len(), fresh.module.items.len());
    assert!(std::ptr::eq(
        first_item(&first.green).children(),
        first_item(&result.green).children()
    ));
    let eof = edited.len();
    let appended = parser.apply_edit(eof, eof, "🧭", id);
    assert_eq!(
        appended.green,
        EventBasedParser::parse_source(&format!("{edited}🧭")).green
    );
}
