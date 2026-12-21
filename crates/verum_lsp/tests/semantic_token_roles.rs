//! Decode actual wire positions, including after edits, rather than checking only token counts.
use tower_lsp::lsp_types::{Position, Range, SemanticTokensResult};
use verum_ast::FileId;
use verum_common::{List, Maybe};
use verum_lsp::semantic_tokens::{
    SemanticTokenModifier as Modifier, SemanticTokenProvider, SemanticTokenType as Role,
};
use verum_parser::syntax_bridge::{EventBasedParser, LosslessParser};

#[derive(Debug, PartialEq, Eq)]
struct Span {
    start: Position,
    len: u32,
    role: u32,
    modifiers: u32,
}

fn spans(source: &str, range: Maybe<Range>) -> List<Span> {
    let provider = SemanticTokenProvider::new();
    let file = FileId::new(0);
    let tokens = match range {
        Some(r) => provider.compute_range(source, file, r),
        None => provider.compute(source, file),
    };
    let SemanticTokensResult::Tokens(tokens) = tokens else {
        panic!("expected semantic tokens")
    };
    let mut pos = Position::new(0, 0);
    let mut end = pos;
    tokens
        .data
        .into_iter()
        .map(|token| {
            if token.delta_line != 0 {
                pos.line += token.delta_line;
                pos.character = 0;
            }
            pos.character += token.delta_start;
            assert!(pos >= end && token.length > 0, "invalid span at {pos:?}");
            end = Position::new(pos.line, pos.character + token.length);
            Span {
                start: pos,
                len: token.length,
                role: token.token_type,
                modifiers: token.token_modifiers_bitset,
            }
        })
        .collect()
}

fn at(items: &[Span], line: u32, col: u32) -> &Span {
    items
        .iter()
        .find(|token| token.start == Position::new(line, col))
        .unwrap_or_else(|| panic!("missing token at {line}:{col} in {items:?}"))
}

#[test]
fn event_tree_matches_lossless_parser_for_documents_and_partial_edits() {
    for source in [
        "fn run(x: Int) { print(format(x)); }",
        "/* one /* two */ 😀 */\r\nlet text = f\"{x}\";",
        "type Point is { x: Int, y: Int };",
        "fn incomplete(x: Int) { let item = f(x, ",
        "fn f(x: &checked Int) -> Int { *x }",
        "let s = \"unfinished",
    ] {
        let file = FileId::new(0);
        assert_eq!(
            EventBasedParser::new().parse(source, file).green,
            LosslessParser::new().parse(source, file).green,
            "{source:?}"
        );
    }
}

#[test]
fn call_context_does_not_leak_to_arguments_or_separators() {
    let src = "fn run(x: Int) { outer(x, inner(x + x)); }";
    let tokens = spans(src, None);
    for name in ["outer", "inner"] {
        assert_eq!(
            at(&tokens, 0, src.find(name).unwrap() as u32).role,
            Role::Function as u32
        );
    }
    for (i, (offset, _)) in src.match_indices('x').enumerate() {
        let arg = at(&tokens, 0, offset as u32);
        if i == 0 {
            assert_eq!(arg.role, Role::Parameter as u32);
            assert_eq!(arg.modifiers, 1 << Modifier::Declaration as u32);
        } else {
            assert_eq!(arg.role, Role::Variable as u32);
            assert_eq!(arg.modifiers, 0);
        }
    }
    let ops: List<_> = tokens
        .iter()
        .filter(|t| t.role == Role::Operator as u32)
        .map(|t| t.start.character as usize)
        .collect();
    assert_eq!(ops.as_slice(), &[src.find('+').unwrap()]);
}

#[test]
fn ranges_are_half_open_by_utf16_column_and_document_relative() {
    let source = "fn f() {\r\n  /*😀*/ let x = 42;\r\n  let y = 3;\r\n}";
    let range = Range::new(Position::new(1, 10), Position::new(1, 15));
    let selected = spans(source, Some(range));
    assert_eq!(selected.len(), 2);
    assert_eq!(at(&selected, 1, 9).len, 3);
    assert_eq!(at(&selected, 1, 13).role, Role::Variable as u32);
    let range = Range::new(Position::new(1, 13), Position::new(2, 0));
    let selected = spans(source, Some(range));
    assert!(
        selected
            .iter()
            .all(|t| t.start.line == 1 && t.start.character >= 13)
    );
    assert_eq!(at(&selected, 1, 17).len, 2);
    for end in [12, 13] {
        let range = Range::new(Position::new(1, 13), Position::new(1, end));
        assert!(spans(source, Some(range)).is_empty());
    }
}

#[test]
fn multiline_lexemes_keep_utf16_coordinates_and_documentation_bits() {
    let src = "//! 😀\r\n/* α\r\n\r\n😀 */ let a = \"\"\"é\r\n😀\"\"\";\rfn b() {}";
    let tokens = spans(src, None);
    let doc = at(&tokens, 0, 0);
    assert_eq!(
        (doc.role, doc.len, doc.modifiers),
        (Role::Comment as u32, 6, 1 << Modifier::Documentation as u32)
    );
    for (line, col, len, role) in [
        (1, 0, 4, Role::Comment),
        (3, 0, 5, Role::Comment),
        (3, 6, 3, Role::Keyword),
        (3, 14, 4, Role::String),
        (4, 0, 5, Role::String),
        (5, 0, 2, Role::Keyword),
    ] {
        let item = at(&tokens, line, col);
        assert_eq!((item.len, item.role), (len, role as u32));
    }
    assert!(!tokens.iter().any(|item| item.start.line == 2));
}

#[test]
fn reference_modifiers_and_literals_follow_the_advertised_legend() {
    let s = "fn read(a: &checked Int, b: &unsafe Int) { let s = f\"{a} 😀\"; let t = b\"ok\"; }";
    let legend = SemanticTokenProvider::legend();
    let tokens = spans(s, None);
    for (word, modifier) in [("checked", Modifier::Checked), ("unsafe", Modifier::Unsafe)] {
        let item = at(&tokens, 0, s.find(word).unwrap() as u32);
        assert_eq!(legend.token_types[item.role as usize].as_str(), "modifier");
        assert_eq!(item.modifiers, 1 << modifier as u32);
        assert_eq!(legend.token_modifiers[modifier as usize].as_str(), word);
    }
    for literal in ["f\"{a} 😀\"", "b\"ok\""] {
        let start = s[..s.find(literal).unwrap()].encode_utf16().count() as u32;
        let item = at(&tokens, 0, start);
        assert_eq!(legend.token_types[item.role as usize].as_str(), "string");
        assert_eq!(item.len, literal.encode_utf16().count() as u32);
    }
}

#[test]
fn every_edit_prefix_keeps_ranges_inside_valid_utf16_lines() {
    let source = "/* one /* two */ 😀 */\r\nfn show(α: Text) {\n  out(inner(α), f\"{α} 😀\");\n}";
    for end in source.char_indices().map(|(i, _)| i).chain([source.len()]) {
        let edit = &source[..end];
        let lines: List<_> = edit.split('\n').collect();
        for span in spans(edit, None) {
            let line = lines[span.start.line as usize].trim_end_matches('\r');
            let utf16: List<_> = line.encode_utf16().collect();
            let start = span.start.character as usize;
            let end = start + span.len as usize;
            assert!(end <= utf16.len(), "{span:?} in {edit:?}");
            for boundary in [start, end] {
                assert!(!matches!(utf16.get(boundary), Some(0xdc00..=0xdfff)));
            }
        }
    }
}

#[test]
fn filtering_cached_full_tokens_matches_a_fresh_range() {
    let source = "fn a() {}\n/* one\n😀 */ let x = 2;\nlet y = 3;";
    let provider = SemanticTokenProvider::new();
    let file = FileId::new(0);
    let SemanticTokensResult::Tokens(full) = provider.compute(source, file) else {
        unreachable!()
    };
    for (line, from, to) in [(1, 0, 4), (2, 3, 7), (2, 9, 12), (3, 4, 6), (3, 4, 4)] {
        let range = Range::new(Position::new(line, from), Position::new(line, to));
        let SemanticTokensResult::Tokens(fresh) = provider.compute_range(source, file, range)
        else {
            unreachable!()
        };
        let filtered = verum_lsp::semantic_tokens::filter_tokens_by_range(&full.data, &range);
        assert_eq!(filtered, fresh.data);
    }
}
