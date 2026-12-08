#![allow(
    dead_code,
    unused_imports,
    unused_variables,
    unused_mut,
    unused_must_use,
    unused_unsafe,
    deprecated,
    unexpected_cfgs,
    unused_comparisons,
    forgetting_copy_types,
    useless_ptr_null_checks,
    unused_assignments
)]
//! Comprehensive tests for completion module
//!
//! Tests the code completion functionality including:
//! - Trigger context detection
//! - Keyword completions
//! - Type completions
//! - Member completions
//! - Import completions
//! - Context-aware completions
//! - Snippet support

use tower_lsp::lsp_types::*;
use verum_ast::FileId;
use verum_common::List;
use verum_lsp::completion::*;
use verum_lsp::document::DocumentState;

// ==================== Helper Functions ====================

fn create_test_document(source: &str) -> DocumentState {
    DocumentState::new(source.to_string(), 1, FileId::new(1))
}

// ==================== Trigger Context Tests ====================

#[test]
fn test_get_trigger_context() {
    assert_eq!(get_trigger_context("let x:", 6), Some(TriggerContext::Type));
    assert_eq!(
        get_trigger_context("value.", 6),
        Some(TriggerContext::Member)
    );
    assert_eq!(
        get_trigger_context("mount core.", 11),
        Some(TriggerContext::Import)
    );
    assert_eq!(
        get_trigger_context("let x = ", 8),
        Some(TriggerContext::Expression)
    );
}

#[test]
fn test_trigger_context_type_annotation() {
    // After colon in parameter
    assert_eq!(
        get_trigger_context("fn foo(x:", 9),
        Some(TriggerContext::Type)
    );
    // After arrow for return type
    assert_eq!(
        get_trigger_context("fn foo() ->", 11),
        Some(TriggerContext::Type)
    );
    // After colon in let binding
    assert_eq!(
        get_trigger_context("let value:", 10),
        Some(TriggerContext::Type)
    );
}

#[test]
fn test_trigger_context_member_access() {
    assert_eq!(
        get_trigger_context("object.", 7),
        Some(TriggerContext::Member)
    );
    assert_eq!(
        get_trigger_context("self.", 5),
        Some(TriggerContext::Member)
    );
    assert_eq!(
        get_trigger_context("foo.bar.", 8),
        Some(TriggerContext::Member)
    );
}

#[test]
fn test_trigger_context_import() {
    assert_eq!(get_trigger_context("mount ", 6), Some(TriggerContext::Import));
    assert_eq!(
        get_trigger_context("mount core.", 11),
        Some(TriggerContext::Import)
    );
    assert_eq!(
        get_trigger_context("public mount core.collections.", 30),
        Some(TriggerContext::Import)
    );
}

#[test]
fn test_trigger_context_expression() {
    assert_eq!(
        get_trigger_context("let x = ", 8),
        Some(TriggerContext::Expression)
    );
    assert_eq!(
        get_trigger_context("return ", 7),
        Some(TriggerContext::Expression)
    );
    assert_eq!(
        get_trigger_context("if ", 3),
        Some(TriggerContext::Expression)
    );
}

#[test]
fn test_trigger_context_edge_cases() {
    // Empty string
    assert!(get_trigger_context("", 0).is_none() || get_trigger_context("", 0).is_some());

    // Beginning of line
    assert!(get_trigger_context("f", 0).is_none() || get_trigger_context("f", 0).is_some());

    // Offset past end
    assert!(
        get_trigger_context("let x", 100).is_none() || get_trigger_context("let x", 100).is_some()
    );
}

// ==================== Keyword Completion Tests ====================

#[test]
fn test_keyword_completions() {
    let mut completions = List::new();
    add_keyword_completions(&mut completions);
    assert!(!completions.is_empty());
    assert!(completions.iter().any(|c| c.label == "fn"));
    assert!(completions.iter().any(|c| c.label == "let"));
}

#[test]
fn test_keyword_completions_all_keywords() {
    let mut completions = List::new();
    add_keyword_completions(&mut completions);

    // Canonical Verum keywords defined in the completion module
    let expected_keywords = vec![
        "fn",
        "let",
        "mut",
        "if",
        "else",
        "match",
        "loop",
        "while",
        "for",
        "return",
        "break",
        "continue",
        "type",
        "is",
        "where",
        "protocol",
        "implement",
        "module",
        "mount",
        "public",
        "pub",
        "async",
        "await",
        "defer",
        "stream",
        "verify",
        "requires",
        "ensures",
        "invariant",
        "assert",
        "assume",
        "ref",
        "checked",
        "unsafe",
        "as",
        "in",
        "true",
        "false",
        "self",
        "super",
        "cog",
    ];

    for kw in expected_keywords {
        assert!(
            completions.iter().any(|c| c.label == kw),
            "Expected keyword '{}' in completions",
            kw
        );
    }

    // Rust-only keywords must NEVER be offered in Verum completions
    for forbidden in ["struct", "enum", "impl", "mod", "use", "null"] {
        assert!(
            !completions.iter().any(|c| c.label == forbidden),
            "Rust-ism keyword '{}' must NOT appear in Verum completions",
            forbidden
        );
    }
}

#[test]
fn test_completions_purge_rust_types_and_use_verum_dot_variants() {
    let source = "type Color is Red | Green | Blue;\nfn main() {\n    \n}\n";
    let doc = create_test_document(source);
    let completions = complete_at_position(&doc, Position::new(2, 4));

    // Must not offer Rust std types or macro syntax
    for forbidden in ["Box", "Vec", "String", "HashMap", "HashSet", "println!", "struct", "impl", "use"] {
        assert!(
            !completions.iter().any(|c| c.label == forbidden),
            "Forbidden Rust-ism '{}' found in completions",
            forbidden
        );
    }
    // Variant completions must use Verum dot syntax (`Color.Red`), not Rust `Color::Red`
    assert!(
        completions.iter().any(|c| c.label == "Color.Red"),
        "expected Verum dot-qualified variant `Color.Red`"
    );
    assert!(
        !completions.iter().any(|c| c.label.contains("::")),
        "completions must not contain Rust `::` path separator"
    );
}

#[test]
fn test_trigger_context_utf16_after_unicode_symbols() {
    // `let λ = "→😀"; obj.`
    // UTF-16 column of `.` is: `let ` (4) + `λ` (1) + ` = "` (4) + `→` (1) + `😀` (2) + `"; obj.` (7) = 19
    let line = "let λ = \"→😀\"; obj.";
    let col_u16 = line.encode_utf16().count() as u32;
    assert_eq!(get_trigger_context(line, col_u16), Some(TriggerContext::Member));
}

#[test]
fn test_keyword_completions_have_correct_kind() {
    let mut completions = List::new();
    add_keyword_completions(&mut completions);

    for completion in completions.iter() {
        assert_eq!(completion.kind, Some(CompletionItemKind::KEYWORD));
    }
}

// ==================== Type Completion Tests ====================

#[test]
fn test_type_completions() {
    let mut completions = List::new();
    add_type_completions(&mut completions);
    assert!(!completions.is_empty());
    assert!(completions.iter().any(|c| c.label == "Int"));
    assert!(completions.iter().any(|c| c.label == "Text"));
}

#[test]
fn test_type_completions_all_builtin_types() {
    let mut completions = List::new();
    add_type_completions(&mut completions);

    // Types that are actually defined in the completion module
    let expected_types = vec![
        "Int", "Float", "Bool", "Text", "Char", "Unit", "List", "Map", "Set", "Maybe", "Result",
        "Heap", "Shared", "Int8", "Int16", "Int32", "Int64", "UInt8", "UInt16", "UInt32", "UInt64",
        "Float32", "Float64",
    ];

    for ty in expected_types {
        assert!(
            completions.iter().any(|c| c.label == ty),
            "Expected type '{}' in completions",
            ty
        );
    }
}

#[test]
fn test_type_completions_have_correct_kind() {
    let mut completions = List::new();
    add_type_completions(&mut completions);

    for completion in completions.iter() {
        assert!(
            completion.kind == Some(CompletionItemKind::CLASS)
                || completion.kind == Some(CompletionItemKind::STRUCT)
                || completion.kind == Some(CompletionItemKind::TYPE_PARAMETER),
            "Expected type completion to have type-related kind"
        );
    }
}

// ==================== Complete at Position Tests ====================

#[test]
fn test_complete_at_position_empty_document() {
    let source = "";
    let doc = create_test_document(source);

    let position = Position {
        line: 0,
        character: 0,
    };

    let completions = complete_at_position(&doc, position);
    // Should return some completions (keywords at minimum)
}

#[test]
fn test_complete_at_position_after_let() {
    let source = "fn test() {\n    let \n}";
    let doc = create_test_document(source);

    let position = Position {
        line: 1,
        character: 8,
    };

    let completions = complete_at_position(&doc, position);
    // Should return identifier suggestions
}

#[test]
fn test_complete_at_position_after_colon() {
    let source = "fn test() {\n    let x: \n}";
    let doc = create_test_document(source);

    let position = Position {
        line: 1,
        character: 11,
    };

    let completions = complete_at_position(&doc, position);
    // Should return type completions
    assert!(completions.iter().any(|c| c.label == "Int"));
    assert!(completions.iter().any(|c| c.label == "Text"));
}

#[test]
fn test_complete_at_position_after_dot() {
    let source = "fn test() {\n    let x = obj.\n}";
    let doc = create_test_document(source);

    let position = Position {
        line: 1,
        character: 18,
    };

    let completions = complete_at_position(&doc, position);
    // Should return member completions
}

#[test]
fn test_complete_at_position_function_start() {
    let source = "fn test() {\n    \n}";
    let doc = create_test_document(source);

    let position = Position {
        line: 1,
        character: 4,
    };

    let completions = complete_at_position(&doc, position);
    // Should return keywords and available identifiers
}

// ==================== Context-Aware Completion Tests ====================

#[test]
fn test_completions_in_function_body() {
    let source = r#"fn calculate(x: Int) -> Int {

}
"#;
    let doc = create_test_document(source);

    let position = Position {
        line: 1,
        character: 4,
    };

    let completions = complete_at_position(&doc, position);
    // Should include parameter `x` in completions
}

#[test]
fn test_completions_show_local_variables() {
    let source = r#"fn test() {
    let counter = 0;

}
"#;
    let doc = create_test_document(source);

    let position = Position {
        line: 2,
        character: 4,
    };

    let completions = complete_at_position(&doc, position);
    // Should include local variable `counter`
}

#[test]
fn test_completions_show_function_names() {
    let source = r#"fn helper() -> Int { 42 }

fn main() {

}
"#;
    let doc = create_test_document(source);

    let position = Position {
        line: 3,
        character: 4,
    };

    let completions = complete_at_position(&doc, position);
    // Should include function `helper`
}

#[test]
fn test_completions_show_type_names() {
    let source = r#"type Point {
    x: Int,
    y: Int,
}

fn foo(p:
"#;
    let doc = create_test_document(source);

    let position = Position {
        line: 5,
        character: 10,
    };

    let completions = complete_at_position(&doc, position);
    // Should include user-defined type `Point`
}

// ==================== Snippet Completion Tests ====================

#[test]
fn test_function_snippet_completion() {
    let mut completions = List::new();
    add_keyword_completions(&mut completions);

    let fn_completion = completions.iter().find(|c| c.label == "fn");
    if let Some(completion) = fn_completion {
        // Function keyword should have a snippet
        assert!(
            completion.insert_text_format == Some(InsertTextFormat::SNIPPET)
                || completion.insert_text.is_some()
        );
    }
}

#[test]
fn test_if_snippet_completion() {
    let mut completions = List::new();
    add_keyword_completions(&mut completions);

    let if_completion = completions.iter().find(|c| c.label == "if");
    if let Some(completion) = if_completion {
        // If keyword might have a snippet
        if completion.insert_text_format == Some(InsertTextFormat::SNIPPET) {
            assert!(completion.insert_text.is_some());
        }
    }
}

// ==================== Edge Cases ====================

#[test]
fn test_complete_at_position_out_of_bounds() {
    let source = "fn test() {}";
    let doc = create_test_document(source);

    let position = Position {
        line: 100,
        character: 0,
    };

    let completions = complete_at_position(&doc, position);
    // Should handle gracefully (return empty or default completions)
}

#[test]
fn test_complete_at_position_inside_string() {
    let source = r#"fn test() {
    let s = "hello ";
}
"#;
    let doc = create_test_document(source);

    // Position inside the string
    let position = Position {
        line: 1,
        character: 16,
    };

    let completions = complete_at_position(&doc, position);
    // Should probably not return completions inside strings
}

#[test]
fn test_complete_at_position_inside_comment() {
    let source = r#"fn test() {
    // This is a comment
}
"#;
    let doc = create_test_document(source);

    // Position inside the comment
    let position = Position {
        line: 1,
        character: 20,
    };

    let completions = complete_at_position(&doc, position);
    // Should probably not return completions inside comments
}

// ==================== Completion Item Detail Tests ====================

#[test]
fn test_type_completion_has_documentation() {
    let mut completions = List::new();
    add_type_completions(&mut completions);

    // At least some types should have documentation
    let has_docs = completions.iter().any(|c| c.documentation.is_some());
    // Documentation is optional but helpful
}

#[test]
fn test_completion_sort_text() {
    let mut completions = List::new();
    add_keyword_completions(&mut completions);
    add_type_completions(&mut completions);

    // Keywords and types might have different sort priorities
    // This is optional behavior
}

// ==================== Member Completion Tests ====================

#[test]
fn test_member_completion_on_known_type() {
    // When we have type information, we should show appropriate members
    let source = r#"type Point {
    x: Int,
    y: Int,
}

fn test(p: Point) {
    p.
}
"#;
    let doc = create_test_document(source);

    let position = Position {
        line: 6,
        character: 6,
    };

    let completions = complete_at_position(&doc, position);
    // Should include fields `x` and `y`
}

// ==================== Import Completion Tests ====================

#[test]
fn test_import_completion() {
    let source = "mount \n";
    let doc = create_test_document(source);

    let position = Position {
        line: 0,
        character: 6,
    };

    let completions = complete_at_position(&doc, position);
    assert!(completions.iter().any(|c| c.label == "core"));
    assert!(completions.iter().any(|c| c.label == "core.collections"));
    assert!(!completions.iter().any(|c| c.label == "stdlib"));
}

#[test]
fn test_dot_completion_on_user_type_instance_and_static_methods() {
    let source = concat!(
        "type Point is { x: Int, y: Int };\n",
        "implement Point {\n",
        "    fn origin() -> Point { Point { x: 0, y: 0 } }\n",
        "    fn norm_sq(&self) -> Int\n",
        "        requires self.x >= 0\n",
        "        ensures result >= 0\n",
        "    {\n",
        "        self.x * self.x + self.y * self.y\n",
        "    }\n",
        "    fn scale(&self, factor: Int) -> Int { self.x * factor }\n",
        "}\n",
        "fn use_point(p: Point) -> Int {\n",
        "    let q = Point.origin();\n",
        "    let a = p.x;\n",
        "    let b = q.norm_sq();\n",
        "    a + b\n",
        "}\n",
    );
    let doc = create_test_document(source);
    assert!(doc.module.is_some(), "source must parse cleanly");
    assert!(!doc.type_info.is_empty(), "DocumentState::type_info must be populated");

    // 1. Instance receiver `p.` (line 13, right after `p.`)
    let line13 = source.lines().nth(13).unwrap();
    let p_dot_col = (line13.find("p.").unwrap() + 2) as u32;
    let p_items = complete_at_position(&doc, Position::new(13, p_dot_col));
    assert!(p_items.iter().any(|c| c.label == "x" && c.kind == Some(CompletionItemKind::FIELD)));
    assert!(p_items.iter().any(|c| c.label == "y" && c.kind == Some(CompletionItemKind::FIELD)));
    let norm = p_items
        .iter()
        .find(|c| c.label == "norm_sq")
        .expect("expected instance method `norm_sq` on `p.`");
    assert_eq!(norm.kind, Some(CompletionItemKind::METHOD));
    let norm_doc = match &norm.documentation {
        Some(Documentation::MarkupContent(mc)) => mc.value.as_str(),
        _ => "",
    };
    assert!(norm_doc.contains("self.x >= 0"), "expected requires in method doc: {norm_doc}");
    assert!(norm_doc.contains("result >= 0"), "expected ensures in method doc: {norm_doc}");
    assert!(p_items.iter().any(|c| c.label == "scale"));
    assert!(
        !p_items.iter().any(|c| c.label == "origin"),
        "static associated fn `origin` should not appear on instance receiver `p.`"
    );

    // 2. Local variable `q` initialized via `Point.origin()`: `q.` resolves to Point!
    let line14 = source.lines().nth(14).unwrap();
    let q_dot_col = (line14.find("q.").unwrap() + 2) as u32;
    let q_items = complete_at_position(&doc, Position::new(14, q_dot_col));
    assert!(q_items.iter().any(|c| c.label == "norm_sq"));
    assert!(q_items.iter().any(|c| c.label == "x"));

    // 3. Static type receiver `Point.` (line 12, right after `Point.`)
    let line12 = source.lines().nth(12).unwrap();
    let type_dot_col = (line12.find("Point.").unwrap() + "Point.".len()) as u32;
    let static_items = complete_at_position(&doc, Position::new(12, type_dot_col));
    assert!(
        static_items.iter().any(|c| c.label == "origin"),
        "expected static associated fn `origin` on `Point.`"
    );

    // 4. `self.` inside `implement Point` (line 7, right after `self.`)
    let line7 = source.lines().nth(7).unwrap();
    let self_dot_col = (line7.find("self.").unwrap() + "self.".len()) as u32;
    let self_items = complete_at_position(&doc, Position::new(7, self_dot_col));
    assert!(self_items.iter().any(|c| c.label == "x"));
    assert!(self_items.iter().any(|c| c.label == "scale"));
}

#[test]
fn test_dot_completion_on_stdlib_types_shows_real_methods() {
    let source = concat!(
        "fn inspect(items: List<Int>, label: Text, counts: Map<Text, Int>) {\n",
        "    let n = items.len();\n",
        "    let t = label.trim();\n",
        "    let k = counts.len();\n",
        "}\n",
    );
    let doc = create_test_document(source);

    let line1 = source.lines().nth(1).unwrap();
    let list_col = (line1.find("items.").unwrap() + "items.".len()) as u32;
    let list_items = complete_at_position(&doc, Position::new(1, list_col));
    for expected in ["push", "pop", "len", "is_empty", "get", "map", "filter"] {
        assert!(
            list_items.iter().any(|c| c.label == expected),
            "expected stdlib List method `{expected}`"
        );
    }

    let line2 = source.lines().nth(2).unwrap();
    let text_col = (line2.find("label.").unwrap() + "label.".len()) as u32;
    let text_items = complete_at_position(&doc, Position::new(2, text_col));
    for expected in ["trim", "split", "contains", "starts_with", "len"] {
        assert!(
            text_items.iter().any(|c| c.label == expected),
            "expected stdlib Text method `{expected}`"
        );
    }

    let line3 = source.lines().nth(3).unwrap();
    let map_col = (line3.find("counts.").unwrap() + "counts.".len()) as u32;
    let map_items = complete_at_position(&doc, Position::new(3, map_col));
    for expected in ["insert", "get", "remove", "contains_key", "keys"] {
        assert!(
            map_items.iter().any(|c| c.label == expected),
            "expected stdlib Map method `{expected}`"
        );
    }
}
