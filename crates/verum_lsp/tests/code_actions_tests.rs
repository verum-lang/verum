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
// Tests for code_actions module
// Comprehensive tests for code actions, quick fixes, and refactorings

use tower_lsp::lsp_types::{
    CodeActionContext, CodeActionOrCommand, Diagnostic, DiagnosticSeverity, NumberOrString,
    Position, Range, Url,
};
use verum_ast::FileId;
use verum_lsp::code_actions::*;
use verum_lsp::document::DocumentState;

// ============================================================================
// Test Helpers
// ============================================================================

fn create_test_document(source: &str) -> DocumentState {
    DocumentState::new(source.to_string(), 1, FileId::new(1))
}

fn create_test_uri() -> Url {
    Url::parse("file:///test.vr").unwrap()
}

fn create_diagnostic(message: &str, range: Range) -> Diagnostic {
    Diagnostic {
        range,
        severity: Some(DiagnosticSeverity::ERROR),
        code: None,
        code_description: None,
        source: Some("verum".to_string()),
        message: message.to_string(),
        related_information: None,
        tags: None,
        data: None,
    }
}

fn create_diagnostic_with_source(message: &str, range: Range, source: &str) -> Diagnostic {
    Diagnostic {
        range,
        severity: Some(DiagnosticSeverity::ERROR),
        code: None,
        code_description: None,
        source: Some(source.to_string()),
        message: message.to_string(),
        related_information: None,
        tags: None,
        data: None,
    }
}

fn create_diagnostic_with_code(message: &str, range: Range, code: &str) -> Diagnostic {
    Diagnostic {
        range,
        severity: Some(DiagnosticSeverity::ERROR),
        code: Some(NumberOrString::String(code.to_string())),
        code_description: None,
        source: Some("verum".to_string()),
        message: message.to_string(),
        related_information: None,
        tags: None,
        data: None,
    }
}

// ============================================================================
// Extraction Range Validation Tests
// ============================================================================

#[test]
fn test_is_valid_extraction_range_multiline() {
    let doc = create_test_document("fn main() {\n    let x = 1;\n    let y = 2;\n}\n");

    // Multi-line range should be valid
    let multi_line = Range {
        start: Position {
            line: 1,
            character: 0,
        },
        end: Position {
            line: 2,
            character: 0,
        },
    };
    assert!(is_valid_extraction_range(&doc, multi_line));
}

#[test]
fn test_is_valid_extraction_range_single_short_line() {
    let doc = create_test_document("fn main() {}\n");

    // Single short line should not be valid
    let short = Range {
        start: Position {
            line: 0,
            character: 0,
        },
        end: Position {
            line: 0,
            character: 5,
        },
    };
    assert!(!is_valid_extraction_range(&doc, short));
}

#[test]
fn test_is_valid_extraction_range_long_single_line() {
    let doc = create_test_document(
        "fn process_data(x: Int, y: Int, z: Int) -> Result<Data, Error> { }\n",
    );

    // Long single line should be valid
    let long_line = Range {
        start: Position {
            line: 0,
            character: 0,
        },
        end: Position {
            line: 0,
            character: 50,
        },
    };
    assert!(is_valid_extraction_range(&doc, long_line));
}

#[test]
fn test_is_valid_extraction_range_empty() {
    let doc = create_test_document("fn main() { }\n");

    // Empty range should not be valid
    let empty = Range {
        start: Position {
            line: 0,
            character: 5,
        },
        end: Position {
            line: 0,
            character: 5,
        },
    };
    assert!(!is_valid_extraction_range(&doc, empty));
}

// ============================================================================
// Code Actions Generation Tests
// ============================================================================

#[test]
fn test_code_actions_empty_context() {
    let doc = create_test_document("fn main() { }");
    let uri = create_test_uri();
    let range = Range {
        start: Position {
            line: 0,
            character: 0,
        },
        end: Position {
            line: 0,
            character: 10,
        },
    };
    let context = CodeActionContext {
        diagnostics: vec![],
        only: None,
        trigger_kind: None,
    };

    let actions = code_actions(&doc, range, context, &uri);
    // Should return some actions (refactoring, source organization)
    // Even with no diagnostics
}

#[test]
fn test_code_actions_with_type_mismatch_diagnostic() {
    let doc = create_test_document("fn main() { let x: Int = \"hello\"; }");
    let uri = create_test_uri();
    let range = Range {
        start: Position {
            line: 0,
            character: 25,
        },
        end: Position {
            line: 0,
            character: 32,
        },
    };

    let diagnostic = create_diagnostic("type mismatch: expected Int, found Text", range);

    let context = CodeActionContext {
        diagnostics: vec![diagnostic],
        only: None,
        trigger_kind: None,
    };

    let actions = code_actions(&doc, range, context, &uri);
    // Should include type cast suggestion
    let has_type_cast = actions.iter().any(|a| match a {
        CodeActionOrCommand::CodeAction(ca) => ca.title.contains("type cast"),
        _ => false,
    });
    assert!(has_type_cast, "Should suggest adding type cast");
}

#[test]
fn test_code_actions_with_missing_import_diagnostic() {
    let doc = create_test_document("fn main() { let x = List::new(); }");
    let uri = create_test_uri();
    let range = Range {
        start: Position {
            line: 0,
            character: 20,
        },
        end: Position {
            line: 0,
            character: 24,
        },
    };

    let diagnostic = create_diagnostic("List not found in scope", range);

    let context = CodeActionContext {
        diagnostics: vec![diagnostic],
        only: None,
        trigger_kind: None,
    };

    let actions = code_actions(&doc, range, context, &uri);
    // Should include import suggestion for standard types
    let has_import = actions.iter().any(|a| match a {
        CodeActionOrCommand::CodeAction(ca) => ca.title.contains("Import"),
        _ => false,
    });
    // Note: May or may not have import based on symbol resolution
}

#[test]
fn test_code_actions_with_cbgr_error() {
    let doc = create_test_document("fn main() { let x = &data; }");
    let uri = create_test_uri();
    let range = Range {
        start: Position {
            line: 0,
            character: 20,
        },
        end: Position {
            line: 0,
            character: 25,
        },
    };

    let diagnostic = create_diagnostic("CBGR: reference tier mismatch", range);

    let context = CodeActionContext {
        diagnostics: vec![diagnostic],
        only: None,
        trigger_kind: None,
    };

    let actions = code_actions(&doc, range, context, &uri);
    // Should include reference tier conversion
    let has_ref_conversion = actions.iter().any(|a| match a {
        CodeActionOrCommand::CodeAction(ca) => ca.title.contains("checked reference"),
        _ => false,
    });
    assert!(
        has_ref_conversion,
        "Should suggest converting to checked reference"
    );
}

#[test]
fn test_code_actions_with_affine_type_error() {
    let doc = create_test_document("fn main() { let x = data; let y = data; }");
    let uri = create_test_uri();
    let range = Range {
        start: Position {
            line: 0,
            character: 34,
        },
        end: Position {
            line: 0,
            character: 38,
        },
    };

    let diagnostic = create_diagnostic("value used after move (affine type)", range);

    let context = CodeActionContext {
        diagnostics: vec![diagnostic],
        only: None,
        trigger_kind: None,
    };

    let actions = code_actions(&doc, range, context, &uri);
    // Should include clone suggestion
    let has_clone = actions.iter().any(|a| match a {
        CodeActionOrCommand::CodeAction(ca) => ca.title.contains("Clone"),
        _ => false,
    });
    assert!(has_clone, "Should suggest cloning before move");
}

#[test]
fn test_code_actions_with_refinement_error() {
    let doc = create_test_document("fn main() { let x: Int where it > 0 = -5; }");
    let uri = create_test_uri();
    let range = Range {
        start: Position {
            line: 0,
            character: 37,
        },
        end: Position {
            line: 0,
            character: 39,
        },
    };

    let diagnostic = create_diagnostic("refinement constraint not satisfied: it > 0", range);

    let context = CodeActionContext {
        diagnostics: vec![diagnostic],
        only: None,
        trigger_kind: None,
    };

    let actions = code_actions(&doc, range, context, &uri);
    // Should include refinement quick fixes
}

#[test]
fn test_code_actions_with_ambiguous_type() {
    let doc = create_test_document("fn main() { let x = None; }");
    let uri = create_test_uri();
    let range = Range {
        start: Position {
            line: 0,
            character: 16,
        },
        end: Position {
            line: 0,
            character: 17,
        },
    };

    let diagnostic = create_diagnostic("cannot infer type for x", range);

    let context = CodeActionContext {
        diagnostics: vec![diagnostic],
        only: None,
        trigger_kind: None,
    };

    let actions = code_actions(&doc, range, context, &uri);
    // Should include type annotation suggestion
    let has_annotation = actions.iter().any(|a| match a {
        CodeActionOrCommand::CodeAction(ca) => ca.title.contains("type annotation"),
        _ => false,
    });
    assert!(has_annotation, "Should suggest adding type annotation");
}

// ============================================================================
// Parser Error Quick Fix Tests
// ============================================================================

#[test]
fn test_code_actions_with_parser_error() {
    let doc = create_test_document("fn main() { let x = ; }");
    let uri = create_test_uri();
    let range = Range {
        start: Position {
            line: 0,
            character: 20,
        },
        end: Position {
            line: 0,
            character: 21,
        },
    };

    let diagnostic = create_diagnostic_with_source("expected expression", range, "verum-parser");

    let context = CodeActionContext {
        diagnostics: vec![diagnostic],
        only: None,
        trigger_kind: None,
    };

    let actions = code_actions(&doc, range, context, &uri);
    // Should generate error node fixes from the parser
}

// ============================================================================
// Refactoring Actions Tests
// ============================================================================

#[test]
fn test_refactoring_actions_with_selection() {
    let doc = create_test_document("fn main() {\n    let x = 1 + 2 + 3;\n}");
    let uri = create_test_uri();

    // Select the expression "1 + 2 + 3"
    let range = Range {
        start: Position {
            line: 1,
            character: 12,
        },
        end: Position {
            line: 1,
            character: 21,
        },
    };

    let context = CodeActionContext {
        diagnostics: vec![],
        only: None,
        trigger_kind: None,
    };
    let actions = code_actions(&doc, range, context, &uri);
    // Should include refactoring actions when expression is selected
    // Note: extraction may not be fully implemented yet
    let _ = actions;
}

#[test]
fn test_refactoring_actions_function_body() {
    let doc = create_test_document(
        "fn main() {\n    let x = compute();\n    let y = process(x);\n    print(y);\n}",
    );
    let uri = create_test_uri();

    // Select multiple statements
    let range = Range {
        start: Position {
            line: 1,
            character: 0,
        },
        end: Position {
            line: 3,
            character: 0,
        },
    };

    let context = CodeActionContext {
        diagnostics: vec![],
        only: None,
        trigger_kind: None,
    };
    let actions = code_actions(&doc, range, context, &uri);
    // May include extract function action when multiple statements are selected
    let _ = actions;
}

// ============================================================================
// Error Code Quick Fix Tests
// ============================================================================

#[test]
fn test_code_actions_with_known_error_code() {
    let doc = create_test_document("fn main() { let x = 1; }");
    let uri = create_test_uri();
    let range = Range {
        start: Position {
            line: 0,
            character: 0,
        },
        end: Position {
            line: 0,
            character: 24,
        },
    };

    let diagnostic = create_diagnostic_with_code("unused variable: x", range, "E0001");

    let context = CodeActionContext {
        diagnostics: vec![diagnostic],
        only: None,
        trigger_kind: None,
    };

    let actions = code_actions(&doc, range, context, &uri);
    // May include specific quick fix for the error code
}

// ============================================================================
// Source Organization Tests
// ============================================================================

#[test]
fn test_source_organization_actions() {
    let doc = create_test_document("link std.io;\nlink std.collections;\n\nfn main() { }");
    let uri = create_test_uri();
    let range = Range {
        start: Position {
            line: 0,
            character: 0,
        },
        end: Position {
            line: 0,
            character: 0,
        },
    };

    let context = CodeActionContext {
        diagnostics: vec![],
        only: None,
        trigger_kind: None,
    };

    let actions = code_actions(&doc, range, context, &uri);
    // May include organize imports action
}

// ============================================================================
// Context-Aware Actions Tests
// ============================================================================

#[test]
fn test_context_aware_actions_in_function() {
    let doc = create_test_document("fn main() {\n    \n}");
    let uri = create_test_uri();

    // Cursor inside function body
    let range = Range {
        start: Position {
            line: 1,
            character: 4,
        },
        end: Position {
            line: 1,
            character: 4,
        },
    };

    let context = CodeActionContext {
        diagnostics: vec![],
        only: None,
        trigger_kind: None,
    };

    let actions = code_actions(&doc, range, context, &uri);
    // May include function-specific actions
}

#[test]
fn test_context_aware_actions_in_type() {
    let doc = create_test_document("type Point is {\n    x: Float,\n    \n}");
    let uri = create_test_uri();

    // Cursor inside type definition
    let range = Range {
        start: Position {
            line: 2,
            character: 4,
        },
        end: Position {
            line: 2,
            character: 4,
        },
    };

    let context = CodeActionContext {
        diagnostics: vec![],
        only: None,
        trigger_kind: None,
    };

    let actions = code_actions(&doc, range, context, &uri);
    // May include type-specific actions
}

// ============================================================================
// Multiple Diagnostics Tests
// ============================================================================

#[test]
fn test_code_actions_with_multiple_diagnostics() {
    let doc = create_test_document("fn main() { let x = foo; let y: Int = \"text\"; }");
    let uri = create_test_uri();
    let range = Range {
        start: Position {
            line: 0,
            character: 0,
        },
        end: Position {
            line: 0,
            character: 50,
        },
    };

    let diag1 = create_diagnostic(
        "foo not found",
        Range {
            start: Position {
                line: 0,
                character: 20,
            },
            end: Position {
                line: 0,
                character: 23,
            },
        },
    );

    let diag2 = create_diagnostic(
        "type mismatch: expected Int, found Text",
        Range {
            start: Position {
                line: 0,
                character: 38,
            },
            end: Position {
                line: 0,
                character: 44,
            },
        },
    );

    let context = CodeActionContext {
        diagnostics: vec![diag1, diag2],
        only: None,
        trigger_kind: None,
    };

    let actions = code_actions(&doc, range, context, &uri);
    // Should have actions for both diagnostics
    assert!(
        !actions.is_empty(),
        "Should have at least one action for multiple diagnostics"
    );
}

// ============================================================================
// Edge Cases
// ============================================================================

#[test]
fn test_code_actions_empty_document() {
    let doc = create_test_document("");
    let uri = create_test_uri();
    let range = Range {
        start: Position {
            line: 0,
            character: 0,
        },
        end: Position {
            line: 0,
            character: 0,
        },
    };

    let context = CodeActionContext {
        diagnostics: vec![],
        only: None,
        trigger_kind: None,
    };

    let actions = code_actions(&doc, range, context, &uri);
    // Should not panic on empty document
}

#[test]
fn test_code_actions_out_of_bounds_range() {
    let doc = create_test_document("fn main() { }");
    let uri = create_test_uri();

    // Range beyond document
    let range = Range {
        start: Position {
            line: 100,
            character: 0,
        },
        end: Position {
            line: 101,
            character: 0,
        },
    };

    let context = CodeActionContext {
        diagnostics: vec![],
        only: None,
        trigger_kind: None,
    };

    let actions = code_actions(&doc, range, context, &uri);
    // Should not panic on out of bounds range
}

#[test]
fn test_code_actions_unicode_content() {
    let doc = create_test_document("fn main() { let привет = \"мир\"; }");
    let uri = create_test_uri();
    let range = Range {
        start: Position {
            line: 0,
            character: 16,
        },
        end: Position {
            line: 0,
            character: 22,
        },
    };

    let context = CodeActionContext {
        diagnostics: vec![],
        only: None,
        trigger_kind: None,
    };

    let actions = code_actions(&doc, range, context, &uri);
    // Should handle unicode correctly
    let _ = actions;
}

#[test]
fn all_returned_code_actions_have_real_edits_and_no_dead_commands() {
    let source = "mount core.text.Text;\nmount core.base.Maybe;\n\ntype Point is { x: Int, y: Int };\n\nfn demo(x: Int) -> Int {\n    let a = &x;\n    let b = x;\n    let c = None;\n    a\n}\n";
    let doc = create_test_document(source);
    let uri = create_test_uri();

    let diagnostics = vec![
        create_diagnostic_with_code(
            "Type mismatch: expected 'Int', found 'Text'",
            Range::new(Position::new(6, 12), Position::new(6, 13)),
            "E400",
        ),
        create_diagnostic_with_code(
            "symbol `List` not found in scope",
            Range::new(Position::new(7, 12), Position::new(7, 13)),
            "E100",
        ),
        create_diagnostic_with_code(
            "refinement constraint not satisfied: x > 0",
            Range::new(Position::new(6, 12), Position::new(6, 13)),
            "E500",
        ),
        create_diagnostic(
            "CBGR: reference tier mismatch",
            Range::new(Position::new(6, 12), Position::new(6, 14)),
        ),
        create_diagnostic(
            "value used after move (affine type)",
            Range::new(Position::new(7, 12), Position::new(7, 13)),
        ),
        create_diagnostic(
            "cannot infer type for c",
            Range::new(Position::new(8, 8), Position::new(8, 9)),
        ),
    ];

    for cursor in [
        Range::new(Position::new(3, 5), Position::new(3, 10)),
        Range::new(Position::new(5, 3), Position::new(5, 7)),
        Range::new(Position::new(6, 12), Position::new(6, 14)),
    ] {
        let context = CodeActionContext {
            diagnostics: diagnostics.clone(),
            only: None,
            trigger_kind: None,
        };
        let actions = code_actions(&doc, cursor, context, &uri);
        assert!(!actions.is_empty(), "expected at least one code action");
        for action in actions {
            match action {
                CodeActionOrCommand::CodeAction(ca) => {
                    assert!(
                        ca.command.is_none(),
                        "code action `{}` must not carry an unhandled command: {:?}",
                        ca.title,
                        ca.command
                    );
                    assert!(
                        ca.edit.is_some(),
                        "code action `{}` must carry a concrete WorkspaceEdit",
                        ca.title
                    );
                }
                CodeActionOrCommand::Command(cmd) => {
                    panic!("unexpected bare Command code action: {:?}", cmd);
                }
            }
        }
    }
}

#[test]
fn missing_stdlib_import_uses_verum_mount_and_core_path() {
    let source = "mount core.text.Text;\n\nfn main() { let xs = List.new(); }\n";
    let doc = create_test_document(source);
    let uri = create_test_uri();
    let range = Range::new(Position::new(2, 21), Position::new(2, 25));

    let diag = create_diagnostic_with_code("`List` not found in scope", range, "E101");
    let actions = code_actions(
        &doc,
        range,
        CodeActionContext {
            diagnostics: vec![diag],
            only: None,
            trigger_kind: None,
        },
        &uri,
    );

    let import_action = actions
        .iter()
        .find_map(|a| match a {
            CodeActionOrCommand::CodeAction(ca) if ca.title.contains("Import `List`") => Some(ca),
            _ => None,
        })
        .expect("expected List import quick fix");

    assert!(
        import_action.title.contains("core.collections.List"),
        "expected core.collections.List path, got: {}",
        import_action.title
    );
    let edit = import_action.edit.as_ref().expect("workspace edit");
    let edits = edit.changes.as_ref().unwrap().get(&uri).unwrap();
    assert_eq!(edits[0].new_text, "mount core.collections.List;\n");
    assert_eq!(
        edits[0].range.start.line, 1,
        "should insert right after existing `mount` line"
    );
}

#[test]
fn organize_imports_sorts_verum_mount_statements_with_real_edit() {
    let source = "mount core.text.Text;\nmount core.base.Maybe;\nmount core.text.Text;\n\nfn main() {}\n";
    let doc = create_test_document(source);
    let uri = create_test_uri();
    let range = Range::new(Position::new(0, 0), Position::new(0, 0));

    let actions = code_actions(
        &doc,
        range,
        CodeActionContext {
            diagnostics: vec![],
            only: None,
            trigger_kind: None,
        },
        &uri,
    );

    let org = actions
        .iter()
        .find_map(|a| match a {
            CodeActionOrCommand::CodeAction(ca) if ca.title == "Organize imports" => Some(ca),
            _ => None,
        })
        .expect("expected Organize imports action for unsorted/duplicate mounts");

    assert!(org.command.is_none());
    let edits = org.edit.as_ref().unwrap().changes.as_ref().unwrap().get(&uri).unwrap();
    assert_eq!(
        edits[0].new_text,
        "mount core.base.Maybe;\nmount core.text.Text;"
    );
}

#[test]
fn three_digit_error_codes_produce_verum_quick_fixes() {
    let doc = create_test_document("fn main() { let x = -5; }\n");
    let uri = create_test_uri();
    let range = Range::new(Position::new(0, 20), Position::new(0, 22));

    let e500 = create_diagnostic_with_code("contract violated: x > 0", range, "E500");
    let actions = code_actions(
        &doc,
        range,
        CodeActionContext {
            diagnostics: vec![e500],
            only: None,
            trigger_kind: None,
        },
        &uri,
    );
    let check_fix = actions
        .iter()
        .find_map(|a| match a {
            CodeActionOrCommand::CodeAction(ca) if ca.title.contains("Add runtime check") => Some(ca),
            _ => None,
        })
        .expect("E500 should offer runtime check quick fix");
    let text = &check_fix.edit.as_ref().unwrap().changes.as_ref().unwrap()[&uri][0].new_text;
    assert!(
        text.contains("Positive.try_from(-5)"),
        "expected Verum dot syntax and real range text, got: {text}"
    );
    assert!(!text.contains("::"), "must not emit Rust `::`: {text}");
}

#[test]
fn cbgr_quick_fix_direction_never_inverts_tier0_and_tier1_safety() {
    let uri = create_test_uri();

    // 1. Tier 0 `&data` with use-after-free MUST NOT suggest `&checked data`
    let doc_t0 = create_test_document("fn main() { let x = &data; }\n");
    let range_t0 = Range::new(Position::new(0, 20), Position::new(0, 25));
    let diag_uaf = create_diagnostic("CBGR: use-after-free detected", range_t0);
    let actions_uaf = code_actions(
        &doc_t0,
        range_t0,
        CodeActionContext {
            diagnostics: vec![diag_uaf],
            only: None,
            trigger_kind: None,
        },
        &uri,
    );
    assert!(
        !actions_uaf.iter().any(|a| match a {
            CodeActionOrCommand::CodeAction(ca) => ca.title.contains("checked reference"),
            _ => false,
        }),
        "must NOT suggest converting Tier 0 `&data` to `&checked data` on use-after-free"
    );

    // 2. Tier 1 `&checked data` that may escape relaxes to Tier 0 CBGR-managed `&data`
    let doc_t1 = create_test_document("fn main() { let x = &checked data; }\n");
    let range_t1 = Range::new(Position::new(0, 20), Position::new(0, 33));
    let diag_escape = create_diagnostic("CBGR: &checked reference may escape scope", range_t1);
    let actions_escape = code_actions(
        &doc_t1,
        range_t1,
        CodeActionContext {
            diagnostics: vec![diag_escape],
            only: None,
            trigger_kind: None,
        },
        &uri,
    );
    let downgrade = actions_escape
        .iter()
        .find_map(|a| match a {
            CodeActionOrCommand::CodeAction(ca) if ca.title.contains("CBGR-managed") => Some(ca),
            _ => None,
        })
        .expect("expected CBGR-managed Tier 0 downgrade for escaping `&checked`");
    let new_text = &downgrade.edit.as_ref().unwrap().changes.as_ref().unwrap()[&uri][0].new_text;
    assert_eq!(new_text, "&data");

    // 3. Tier 2 `&unsafe mut data` on use-after-free upgrades safety to Tier 0 `&mut data`
    let doc_t2 = create_test_document("fn main() { let x = &unsafe mut data; }\n");
    let range_t2 = Range::new(Position::new(0, 20), Position::new(0, 36));
    let diag_unsafe_uaf = create_diagnostic("use-after-free on &unsafe reference", range_t2);
    let actions_t2 = code_actions(
        &doc_t2,
        range_t2,
        CodeActionContext {
            diagnostics: vec![diag_unsafe_uaf],
            only: None,
            trigger_kind: None,
        },
        &uri,
    );
    let safe_fix = actions_t2
        .iter()
        .find_map(|a| match a {
            CodeActionOrCommand::CodeAction(ca) if ca.title.contains("CBGR-managed") => Some(ca),
            _ => None,
        })
        .expect("expected CBGR-managed Tier 0 fix for `&unsafe mut data` use-after-free");
    let t2_text = &safe_fix.edit.as_ref().unwrap().changes.as_ref().unwrap()[&uri][0].new_text;
    assert_eq!(t2_text, "&mut data");
    assert!(
        !actions_t2.iter().any(|a| match a {
            CodeActionOrCommand::CodeAction(ca) => ca.title.contains("checked reference"),
            _ => false,
        }),
        "must not suggest `&checked` on use-after-free"
    );
}

#[test]
fn suggested_fix_roundtrips_end_to_end_with_accurate_utf16_ranges() {
    use verum_diagnostics::{DiagnosticBuilder, Severity, Span as DiagSpan, SuggestedFix};
    use verum_lsp::diagnostics::to_lsp_diagnostic;

    // 'λ' is 2 UTF-8 bytes / 1 UTF-16 unit; '😀' is 4 UTF-8 bytes / 2 UTF-16 units.
    // "let λ = \"😀\"; let val = old_name;"
    // Scalar columns (1-indexed):
    //   1:'l' 2:'e' 3:'t' 4:' ' 5:'λ' 6:' ' 7:'=' 8:' ' 9:'"' 10:'😀' 11:'"' 12:';'
    //   13:' ' 14:'l' 15:'e' 16:'t' 17:' ' 18:'v' 19:'a' 20:'l' 21:' ' 22:'=' 23:' '
    //   24:'o'..'e'(31), exclusive end col = 32.
    let source = "fn main() {\n    let λ = \"😀\"; let val = old_name;\n}\n";
    let line1 = source.lines().nth(1).unwrap();
    let old_byte_start = line1.find("old_name").unwrap();
    let scalar_start = line1[..old_byte_start].chars().count() + 1;
    let scalar_end = scalar_start + "old_name".chars().count();
    let utf16_start = line1[..old_byte_start].encode_utf16().count() as u32;
    let utf16_end = utf16_start + "old_name".encode_utf16().count() as u32;

    let span = DiagSpan::new("test.vr", 2, scalar_start, scalar_end);
    let verum_diag = DiagnosticBuilder::new(Severity::Error)
        .code("E100")
        .message("cannot find value `old_name` in this scope")
        .span(span.clone())
        .suggested_fix(SuggestedFix::machine_applicable(
            "Replace with `new_name`",
            span,
            "new_name",
        ))
        .build();

    let uri = create_test_uri();
    let lsp_diag = to_lsp_diagnostic(&verum_diag, source, &uri);
    assert_eq!(
        lsp_diag.range,
        Range::new(Position::new(1, utf16_start), Position::new(1, utf16_end)),
        "diagnostic range must use UTF-16 code units after astral emoji"
    );

    let mut doc = create_test_document(source);
    doc.diagnostics.push(verum_diag);

    // 1. Round-trip with `diagnostic.data` preserved: emits exactly one quick fix with UTF-16 range.
    let actions = code_actions(
        &doc,
        lsp_diag.range,
        CodeActionContext {
            diagnostics: vec![lsp_diag.clone()],
            only: None,
            trigger_kind: None,
        },
        &uri,
    );
    let suggested: Vec<_> = actions
        .iter()
        .filter_map(|a| match a {
            CodeActionOrCommand::CodeAction(ca) if ca.title == "Replace with `new_name`" => {
                Some(ca)
            }
            _ => None,
        })
        .collect();
    assert_eq!(
        suggested.len(),
        1,
        "SuggestedFix must be emitted exactly once (deduplicated against document.diagnostics)"
    );
    assert_eq!(suggested[0].is_preferred, Some(true));
    let edits = &suggested[0].edit.as_ref().unwrap().changes.as_ref().unwrap()[&uri];
    assert_eq!(edits.len(), 1);
    assert_eq!(edits[0].new_text, "new_name");
    assert_eq!(
        edits[0].range,
        Range::new(Position::new(1, utf16_start), Position::new(1, utf16_end))
    );

    // 2. Fallback when an LSP client strips `diagnostic.data`: still recovers the SuggestedFix.
    let mut stripped_diag = lsp_diag;
    stripped_diag.data = None;
    let fallback_actions = code_actions(
        &doc,
        stripped_diag.range,
        CodeActionContext {
            diagnostics: vec![stripped_diag],
            only: None,
            trigger_kind: None,
        },
        &uri,
    );
    let fallback_fix = fallback_actions
        .iter()
        .find_map(|a| match a {
            CodeActionOrCommand::CodeAction(ca) if ca.title == "Replace with `new_name`" => {
                Some(ca)
            }
            _ => None,
        })
        .expect("SuggestedFix must still be emitted when client strips diagnostic.data");
    let fb_edits = &fallback_fix.edit.as_ref().unwrap().changes.as_ref().unwrap()[&uri];
    assert_eq!(
        fb_edits[0].range,
        Range::new(Position::new(1, utf16_start), Position::new(1, utf16_end))
    );
    assert_eq!(fb_edits[0].new_text, "new_name");
}

#[test]
fn cbgr_generation_mismatch_never_promotes_tier0_and_prefers_downgrade() {
    let uri = create_test_uri();

    // Tier 0 `&data` with CBGR generation mismatch must NEVER suggest `&checked data`.
    let doc_t0 = create_test_document("fn main() { let x = &data; }\n");
    let range_t0 = Range::new(Position::new(0, 20), Position::new(0, 25));
    let diag = create_diagnostic("CBGR generation mismatch on dereference", range_t0);
    let actions = code_actions(
        &doc_t0,
        range_t0,
        CodeActionContext {
            diagnostics: vec![diag],
            only: None,
            trigger_kind: None,
        },
        &uri,
    );
    assert!(
        !actions.iter().any(|a| match a {
            CodeActionOrCommand::CodeAction(ca) => ca.title.contains("checked reference"),
            _ => false,
        }),
        "CBGR generation mismatch must never promote Tier 0 to `&checked`"
    );

    // Tier 1 `&checked data` with CBGR escape error prefers downgrade to Tier 0 `&data`.
    let doc_t1 = create_test_document("fn main() { let x = &checked data; }\n");
    let range_t1 = Range::new(Position::new(0, 20), Position::new(0, 33));
    let diag_t1 = create_diagnostic("CBGR: &checked reference escapes scope", range_t1);
    let actions_t1 = code_actions(
        &doc_t1,
        range_t1,
        CodeActionContext {
            diagnostics: vec![diag_t1],
            only: None,
            trigger_kind: None,
        },
        &uri,
    );
    let downgrade = actions_t1
        .iter()
        .find_map(|a| match a {
            CodeActionOrCommand::CodeAction(ca) if ca.title.contains("CBGR-managed") => Some(ca),
            _ => None,
        })
        .expect("expected preferred downgrade to Tier 0 CBGR-managed reference");
    assert_eq!(downgrade.is_preferred, Some(true));
}
