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
// Unit tests for suggestion.rs
//

// Migrated from src/suggestion.rs to comply with AGENTS.md test organization.

use verum_diagnostics::suggestion::*;

#[test]
fn test_code_snippet() {
    let snippet = CodeSnippet::new("x: Int{> 0}");
    assert_eq!(snippet.language, "verum");
    assert_eq!(snippet.code, "x: Int{> 0}");
    assert!(snippet.span.is_none());
}

#[test]
fn test_suggestion_builder() {
    let suggestion = SuggestionBuilder::new("Add refinement constraint")
        .description("Add a constraint to ensure safety")
        .code("x: Int{> 0}")
        .recommended()
        .build();

    assert_eq!(suggestion.title(), "Add refinement constraint");
    assert!(suggestion.description().is_some());
    assert!(suggestion.snippet().is_some());
    assert_eq!(suggestion.applicability(), Applicability::Recommended);
}

#[test]
fn test_applicability_safety() {
    assert!(Applicability::Recommended.is_safe_to_apply());
    assert!(Applicability::Alternative.is_safe_to_apply());
    assert!(!Applicability::MaybeIncorrect.is_safe_to_apply());
    assert!(!Applicability::HasPlaceholders.is_safe_to_apply());
}

#[test]
fn test_template_refinement() {
    let suggestion = templates::add_refinement_constraint("x", "> 0");
    assert_eq!(suggestion.applicability(), Applicability::Recommended);
    assert!(suggestion.snippet().is_some());
}

#[test]
fn test_template_runtime_check() {
    let suggestion = templates::runtime_check("x > 0", "return Err(...)");
    assert_eq!(suggestion.applicability(), Applicability::Alternative);
}

// === TypeSuggestionTemplates Tests ===

#[test]
fn test_type_add_type_annotation() {
    let suggestion = TypeSuggestionTemplates::add_type_annotation("x", "Int");
    assert!(suggestion.title().contains("type annotation"));
    assert_eq!(suggestion.applicability(), Applicability::Recommended);
    assert!(suggestion.code().contains("let x: Int"));
}

#[test]
fn test_type_use_type_conversion() {
    let suggestion =
        TypeSuggestionTemplates::use_type_conversion("Int", "Text", "value.to_string()");
    assert!(suggestion.title().contains("Convert"));
    assert!(suggestion.code().contains("to_string"));
}

#[test]
fn test_type_use_refinement_type() {
    let suggestion = TypeSuggestionTemplates::use_refinement_type("Int", "x > 0");
    assert!(suggestion.title().contains("refinement"));
    assert!(suggestion.code().contains("where"));
    assert_eq!(suggestion.applicability(), Applicability::Alternative);
}

#[test]
fn test_type_wrap_in_maybe() {
    let suggestion = TypeSuggestionTemplates::wrap_in_maybe("value");
    assert!(suggestion.title().contains("Maybe"));
    assert!(suggestion.code().contains("Maybe.Some"));
    // Was `Maybe::Some` until T1142. This assertion did not miss the
    // defect — it PINNED it: `::` is not Verum syntax, and the test
    // required the suggester to keep emitting it.
    assert!(!suggestion.code().contains("::"));
}

#[test]
fn test_type_unwrap_with_default() {
    let suggestion = TypeSuggestionTemplates::unwrap_with_default("opt", "0");
    assert!(suggestion.title().contains("default"));
    assert!(suggestion.code().contains("unwrap_or(0)"));
}

#[test]
fn test_type_use_result_type() {
    let suggestion = TypeSuggestionTemplates::use_result_type("parse_data", "ParseError");
    assert!(suggestion.title().contains("Result"));
    assert!(suggestion.code().contains("Result<T, ParseError>"));
}

#[test]
fn test_type_add_generic_parameter() {
    let suggestion = TypeSuggestionTemplates::add_generic_parameter("process", "T", Some("Clone"));
    assert!(suggestion.title().contains("generic"));
    assert!(suggestion.code().contains("<T: Clone>"));
}

#[test]
fn test_type_use_associated_type() {
    let suggestion = TypeSuggestionTemplates::use_associated_type("Iterator", "Item");
    assert!(suggestion.title().contains("associated type"));
    // Verum reaches a protocol's associated type as `Self.Item`
    // (AGENTS.md protocol example; core/mesh/k8s/client.vr:280).
    // This asserted the Rust qualified form until T1142.
    assert!(suggestion.code().contains("Self.Item"));
    assert!(!suggestion.code().contains("::"));
}

// === ErrorHandlingSuggestionTemplates Tests ===

#[test]
fn test_error_use_question_mark() {
    let suggestion = ErrorHandlingSuggestionTemplates::use_question_mark_operator("result");
    assert!(suggestion.title().contains("?"));
    assert!(suggestion.code().contains("result?"));
}

#[test]
fn test_error_match_result() {
    let suggestion = ErrorHandlingSuggestionTemplates::match_result("result");
    assert!(suggestion.title().contains("match"));
    assert!(suggestion.code().contains("Ok(value)"));
    assert!(suggestion.code().contains("Err(e)"));
}

#[test]
fn test_error_use_if_let() {
    let suggestion = ErrorHandlingSuggestionTemplates::use_if_let("maybe_value", "v");
    assert!(suggestion.title().contains("if let"));
    assert!(suggestion.code().contains("if let Maybe.Some(v)"));
    // `if let` itself is correct Verum (grammar/verum.ebnf:1982);
    // only the path separator was Rust. (T1142)
    assert!(!suggestion.code().contains("::"));
}

#[test]
fn test_error_convert_error_type() {
    let suggestion = ErrorHandlingSuggestionTemplates::convert_error_type("IoError", "AppError");
    assert!(suggestion.title().contains("Convert"));
    assert!(suggestion.code().contains("map_err"));
    // A type-associated function takes a dot in Verum. (T1142)
    assert!(suggestion.code().contains("AppError.from"));
    assert!(!suggestion.code().contains("::"));
}

#[test]
fn test_error_add_error_context() {
    let suggestion = ErrorHandlingSuggestionTemplates::add_error_context("failed to read file");
    assert!(suggestion.title().contains("context"));
    assert!(suggestion.code().contains(".context("));
}

#[test]
fn test_error_use_unwrap_or_else() {
    let suggestion =
        ErrorHandlingSuggestionTemplates::use_unwrap_or_else("result", "default_value()");
    assert!(suggestion.title().contains("unwrap_or_else"));
    assert!(suggestion.code().contains("unwrap_or_else"));
}

#[test]
fn test_error_handle_must_handle_result() {
    let suggestion =
        ErrorHandlingSuggestionTemplates::handle_must_handle_result("db_result", "DbError");
    assert!(suggestion.title().contains("@must_handle"));
    assert!(suggestion.code().contains("match db_result"));
}

// === SyntaxSuggestionTemplates Tests ===

#[test]
fn test_syntax_add_missing_delimiter() {
    let suggestion = SyntaxSuggestionTemplates::add_missing_delimiter(";", "at end of statement");
    assert!(suggestion.title().contains(";"));
    assert!(suggestion.code() == ";");
}

#[test]
fn test_syntax_remove_extra_token() {
    let suggestion = SyntaxSuggestionTemplates::remove_extra_token(";;");
    assert!(suggestion.title().contains("Remove"));
    assert!(suggestion.code().is_empty());
}

#[test]
fn test_syntax_replace_token() {
    let suggestion = SyntaxSuggestionTemplates::replace_token("=", "==");
    assert!(suggestion.title().contains("Replace"));
    assert!(suggestion.code() == "==");
}

#[test]
fn test_syntax_add_function_element() {
    let suggestion = SyntaxSuggestionTemplates::add_function_element("return type", "my_func");
    assert!(suggestion.title().contains("return type"));
    assert_eq!(suggestion.applicability(), Applicability::HasPlaceholders);
}

#[test]
fn test_syntax_fix_indentation() {
    let suggestion = SyntaxSuggestionTemplates::fix_indentation(4);
    assert!(suggestion.title().contains("indentation"));
    assert_eq!(suggestion.code().len(), 4);
}

#[test]
fn test_syntax_add_module_declaration() {
    let suggestion = SyntaxSuggestionTemplates::add_module_declaration("utils");
    assert!(suggestion.title().contains("module"));
    assert!(suggestion.code().contains("module utils;"));
    assert!(!suggestion.code().contains("mod "));
}

#[test]
fn test_syntax_import_symbol() {
    // Both the arguments and the expectation were Rust until T1142:
    // `std::collections::HashMap` is Rust's standard library, `using`
    // is Verum's CONTEXT clause rather than an import, and Verum's map
    // is `Map`. The import statement is `mount a.b.C;`.
    let suggestion = SyntaxSuggestionTemplates::import_symbol("Map", "core.collections");
    assert!(suggestion.title().contains("Import"));
    assert!(suggestion.code().contains("mount core.collections.Map;"));
    assert!(!suggestion.code().contains("::"));
}

// === PerformanceSuggestionTemplates Tests ===

#[test]
fn test_perf_use_iterator() {
    let suggestion = PerformanceSuggestionTemplates::use_iterator("items");
    assert!(suggestion.title().contains("iterator"));
    assert!(suggestion.code().contains(".iter()"));
}

#[test]
fn test_perf_use_with_capacity() {
    let suggestion = PerformanceSuggestionTemplates::use_with_capacity("List", "expected_size");
    assert!(suggestion.title().contains("capacity"));
    assert!(suggestion.code().contains("List.with_capacity(expected_size)"));
}

#[test]
fn test_perf_use_borrow_instead_of_clone() {
    let suggestion = PerformanceSuggestionTemplates::use_borrow_instead_of_clone("data");
    assert!(suggestion.title().contains("borrow"));
    assert!(suggestion.code().contains("&data"));
}

#[test]
fn test_perf_move_instead_of_clone() {
    let suggestion = PerformanceSuggestionTemplates::move_instead_of_clone("value");
    assert!(suggestion.title().contains("Move"));
    assert_eq!(suggestion.code(), "value");
}

#[test]
fn test_perf_use_lazy_evaluation() {
    let suggestion = PerformanceSuggestionTemplates::use_lazy_evaluation("expensive_compute()");
    assert!(suggestion.title().contains("lazy"));
    assert!(suggestion.code().contains("lazy {"));
}

// === Applicability Tests ===

#[test]
fn test_applicability_safety_levels() {
    // Test that applicability levels are correctly categorized
    assert!(Applicability::Recommended.is_safe_to_apply());
    assert!(Applicability::Alternative.is_safe_to_apply());
    assert!(!Applicability::MaybeIncorrect.is_safe_to_apply());
    assert!(!Applicability::HasPlaceholders.is_safe_to_apply());
}

// === SuggestionBuilder Edge Cases ===

#[test]
fn test_suggestion_builder_minimal() {
    let suggestion = SuggestionBuilder::new("Minimal suggestion").build();
    assert_eq!(suggestion.title(), "Minimal suggestion");
    // Default applicability is Alternative
    assert_eq!(suggestion.applicability(), Applicability::Alternative);
}

#[test]
fn test_suggestion_builder_all_options() {
    let suggestion = SuggestionBuilder::new("Full suggestion")
        .description("Detailed description")
        .code("let x = 42;")
        .applicability(Applicability::Alternative)
        .build();

    assert_eq!(suggestion.title(), "Full suggestion");
    assert_eq!(suggestion.description(), Some("Detailed description"));
    assert_eq!(suggestion.applicability(), Applicability::Alternative);

    let snippet = suggestion.snippet().unwrap();
    assert_eq!(snippet.code, "let x = 42;");
}

#[test]
fn test_suggestion_multiple_snippets() {
    let snippet1 = CodeSnippet::new("first");
    let snippet2 = CodeSnippet::with_language("second", "python");

    let suggestion = SuggestionBuilder::new("Multi-snippet")
        .add_snippet(snippet1)
        .add_snippet(snippet2)
        .build();

    // After adding snippets, can iterate through all snippets
    let all_snippets: Vec<_> = suggestion.all_snippets().collect();
    assert_eq!(all_snippets.len(), 2);
}

// === Templates Module Tests ===

#[test]
fn test_templates_use_safe_method() {
    let suggestion = templates::use_safe_method("get", "Returns Maybe instead of panicking");
    assert!(suggestion.title().contains("get"));
    assert!(suggestion.code().contains(".get()"));
}

#[test]
fn test_templates_add_assertion_uses_verum_syntax() {
    let suggestion = templates::add_assertion("x > 0", "must be positive");
    assert_eq!(suggestion.code(), "assert(x > 0, \"must be positive\");");
    assert!(!suggestion.code().contains("assert!"));
}

#[test]
fn test_templates_mock_context_uses_verum_test_attribute() {
    let suggestion = templates::mock_context_for_testing("Database");
    assert!(suggestion.code().contains("@test"));
    assert!(suggestion.code().contains("provide Database = MockDatabase.new();"));
    assert!(!suggestion.code().contains("#[test]"));
    assert!(!suggestion.code().contains("::"));
}

#[test]
fn test_refinement_and_try_and_capability_diagnostics_use_verum_syntax() {
    use verum_common::{List, Text};
    use verum_common::span::LineColSpan;
    use verum_diagnostics::{
        CapabilityNotProvidedError, SubContextNotFoundError, e0203_result_type_mismatch,
        e0204_multiple_conversion_paths, refinement_error::common,
    };

    let span = LineColSpan::new("test.vr", 1, 1, 10);

    let bounds = common::bounds_check_violation("items", "i", "5", "3", span.clone());
    let bounds_descs: Vec<&str> = bounds
        .suggestions
        .iter()
        .filter_map(|s| s.description())
        .collect();
    assert!(bounds_descs.iter().any(|d| d.contains("List.get()") && d.contains("Maybe<T>")));
    assert!(bounds_descs.iter().all(|d| !d.contains("Vec::") && !d.contains("Option<")));

    let div0 = common::division_by_zero("d", "0", span.clone());
    let div0_descs: Vec<&str> = div0
        .suggestions
        .iter()
        .filter_map(|s| s.description())
        .collect();
    assert!(div0_descs.iter().any(|d| d.contains("Maybe<T>")));
    assert!(div0_descs.iter().all(|d| !d.contains("Option<")));

    let e0203 = e0203_result_type_mismatch(
        span.clone(),
        &Text::from("IoError"),
        &Text::from("AppError"),
        span.clone(),
        None,
    );
    let e0203_helps: Vec<&str> = e0203.helps().iter().map(|h| h.message.as_str()).collect();
    assert!(e0203_helps.iter().any(|h| h.contains("Self.Io(err)")));
    assert!(e0203_helps.iter().any(|h| h.contains("AppError.from")));
    assert!(e0203_helps.iter().all(|h| !h.contains("::")));

    let e0204 = e0204_multiple_conversion_paths(
        span.clone(),
        &Text::from("ErrorA"),
        &Text::from("AppError"),
        &List::from(vec![Text::from("ErrorA -> AppError (direct)")]),
    );
    let e0204_helps: Vec<&str> = e0204.helps().iter().map(|h| h.message.as_str()).collect();
    assert!(e0204_helps.iter().any(|h| h.contains("AppError.from(e)")));
    assert!(e0204_helps.iter().all(|h| !h.contains("::")));

    let e0307 = SubContextNotFoundError::new("Database", "Execut", span.clone())
        .with_available_sub_contexts(vec!["Query".into(), "Execute".into()].into())
        .build();
    let e0307_helps: Vec<&str> = e0307.helps().iter().map(|h| h.message.as_str()).collect();
    assert!(e0307_helps.iter().any(|h| h.contains("Database.Execute")));
    assert!(e0307_helps.iter().all(|h| !h.contains("::")));

    let e0308 = CapabilityNotProvidedError::new("FileSystem.Read", span)
        .with_function_name("read_file")
        .build();
    let e0308_helps: Vec<&str> = e0308.helps().iter().map(|h| h.message.as_str()).collect();
    assert!(e0308_helps.iter().any(|h| h.contains("provide FileSystem = RealFileSystem.new();")));
}

#[test]
fn test_templates_compile_time_proof() {
    let suggestion = templates::compile_time_proof("x > 0");
    assert!(suggestion.title().contains("proof"));
    assert!(suggestion.code().contains("@verify x > 0"));
}

#[test]
fn test_templates_strengthen_precondition() {
    let suggestion = templates::strengthen_precondition("idx", "< len");
    assert!(suggestion.title().contains("precondition"));
}

#[test]
fn test_templates_weaken_postcondition() {
    let suggestion = templates::weaken_postcondition("Int");
    assert!(suggestion.title().contains("postcondition"));
}
