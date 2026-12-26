//! T6373. The script integration tests exercise checked programs. Here we can
//! additionally withhold evidence or supply it at a colliding span, neither
//! of which is expressible through the public compilation entry point.
use super::{CheckedFormatting, formatted_calls};
use verum_ast::{FileId, Module};
use verum_fast_parser::VerumParser;
use verum_types::{Type, refinement::RefinementPredicate};

fn module(source: &str, file: u32) -> Module {
    VerumParser::new()
        .parse_module_str(source, FileId::new(file))
        .unwrap()
}

#[test]
fn a_refinement_preserves_scalar_identity_but_an_outer_constructor_does_not() {
    let expr = VerumParser::new()
        .parse_expr_str("n >= 0", FileId::new(1))
        .unwrap();
    let span = expr.span;
    let predicate = RefinementPredicate::new(expr, "n".into(), span);
    let refined = Type::refined(Type::Int, predicate);
    assert!(CheckedFormatting::direct_type(&refined));
    assert!(!CheckedFormatting::direct_type(&Type::list(refined)));
    assert!(!CheckedFormatting::direct_type(&Type::Unknown));
}

#[test]
fn the_same_spans_in_a_sibling_need_independent_evidence() {
    let source = r#"fn main() { let n = 6; println(f"number {n}"); }"#;
    let first = module(source, 1);
    let second = module(source, 2);
    let mut checked = CheckedFormatting::default();
    assert!(formatted_calls(&first, &checked).1);
    checked.record(&first, |_| true);
    assert!(!formatted_calls(&first, &checked).1);
    assert!(formatted_calls(&second, &checked).1);
    checked.record(&second, |_| true);
    assert!(!formatted_calls(&second, &checked).1);
}

#[test]
fn an_ambiguous_format_spec_span_cannot_authorize_pruning() {
    // The parser wraps n in n.to_hex() with the very same span. A single
    // registry entry for that span cannot distinguish the two receivers.
    let parsed = module(r#"fn main() { let n = 6; println(f"{n:x}"); }"#, 1);
    let mut checked = CheckedFormatting::default();
    checked.record(&parsed, |_| true);
    let (names, needs_display) = formatted_calls(&parsed, &checked);
    assert!(needs_display);
    assert!(names.contains("to_hex"));
}

#[test]
fn scalar_result_does_not_hide_a_nested_display_or_its_transitive_provider() {
    let source = r#"fn main() {
        let a = 1;
        let order = a.cmp(a);
        let alias = order;
        println({ print(f"{alias}"); a });
    }"#;
    let parsed = module(source, 1);
    let mut checked = CheckedFormatting::default();
    checked.record(&parsed, |span| {
        source[span.start as usize..].starts_with('{')
    });
    let (names, needs_display) = formatted_calls(&parsed, &checked);
    assert!(needs_display);
    assert!(names.contains("cmp"));
    assert!(!names.contains("print"));
}

#[test]
fn stderr_and_panics_keep_their_separate_dispatch_paths() {
    for source in [
        r#"fn main() { let msg = "error"; eprintln(msg); }"#,
        r#"fn main() { let msg = "error"; panic(msg); }"#,
    ] {
        let parsed = module(source, 1);
        let mut checked = CheckedFormatting::default();
        checked.record(&parsed, |_| true);
        assert!(formatted_calls(&parsed, &checked).1, "{source}");
    }
}
