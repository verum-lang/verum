//! T6373. The script integration tests exercise checked programs. Here we can
//! additionally withhold evidence or supply it at a colliding span, neither
//! of which is expressible through the public compilation entry point.
use super::{CheckedOperations, formatted_calls};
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
    // Exercise the predicate selected by the actual output site. A type
    // with positional indexing need not have a direct display conversion.
    let parsed = module(r#"fn main() { let n = 6; println(n); }"#, 1);
    let direct = |ty: &Type| {
        let mut checked = CheckedOperations::default();
        checked.record(&parsed, |_| Some(ty));
        !formatted_calls(&parsed, &checked).1
    };
    assert!(direct(&refined));
    assert!(!direct(&Type::list(refined)));
    assert!(!direct(&Type::Unknown));
}

#[test]
fn the_same_spans_in_a_sibling_need_independent_evidence() {
    let source = r#"fn main() { let n = 6; println(f"number {n}"); }"#;
    let first = module(source, 1);
    let second = module(source, 2);
    let mut checked = CheckedOperations::default();
    assert!(formatted_calls(&first, &checked).1);
    checked.record(&first, |_| Some(Type::Int));
    assert!(!formatted_calls(&first, &checked).1);
    assert!(formatted_calls(&second, &checked).1);
    checked.record(&second, |_| Some(Type::Int));
    assert!(!formatted_calls(&second, &checked).1);
}

#[test]
fn an_ambiguous_format_spec_span_cannot_authorize_pruning() {
    // The parser wraps n in n.to_hex() with the very same span. A single
    // registry entry for that span cannot distinguish the two receivers.
    let parsed = module(r#"fn main() { let n = 6; println(f"{n:x}"); }"#, 1);
    let mut checked = CheckedOperations::default();
    checked.record(&parsed, |_| Some(Type::Int));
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
    let mut checked = CheckedOperations::default();
    checked.record(&parsed, |span| {
        source[span.start as usize..].starts_with('{').then_some(Type::Int)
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
        let mut checked = CheckedOperations::default();
        checked.record(&parsed, |_| Some(Type::Int));
        assert!(formatted_calls(&parsed, &checked).1, "{source}");
    }
}

#[test]
fn map_sites_require_a_unique_closed_canonical_application() {
    use verum_ast::{Ident, Path, Span};
    use verum_common::List;

    let source = "fn read() { let scores = { 73: 123, 0: 17 }; }";
    let parsed = module(source, 1);
    for (name, value, accepted) in [
        ("core.collections.map.Map", Type::Int, true),
        ("core.collections.map.Map", Type::Unknown, false),
        ("Map", Type::Int, false),
        ("user.shadow.Map", Type::Int, false),
    ] {
        let ty = Type::Named {
            path: Path::single(Ident::new(name, Span::dummy())),
            args: List::from_iter([Type::Int, value]),
        };
        let mut checked = CheckedOperations::default();
        checked.record(&parsed, |_| Some(&ty));
        let maps = checked.into_map_literals();
        assert_eq!(maps.len(), usize::from(accepted), "{name}");
        for (span, witness) in maps {
            assert_eq!(span.file_id, parsed.file_id);
            assert_eq!(witness.span, span);
            assert_eq!(&source[span.start as usize..span.end as usize], "{ 73: 123, 0: 17 }");
        }
    }
    let mut duplicated = module(source, 1);
    let copy = duplicated.items[0].clone();
    duplicated.items.push(copy);
    let ty = Type::Named {
        path: Path::single(Ident::new("core.collections.map.Map", Span::dummy())),
        args: List::from_iter([Type::Int, Type::Int]),
    };
    let mut checked = CheckedOperations::default();
    checked.record(&duplicated, |_| Some(&ty));
    assert!(checked.into_map_literals().is_empty());
}
