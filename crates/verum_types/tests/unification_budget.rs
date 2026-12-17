//! Independent constraints share substitutions and metrics, never a work limit.
use verum_ast::ty::{Ident, Path, PathSegment};
use verum_ast::{FileId, Span};
use verum_common::List;
use verum_types::ty::TypeVar;
use verum_types::{Type, TypeError, Unifier};

fn named(name: &str, span: Span) -> Type {
    Type::Named {
        path: Path::new(
            List::from_iter([PathSegment::Name(Ident::new(name, span))]),
            span,
        ),
        args: List::new(),
    }
}

#[test]
fn flat_constraints_retain_bindings_and_report_only_the_actual_mismatch() {
    let mut unifier = Unifier::new();
    let file = FileId::new(7);
    let variable = Type::Var(TypeVar::fresh());
    unifier
        .unify(&variable, &Type::Int, Span::new(0, 1, file))
        .unwrap();
    for offset in 1..=50_001 {
        let span = Span::new(offset, offset + 1, file);
        unifier.unify(&Type::Bool, &Type::Bool, span).unwrap();
    }
    let span = Span::new(50_002, 50_003, file);
    let error = unifier.unify(&variable, &Type::Bool, span).unwrap_err();
    assert!(matches!(error, TypeError::Mismatch { .. }));
    assert_eq!(error.span(), span);
    unifier.unify(&variable, &Type::Int, span).unwrap();
    assert_eq!(unifier.unify_count, 50_004);
}

#[test]
fn a_wide_constraint_and_its_alias_retry_share_one_comparison_budget() {
    let span = Span::new(13, 29, FileId::new(4));
    let mut unifier = Unifier::new();
    unifier.register_type_alias("Flag".into(), Type::Bool);
    // Each attempt compares the tuple and then each element. Only the last
    // pair requires alias expansion, so both attempts visit every element.
    for width in [24_999, 25_000] {
        let mut left = List::from_iter((1..width).map(|_| Type::Int));
        let mut right = left.clone();
        left.push(named("Flag", span));
        right.push(Type::Bool);
        let result = unifier.unify(&Type::tuple(left), &Type::tuple(right), span);
        if width == 24_999 {
            result.unwrap();
        } else {
            let error = result.unwrap_err();
            assert_eq!(error.span(), span);
            let diagnostic = error.to_diagnostic();
            assert_eq!(diagnostic.code(), Some("E321"));
            assert!(diagnostic.message().contains("50000 type comparisons"));
        }
    }
    unifier.unify(&Type::Bool, &Type::Bool, span).unwrap();
    assert_eq!(unifier.unify_count, 3);
}

#[test]
fn a_nested_limit_survives_coercion_and_does_not_poison_the_next_request() {
    let span = Span::new(8, 21, FileId::new(2));
    let mut unifier = Unifier::new().with_max_unify_depth(2);
    // The slice rule normally translates a rejected child to a mismatch.
    let atom = named("Atom", span);
    let slice = Type::slice(atom.clone());
    let error = unifier.unify(&slice, &atom, span).unwrap_err();
    assert_eq!(error.span(), span);
    let diagnostic = error.to_diagnostic();
    assert_eq!(diagnostic.code(), Some("E321"));
    assert!(diagnostic.message().contains("recursion limit exceeded"));
    unifier.unify(&atom, &atom, span).unwrap();
}
