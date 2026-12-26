//! A strategy list must convert in full or report the offending argument.
use verum_ast::attr::{Attribute, FromAttribute, VerificationMode, VerifyAttr};
use verum_ast::expr::{ArrayExpr, BinOp, Expr, ExprKind};
use verum_ast::literal::Literal;
use verum_ast::span::{FileId, Span};
use verum_ast::ty::{Ident, Path, PathSegment};
use verum_common::{Heap, List, Text};

fn verify(args: impl Into<List<Expr>>) -> Attribute {
    Attribute::new(Text::from("verify"), Some(args.into()), Span::default())
}

fn mode(name: &str) -> Expr {
    Expr::ident(Ident::new(name, Span::default()))
}

fn array(items: impl Into<List<Expr>>) -> Expr {
    Expr::new(
        ExprKind::Array(ArrayExpr::List(items.into())),
        Span::default(),
    )
}

#[test]
fn mixed_lists_reject_unknown_modes_in_both_orders_at_their_own_span() {
    let span = Span::new(16, 20, FileId::new(8));
    let typo = Expr::ident(Ident::new("typo", span));
    for args in [
        vec![mode("formal"), typo.clone()],
        vec![typo.clone(), mode("formal")],
        vec![array(vec![mode("formal"), typo.clone()])],
        vec![array(vec![typo.clone(), mode("formal")])],
        vec![array(vec![mode("formal")]), typo],
    ] {
        let error = VerifyAttr::from_attribute(&verify(args)).unwrap_err();
        assert_eq!(error.span, span);
        assert!(error.message.as_str().contains("typo"));
    }
}

#[test]
fn a_valid_mode_does_not_mask_invalid_arguments() {
    let span = Span::default();
    let mut qualified = Path::single(Ident::new("formal", span));
    qualified.segments.insert(0, PathSegment::Cog);
    for invalid in [
        Expr::path(qualified),
        Expr::literal(Literal::int(5, span)),
        array(List::new()),
        Expr::new(
            ExprKind::NamedArg {
                name: Ident::new("timeout", span),
                value: Heap::new(mode("oops")),
            },
            span,
        ),
    ] {
        assert!(VerifyAttr::from_attribute(&verify(vec![mode("proof"), invalid])).is_err());
    }
}

#[test]
fn valid_modes_retain_their_order_with_both_timeout_forms() {
    let span = Span::default();
    let value = Expr::literal(Literal::int(350, span));
    let modes: List<_> = VerificationMode::ALL
        .iter()
        .map(|m| mode(m.as_str()))
        .collect();
    for timeout in [
        ExprKind::NamedArg {
            name: Ident::new("timeout", span),
            value: Heap::new(value.clone()),
        },
        ExprKind::Binary {
            op: BinOp::Assign,
            left: Heap::new(mode("timeout")),
            right: Heap::new(value),
        },
    ] {
        let timeout = Expr::new(timeout, span);
        assert!(VerifyAttr::from_attribute(&verify(vec![timeout.clone()])).is_err());
        for mut args in [modes.clone(), vec![array(modes.clone())].into()] {
            args.push(timeout.clone());
            let attr = VerifyAttr::from_attribute(&verify(args)).unwrap();
            assert_eq!(attr.timeout_ms, Some(350));
            assert_eq!(attr.modes.as_slice(), VerificationMode::ALL);
        }
    }
}

#[test]
fn documented_strategy_aliases_retain_their_canonical_modes() {
    use VerificationMode::*;
    for (alias, expected) in [
        ("quick", Fast),
        ("rapid", Fast),
        ("robust", Thorough),
        ("cross_validate", Certified),
        ("cross-validate", Certified),
        ("crossvalidate", Certified),
        ("synthesis", Synthesize),
        ("synth", Synthesize),
        ("complexity-typed", ComplexityTyped),
        ("complexitytyped", ComplexityTyped),
        ("coherent-static", CoherentStatic),
        ("coherentstatic", CoherentStatic),
        ("coherent-runtime", CoherentRuntime),
        ("coherentruntime", CoherentRuntime),
    ] {
        let attr = VerifyAttr::from_attribute(&verify(vec![mode("formal"), mode(alias)])).unwrap();
        assert_eq!(attr.modes.as_slice(), &[Formal, expected], "{alias}");
    }
}
