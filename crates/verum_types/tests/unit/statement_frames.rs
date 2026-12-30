//! T6806. Exercise the ordinary statement boundary on the default test stack.
use super::{
    Expr, ExprKind, Heap, Ident, Literal, Pattern, Span, Stmt, StmtKind, Type, TypeChecker,
};
use verum_fast_parser::Parser;

#[test]
fn semicolon_restores_the_region_on_both_exits_and_warns_only_for_reads() {
    let mut checker = TypeChecker::with_minimal_context();
    let depth = checker.borrow_tracker.scope_depth();
    let expression = |text, semi| Stmt::expr(Parser::new(text).parse_expr().unwrap(), semi);
    for semi in [false, true] {
        assert!(
            checker
                .check_stmt(&expression("absent_local_6806", semi))
                .is_err()
        );
        assert_eq!(checker.borrow_tracker.scope_depth(), depth);
        checker.clear_diagnostics();
        assert!(!checker.check_stmt(&expression("((7))", semi)).unwrap());
        assert_eq!(checker.borrow_tracker.scope_depth(), depth);
        assert_eq!(checker.diagnostics().len(), usize::from(semi));
        if semi {
            assert_eq!(checker.diagnostics()[0].code(), Some("W_NOEFFECT"));
        }
        checker.clear_diagnostics();
        assert!(
            !checker
                .check_stmt(&expression("{ let n = 7; n }", semi))
                .unwrap()
        );
        assert!(checker.diagnostics().is_empty());
        assert_eq!(checker.borrow_tracker.scope_depth(), depth);
    }
}

#[test]
fn annotated_failure_keeps_the_resolved_type_without_binding_the_name() {
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    let span = Span::dummy();
    let binding = |value| {
        Stmt::let_stmt(
            Pattern::ident(Ident::new("answer", span), false, span),
            Some(verum_ast::ty::Type::int(span)),
            Some(value),
            span,
        )
    };
    let mut failed = None;
    let bad = binding(
        Parser::new("unbound_initializer_6806")
            .parse_expr()
            .unwrap(),
    );
    assert!(
        checker
            .check_stmt_with_annotation(&bad, &mut failed)
            .is_err()
    );
    assert_eq!(failed.as_deref(), Some(&Type::int()));
    assert!(checker.context_mut().env.lookup("answer").is_none());
    let good = binding(Expr::literal(Literal::int(42, span)));
    assert!(!checker.check_stmt(&good).unwrap());
    assert_eq!(
        checker.context_mut().env.lookup("answer").unwrap().ty,
        Type::int()
    );
}

#[test]
fn both_defer_forms_unwind_on_failure_and_do_not_end_the_block() {
    let mut checker = TypeChecker::with_minimal_context();
    let depth = checker.ctx.env.scope_depth();
    for kind in [StmtKind::Defer, StmtKind::Errdefer] {
        for (value, valid) in [("unbound_defer_6806", false), ("42", true)] {
            let expr = Parser::new(value).parse_expr().unwrap();
            let stmt = Stmt::new(kind(expr), Span::dummy());
            let outcome = checker.check_stmt(&stmt);
            if valid {
                assert!(!outcome.unwrap());
            } else {
                assert!(outcome.is_err());
            }
            assert_eq!(checker.ctx.env.scope_depth(), depth);
        }
    }
}

#[test]
fn discard_warning_walks_borrowed_projections_and_stops_at_an_index() {
    let mut checker = TypeChecker::with_minimal_context();
    let span = Span::dummy();
    let mut expr = Expr::literal(Literal::int(42, span));
    for _ in 0..1024 {
        expr = Expr::new(ExprKind::Paren(Heap::new(expr)), span);
    }
    checker.warn_discarded_read(&expr, span);
    // Release the deliberately deep fixture independently of recursive AST Drop.
    while let ExprKind::Paren(inner) = expr.kind {
        expr = *inner;
    }
    assert_eq!(checker.diagnostics().len(), 1);
    assert_eq!(checker.diagnostics()[0].code(), Some("W_NOEFFECT"));
    let indexed = Parser::new("data[0].value").parse_expr().unwrap();
    checker.warn_discarded_read(&indexed, indexed.span);
    assert_eq!(checker.diagnostics().len(), 1);
}
