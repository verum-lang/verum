//! Only tensor/tensor arithmetic receives a tensor operation selection.
use verum_ast::{
    Expr, ExprKind,
    expr::ResolvedCallTarget,
    visitor::{IterativeCallbacks, VisitControl, traverse_item_iteratively},
};
use verum_fast_parser::Parser;
use verum_types::TypeChecker;

#[derive(Default)]
struct Arithmetic {
    binary: usize,
    tensor: usize,
}

impl IterativeCallbacks for Arithmetic {
    fn enter_expr(&mut self, expr: &Expr) -> VisitControl {
        let tensor = matches!(
            expr.resolved_call_target,
            Some(ResolvedCallTarget::TensorBinary)
        );
        if matches!(expr.kind, ExprKind::Binary { .. }) {
            self.binary += 1;
            self.tensor += usize::from(tensor);
        } else {
            assert!(!tensor, "tensor selection escaped its binary expression");
        }
        VisitControl::Descend
    }
}

#[test]
fn selections_span_an_entire_chain_and_leave_scalar_arithmetic_alone() {
    let mut ast = Parser::new(
        r#"
        fn compute() -> Int {
            let a = tensor<2,1> Float32 { 2.0 };
            let b = tensor<3> Float32 { 4.0 };
            let c = ((a + b) - a) * b / a;
            let i = 4 * 3 + 1;
            i
        }
    "#,
    )
    .parse_module()
    .unwrap();
    let mut checker = TypeChecker::new();
    checker.register_builtins();
    assert!(checker.prepare_module_declarations(&ast).is_empty());
    for item in &ast.items {
        checker.check_item(item).unwrap();
    }
    assert!(checker.take_deferred_errors().is_empty());
    for _ in 0..2 {
        checker.commit_resolved_call_targets(&mut ast);
        let mut counts = Arithmetic::default();
        for item in &ast.items {
            counts = traverse_item_iteratively(counts, item).unwrap();
        }
        assert_eq!((counts.binary, counts.tensor), (6, 4));
    }
}

#[test]
fn rejected_operation_has_no_tensor_selection() {
    let expr = Parser::new("tensor<2> Float32 {1.0} * tensor<3> Float32 {2.0}")
        .parse_expr()
        .unwrap();
    let mut checker = TypeChecker::new();
    checker.register_builtins();
    assert!(checker.synth_expr(&expr).is_err());
    assert!(
        !checker
            .take_resolved_call_targets()
            .contains_key(&expr.span)
    );
}
