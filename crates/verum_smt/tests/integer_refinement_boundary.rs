//! Same AST payload, opposite signs. Exercise the public proof entry points
//! including their early syntactic answers and warm verification caches.
use verum_ast::{
    BinOp, Expr, ExprKind, Ident, IntLit, Literal, LiteralKind, RefinementPredicate, Span, Type,
    TypeKind, literal::IntSuffix,
};
use verum_common::Heap;
use verum_smt::{
    CheckMode, Context, SubsumptionChecker, SubsumptionResult, VerificationError, VerifyMode,
    verify_refinement,
};

fn signed(n: i128) -> Expr {
    Expr::literal(Literal::int(n, Span::dummy()))
}

fn two_to_127() -> Expr {
    Expr::literal(Literal::new(
        LiteralKind::Int(IntLit::with_suffix(i128::MIN, IntSuffix::U128)),
        Span::dummy(),
    ))
}

fn binary(op: BinOp, left: Expr, right: Expr) -> Expr {
    Expr::new(
        ExprKind::Binary {
            op,
            left: Heap::new(left),
            right: Heap::new(right),
        },
        Span::dummy(),
    )
}

fn compare(op: BinOp, rhs: Expr) -> Expr {
    binary(op, Expr::ident(Ident::new("it", Span::dummy())), rhs)
}

fn refined(predicate: Expr) -> Type {
    let span = Span::dummy();
    Type::new(
        TypeKind::Refined {
            base: Heap::new(Type::int(span)),
            predicate: Heap::new(RefinementPredicate::new(predicate, span)),
        },
        span,
    )
}

#[test]
fn cached_inhabitation_and_uncached_membership_use_the_same_integer() {
    let ctx = Context::new();
    let positive = |n| {
        refined(binary(
            BinOp::And,
            compare(BinOp::Gt, signed(0)),
            compare(BinOp::Eq, n),
        ))
    };
    let yes = positive(two_to_127());
    let no = positive(signed(i128::MIN));
    let check =
        |ty: &Type, value: Option<&Expr>| verify_refinement(&ctx, ty, value, VerifyMode::Proof);
    assert!(check(&yes, Some(&two_to_127())).is_ok());
    assert!(check(&yes, None).is_ok());
    assert!(matches!(
        check(&no, None),
        Err(VerificationError::CannotProve { .. })
    ));
    assert!(check(&yes, None).is_ok());

    // The signed maximum and -1 share their low 64 bits.
    let max = refined(compare(BinOp::Eq, signed(i128::MAX)));
    assert!(check(&max, Some(&signed(i128::MAX))).is_ok());
    assert!(matches!(
        check(&max, Some(&signed(-1))),
        Err(VerificationError::CannotProve { .. })
    ));
}

#[test]
fn syntactic_subsumption_orders_the_full_integer_domain() {
    let checker = SubsumptionChecker::new();
    let min = || signed(i128::MIN);
    let high = two_to_127;
    for (lhs, rhs, valid) in [
        (compare(BinOp::Eq, min()), compare(BinOp::Eq, high()), false),
        (compare(BinOp::Eq, min()), compare(BinOp::Ge, high()), false),
        (compare(BinOp::Eq, high()), compare(BinOp::Le, min()), false),
        (compare(BinOp::Le, min()), compare(BinOp::Le, high()), true),
        (compare(BinOp::Le, high()), compare(BinOp::Le, min()), false),
        (
            compare(BinOp::Eq, signed(i128::MAX)),
            compare(BinOp::Eq, signed(-1)),
            false,
        ),
    ] {
        assert_eq!(
            checker.check(&lhs, &rhs, CheckMode::SyntacticOnly),
            SubsumptionResult::Syntactic(valid)
        );
    }
}

#[test]
fn smt_subsumption_cache_keeps_opposite_answers_separate() {
    let checker = SubsumptionChecker::new();
    // Eq => Gt is not a syntactic rule. Require an actual solver verdict.
    let positive = compare(BinOp::Gt, signed(0));
    for (n, expected) in [
        (two_to_127(), true),
        (signed(i128::MIN), false),
        (two_to_127(), true),
    ] {
        let lhs = compare(BinOp::Eq, n);
        let outcome = checker.check(&lhs, &positive, CheckMode::SmtAllowed);
        assert!(matches!(outcome, SubsumptionResult::Smt { valid, .. } if valid == expected));
    }
}

#[test]
fn type_checker_bridge_can_observe_the_minimum_as_strictly_negative() {
    use verum_smt::refinement_backend::RefinementZ3Backend;
    use verum_types::refinement::{SmtBackend, SmtResult};

    let mut backend = RefinementZ3Backend::new();
    let negative = |n| binary(BinOp::Lt, n, signed(0));
    assert!(matches!(
        backend.check(&negative(signed(i128::MIN))),
        Ok(SmtResult::Sat)
    ));
    assert!(matches!(
        backend.check(&negative(two_to_127())),
        Ok(SmtResult::Unsat)
    ));
}

#[test]
fn solver_model_preserves_signed_limbs_and_refuses_unsigned_overflow() {
    use verum_smt::solver::{SmtBackend, SmtContext, SmtError, Z3Backend};
    use verum_smt::z3_backend::Z3Config;

    let solver = Z3Backend::new(Z3Config::default());
    let context = SmtContext::default();
    for n in [
        i128::MIN,
        -(1_i128 << 64) - 1,
        -1,
        0,
        1_i128 << 64,
        i128::MAX,
    ] {
        let expression = compare(BinOp::Eq, signed(n));
        let model = solver.get_model(&expression, &context).unwrap();
        assert!(matches!(&model.assignments.get(&"it".into()).unwrap().kind,
            LiteralKind::Int(value) if value.value == n));
        assert!(
            solver
                .verify_predicate(&expression, &model.assignments)
                .unwrap()
        );
    }
    for payload in [i128::MIN, -1] {
        let huge = Expr::literal(Literal::new(
            LiteralKind::Int(IntLit::with_suffix(payload, IntSuffix::U128)),
            Span::dummy(),
        ));
        let expression = compare(BinOp::Eq, huge);
        assert!(matches!(
            solver.get_model(&expression, &context),
            Err(SmtError::Unsupported(_))
        ));
    }
}
