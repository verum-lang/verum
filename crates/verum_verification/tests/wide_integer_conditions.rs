//! Mathematical integer VCs at the AST, call-site and SMT-LIB boundaries.

use verum_ast::literal::IntSuffix;
use verum_ast::span::FileId;
use verum_ast::{Expr, ExprKind, IntLit, ItemKind, Literal, LiteralKind, MatchArm, Pattern, Span};
use verum_common::Heap;
use verum_fast_parser::FastParser;
use verum_smt::context::Context;
use verum_verification::HoareZ3Verifier;
use verum_verification::hoare_logic::{Command, FunctionBody, FunctionContract, HoareLogic};
use verum_verification::vcgen::{Formula, SmtExpr, VCGenerator, VCKind};

#[test]
fn wide_integer_arguments_do_not_alias_zero_or_change_sign() {
    for (argument, condition, valid) in [
        ("18446744073709551616i128", "n == 0", false),
        ("18446744073709551616i128", "n > 0", true),
        ("-18446744073709551616i128", "n < 0", true),
        ("-18446744073709551616i128", "n >= 0", false),
    ] {
        let source = format!(
            "fn accept(n: Int128) -> Int128 requires {condition} {{ n }}
             fn caller() -> Int128 {{ accept({argument}) }}"
        );
        let module = FastParser::new()
            .parse_module_str(&source, FileId::new(0))
            .unwrap();
        let caller = module
            .items
            .iter()
            .find_map(|item| match &item.kind {
                ItemKind::Function(f) if f.name.as_str() == "caller" => Some(f),
                _ => None,
            })
            .unwrap();
        let table = VCGenerator::build_module_contract_table(&module);
        let mut generator = VCGenerator::new().with_symbol_table(table);
        let vcs = generator.generate_body_obligation_vcs(caller);
        assert_eq!(vcs.len(), 1, "{source}");
        assert_eq!(vcs[0].kind, VCKind::BodySafety);
        assert_eq!(
            generator.obligation_meta(0).unwrap().kind,
            VCKind::Precondition
        );
        let ctx = Context::new();
        let outcome = HoareZ3Verifier::new(&ctx)
            .verify_labeled_formula(&vcs[0].formula)
            .unwrap();
        assert_eq!(outcome.valid, valid, "{source}");
        assert_eq!(outcome.failed_labels.contains(&0), !valid, "{source}");
    }
}

#[test]
fn only_signed_i64_values_use_the_small_constant_path() {
    let generator = VCGenerator::new();
    let translate = |n| generator.translate_expr(&Expr::literal(Literal::int(n, Span::dummy())));
    let min = translate(i128::from(i64::MIN));
    let max = translate(i128::from(i64::MAX));
    assert_eq!(min, SmtExpr::int(i64::MIN));
    assert_eq!(max, SmtExpr::int(i64::MAX));
    assert_eq!(min.to_smtlib().as_str(), "(- 9223372036854775808)");

    let below = translate(i128::from(i64::MIN) - 1);
    let above = translate(i128::from(i64::MAX) + 1);
    let ctx = Context::new();
    let verifier = HoareZ3Verifier::new(&ctx);
    for formula in [
        Formula::lt(below.clone(), min.clone()),
        Formula::gt(above.clone(), max.clone()),
        Formula::eq(above, SmtExpr::neg(min)),
        Formula::eq(below, SmtExpr::neg(SmtExpr::add(max, SmtExpr::int(2)))),
    ] {
        assert!(verifier.verify_formula(&formula).unwrap().valid);
    }
}

#[test]
fn exact_integer_literals_in_vc_and_hoare_patterns_and_returns() {
    let generator = VCGenerator::new();
    let span = Span::dummy();
    for (lit, expected) in [
        (
            IntLit::new(0x0000_0001_0000_0002_0000_0003_0000_0004),
            "79228162551157825753847955460",
        ),
        (
            IntLit::new(i128::MAX),
            "170141183460469231731687303715884105727",
        ),
        (
            IntLit::new(i128::MIN),
            "(- 170141183460469231731687303715884105728)",
        ),
        (IntLit::new(-1), "(- 1)"),
        (
            IntLit::with_suffix(i128::MIN, IntSuffix::U128),
            "170141183460469231731687303715884105728",
        ),
        (
            IntLit::with_suffix(-1, IntSuffix::U128),
            "340282366920938463463374607431768211455",
        ),
    ] {
        let literal = Literal::new(LiteralKind::Int(lit), span);
        let value = Expr::literal(literal.clone());
        let term = generator.translate_expr(&value);
        // Independent decimal numerals, including opposite signs for the
        // same stored bit pattern.
        let query = format!("(assert (not (= {} {expected})))", term.to_smtlib());
        let solver = z3::Solver::new();
        solver.load_smtlib2(query.as_str()).unwrap();
        assert_eq!(solver.check(), z3::SatResult::Unsat, "{query}");

        // The Hoare adapter lowers the pattern and the returned value
        // separately. Both should retain the same exact term as VCGenerator.
        let ret = Expr::new(ExprKind::Return(Some(Heap::new(value))), span);
        let arm = MatchArm::new(Pattern::literal(literal), None, Heap::new(ret), span);
        let body = ExprKind::Match {
            expr: Heap::new(Expr::literal(Literal::int(0, span))),
            arms: [arm].into_iter().collect(),
        };
        let contract = FunctionContract {
            name: "sample".into(),
            requires: Formula::True,
            ensures: Formula::eq(SmtExpr::var("result"), SmtExpr::int(0)),
            body: FunctionBody::Expr(Expr::new(body, span)),
            modifies: Default::default(),
        };
        let vcs = HoareLogic::new().generate_function_vcs(&contract).unwrap();
        assert_eq!(vcs.len(), 1);
        let Command::If {
            condition,
            then_branch,
            ..
        } = &vcs[0].triple.command
        else {
            panic!("expected the literal match to generate a condition");
        };
        assert_eq!(condition, &Formula::eq(SmtExpr::int(0), term.clone()));
        let Command::Assign { expr, .. } = then_branch.as_ref() else {
            panic!("expected the return value to be assigned");
        };
        assert_eq!(expr, &term, "{expected}");
    }
}
