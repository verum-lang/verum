//! Agreement of parsed integer VCs with reflected definitions and loop folding.

use verum_ast::{ExprKind, FileId, ItemKind};
use verum_fast_parser::FastParser;
use verum_smt::context::Context;
use verum_smt::expr_to_smtlib::try_reflect_function;
use verum_smt::refinement_reflection::RefinementReflectionRegistry;
use verum_verification::HoareZ3Verifier;
use verum_verification::vcgen::{VCGenerator, VCKind};
use z3::{SatResult, Solver};

#[test]
fn reflected_integer_matches_the_vc_and_excludes_its_signed_alias() {
    for magnitude in [1u128 << 127, u128::MAX] {
        let source = format!(
            "fn magnitude(n: Int) -> UInt128 ensures result == {magnitude}u128 {{ {magnitude}u128 }}"
        );
        let module = FastParser::new()
            .parse_module_str(&source, FileId::new(0))
            .unwrap();
        let ItemKind::Function(f) = &module.items[0].kind else {
            panic!()
        };
        let ExprKind::Binary { right, .. } = &f.ensures[0].kind else {
            panic!()
        };
        let expected = VCGenerator::new().translate_expr(right).to_smtlib();
        let mut registry = RefinementReflectionRegistry::new();
        registry.register(try_reflect_function(f).unwrap()).unwrap();
        assert!(registry.open_entry_drops().is_empty());
        let block = registry.to_smtlib_block();
        assert!(!block.as_str().is_empty());

        // Use a fixed input and an external mathematical value. An empty
        // domain or an inconsistent set of axioms cannot pass the SAT case.
        let alias = i128::from_be_bytes(magnitude.to_be_bytes()).unsigned_abs();
        for (formula, status) in [
            (format!("(= (magnitude 0) {magnitude})"), SatResult::Sat),
            (
                format!("(not (= (magnitude 0) {expected}))"),
                SatResult::Unsat,
            ),
            (format!("(= (magnitude 0) (- {alias}))"), SatResult::Unsat),
        ] {
            let solver = Solver::new();
            let input = format!("{block}\n(assert {formula})");
            solver.load_smtlib2(input.as_str()).unwrap();
            assert_eq!(solver.check(), status, "{input}");
        }
    }
}

#[test]
fn folding_compares_upper_literals_without_entering_signed_arithmetic() {
    let high = "340282366920938463463374607431768211455u128";
    let half = "170141183460469231731687303715884105728u128";
    for (condition, expected) in [
        (format!("{high} > 0u128"), Some("1")),
        (format!("0u128 > {high}"), Some("0")),
        (format!("{high} > {half}"), Some("1")),
        (format!("{half} > -1i128"), Some("1")),
        (format!("-1i128 > {half}"), Some("0")),
        (format!("-{half} < 0"), None),
        (format!("({high} - 1u128) > 0u128"), None),
        (
            "340282366920938463463374607431768211455 > 0".to_owned(),
            None,
        ),
        (
            "-(-170141183460469231731687303715884105727 - 1) > 0".to_owned(),
            None,
        ),
        ("-1 < 0".to_owned(), Some("1")),
    ] {
        let source = format!(
            "fn once(n: Int) -> Int {{
                 let mut count = 0;
                 while count == 0 && {condition} {{ count = 1; }}
                 count
             }}"
        );
        let module = FastParser::new()
            .parse_module_str(&source, FileId::new(0))
            .unwrap();
        let ItemKind::Function(f) = &module.items[0].kind else {
            panic!()
        };
        let reflected = try_reflect_function(f);
        assert_eq!(
            reflected.as_ref().map(|rf| rf.body_smtlib.as_str()),
            expected,
            "{condition}"
        );
    }
}

#[test]
fn signed_leaves_survive_reflection_without_promoting_legacy_values() {
    use verum_ast::decl::FunctionBody;
    use verum_ast::literal::IntSuffix;
    use verum_ast::{Expr, IntLit, Literal, LiteralKind, Span};
    use verum_smt::Translator;

    // Work on typed AST leaves. A unary minus produced by the parser
    // already has its own renderer and would not exercise this boundary.
    let mut module = FastParser::new()
        .parse_module_str("fn signed_slot(n: Int) -> Int128 { 0i128 }", FileId::new(0))
        .unwrap();
    let ItemKind::Function(f) = &mut module.items[0].kind else {
        panic!()
    };
    let ctx = Context::new();
    let translator = Translator::new(&ctx);
    for (value, expected) in [
        (-1, "(- 1)"),
        (i128::MIN, "(- 170141183460469231731687303715884105728)"),
    ] {
        let literal = Expr::literal(Literal::new(
            LiteralKind::Int(IntLit::with_suffix(value, IntSuffix::I128)),
            Span::dummy(),
        ));
        let goal = translator.translate_expr(&literal).unwrap();
        f.body = Some(FunctionBody::Expr(literal));
        let mut registry = RefinementReflectionRegistry::new();
        let reflected = try_reflect_function(f).unwrap();
        assert_eq!(reflected.body_smtlib.as_str(), expected);
        registry.register(reflected).unwrap();
        assert!(registry.open_entry_drops().is_empty());
        let block = registry.to_smtlib_block();
        let premises = Solver::new();
        premises.load_smtlib2(block.as_str()).unwrap();
        assert_eq!(premises.check(), SatResult::Sat);
        let solver = Solver::new();
        let query = format!(
            "{block}\n(assert (not (and (= (signed_slot 0) {expected}) (= {goal} {expected}))))"
        );
        solver.load_smtlib2(query.as_str()).unwrap();
        assert_eq!(solver.check(), SatResult::Unsat);

        f.body = Some(FunctionBody::Expr(Expr::literal(Literal::int(
            value,
            Span::dummy(),
        ))));
        if let Some(entry) = try_reflect_function(f) {
            let mut legacy = RefinementReflectionRegistry::new();
            legacy.register(entry).unwrap();
            assert!(legacy.to_smtlib_block().as_str().is_empty());
        }
    }
}

#[test]
fn direct_precondition_and_reflected_predicate_select_the_same_side() {
    let high = "340282366920938463463374607431768211455u128";
    for (op, valid) in [(">", true), ("<", false)] {
        let source = format!(
            "fn demand(x: UInt128) -> UInt128 requires x {op} 1u128 {{ x }}
             fn caller() -> UInt128 {{ demand({high}) }}
             fn predicate(x: UInt128) -> Bool {{ {high} {op} x }}"
        );
        let module = FastParser::new()
            .parse_module_str(&source, FileId::new(0))
            .unwrap();
        let ItemKind::Function(caller) = &module.items[1].kind else {
            panic!()
        };
        let ItemKind::Function(predicate) = &module.items[2].kind else {
            panic!()
        };

        let table = VCGenerator::build_module_contract_table(&module);
        let mut generator = VCGenerator::new().with_symbol_table(table);
        let vcs = generator.generate_body_obligation_vcs(caller);
        assert_eq!(vcs.len(), 1);
        assert_eq!(
            generator.obligation_meta(0).unwrap().kind,
            VCKind::Precondition
        );
        let ctx = Context::new();
        let outcome = HoareZ3Verifier::new(&ctx)
            .verify_labeled_formula(&vcs[0].formula)
            .unwrap();
        assert_eq!(outcome.valid, valid);
        assert_eq!(outcome.failed_labels.contains(&0), !valid);

        let mut registry = RefinementReflectionRegistry::new();
        registry
            .register(try_reflect_function(predicate).unwrap())
            .unwrap();
        let block = registry.to_smtlib_block();
        let input = format!("{block}\n(assert (not (predicate 1)))");
        let solver = Solver::new();
        solver.load_smtlib2(input.as_str()).unwrap();
        assert_eq!(
            solver.check(),
            if valid {
                SatResult::Unsat
            } else {
                SatResult::Sat
            }
        );
    }
}
