//! Actual meta evaluation must preserve values and report attempted failures.
use super::*;
use crate::meta::{ConstValue, MetaContext, MetaError};
use verum_ast::decl::{FunctionBody, ItemKind};
use verum_ast::expr::{Expr, ExprKind};
use verum_common::{Maybe, Text};
use verum_fast_parser::Parser;

fn evaluate_body(source: &str) -> Result<ConstValue, MetaError> {
    let module = Parser::new(source).parse_module().unwrap();
    let ItemKind::Function(function) = &module.items[0].kind else {
        panic!("fixture must parse as a function");
    };
    assert!(function.is_meta);
    let Maybe::Some(FunctionBody::Block(block)) = &function.body else {
        panic!("fixture must have a block body");
    };
    let mut context = MetaContext::new();
    let expression = Expr::new(ExprKind::Block(block.clone()), block.span);
    let lowered = context.ast_expr_to_meta_expr(&expression)?;
    context.eval_meta_expr(&lowered)
}

#[test]
fn parenthesized_meta_expressions_preserve_value_and_exact_error() {
    assert_eq!(
        evaluate_body("meta fn probe() -> Int { ((2 + 5) * 6) }").unwrap(),
        ConstValue::Int(42)
    );
    assert!(matches!(
        evaluate_body("meta fn probe() -> Int { 1 / (1 - 1) }"),
        Err(MetaError::DivisionByZero)
    ));
}

#[test]
fn unsupported_evaluation_is_not_an_implicit_quote() {
    for source in [
        "meta fn probe() { async { 42 } }",
        "meta fn probe() { [42; 2] }",
        "meta fn probe() { let mut a = 1; let mut b = 2; (a, b) = (2, 3); a }",
    ] {
        assert!(
            matches!(
                evaluate_body(source),
                Err(MetaError::MetaEvaluationFailed { .. })
            ),
            "unsupported evaluation must refuse: {source}"
        );
    }
    assert!(matches!(
        evaluate_body("meta fn probe() { quote { 1 / 0 } }"),
        Ok(ConstValue::Expr(Expr {
            kind: ExprKind::Quote { .. },
            ..
        }))
    ));
    assert!(matches!(
        evaluate_body("meta fn probe() -> Int { true / 2 }"),
        Err(MetaError::Other(_))
    ));
    assert!(matches!(
        evaluate_body("meta fn probe() { let mut value = 1; value += 1; value }"),
        Err(MetaError::Other(_))
    ));
}

#[test]
fn zero_argument_phase_reports_all_errors_and_preserves_explicit_quote() {
    const CHILD: &str = "VERUM_TEST_META_EVALUATION_FAILURES_CHILD";
    if std::env::var_os(CHILD).is_none() {
        let thread = std::thread::current();
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                thread.name().unwrap(),
                "--nocapture",
                "--test-threads=1",
            ])
            .env(CHILD, "1")
            .env_remove("VERUM_META_ENGINE")
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        assert!(String::from_utf8_lossy(&output.stdout).contains("META_FAILURE_PHASE_CHECKED"));
        return;
    }
    for (source, fails) in [
        ("meta fn probe() -> Int { ((2 + 5) * 6) }", false),
        ("meta fn probe() { quote { 1 / 0 } }", false),
        ("meta fn probe() -> Int { 1 / (1 - 1) }", true),
        ("meta fn probe() -> Int { true / 2 }", true),
        ("meta fn probe() { async { 42 } }", true),
        ("meta fn probe() { [42; 2] }", true),
        (
            "meta fn probe() { let mut value = 1; value += 1; value }",
            true,
        ),
        (
            "meta fn probe() { let mut a = 1; let mut b = 2; (a, b) = (2, 3); a }",
            true,
        ),
    ] {
        let module = Parser::new(source).parse_module().unwrap();
        let mut session = Session::new(Default::default());
        let mut pipeline = CompilationPipeline::new(&mut session);
        let owner = Text::from("fixture.meta_failures");
        pipeline
            .register_meta_declarations(&owner, &module)
            .unwrap();
        let result = pipeline.phase_meta_evaluation(&module, &owner);
        assert_eq!(result.is_err(), fails, "{source}: {result:?}");
        assert_eq!(
            pipeline.session.error_count(),
            usize::from(fails),
            "{source}"
        );
    }
    println!("META_FAILURE_PHASE_CHECKED");
}

#[test]
fn platform_compile_time_intrinsics_and_source_location_meta_fns_evaluate_and_fail_closed() {
    let eval_with_target = |source: &str, target: verum_ast::cfg::TargetConfig| -> Result<ConstValue, MetaError> {
        let module = Parser::new(source).parse_module().unwrap();
        let ItemKind::Function(function) = &module.items[0].kind else {
            panic!("fixture must parse as a function");
        };
        let Maybe::Some(FunctionBody::Block(block)) = &function.body else {
            panic!("fixture must have a block body");
        };
        let mut context = MetaContext::new();
        context.target_config = target;
        context.current_module = Text::from("core.intrinsics.platform");
        let expression = Expr::new(ExprKind::Block(block.clone()), block.span);
        let lowered = context.ast_expr_to_meta_expr(&expression)?;
        context.eval_meta_expr(&lowered)
    };

    // Positive: non-host target config proves target_config is consulted (never host cfg!).
    let mut linux_riscv = verum_ast::cfg::TargetConfig::host();
    linux_riscv.target_os = Text::from("linux");
    linux_riscv.target_arch = Text::from("riscv64");
    linux_riscv.target_pointer_width = Text::from("64");
    linux_riscv.target_endian = Text::from("little");
    linux_riscv.debug_assertions = true;

    assert_eq!(
        eval_with_target(r#"public meta fn is_debug() -> Bool { @intrinsic("is_debug") }"#, linux_riscv.clone()).unwrap(),
        ConstValue::Bool(true)
    );
    assert_eq!(
        eval_with_target(r#"public meta fn is_release() -> Bool { @intrinsic("is_release") }"#, linux_riscv.clone()).unwrap(),
        ConstValue::Bool(false)
    );
    assert_eq!(
        eval_with_target(r#"public meta fn target_os() -> UInt8 { @intrinsic("target_os") }"#, linux_riscv.clone()).unwrap(),
        ConstValue::UInt(1)
    );
    assert_eq!(
        eval_with_target(r#"public meta fn target_arch() -> UInt8 { @intrinsic("target_arch") }"#, linux_riscv.clone()).unwrap(),
        ConstValue::UInt(3)
    );
    assert_eq!(
        eval_with_target(r#"public meta fn target_pointer_width() -> UInt32 { @intrinsic("target_pointer_width") }"#, linux_riscv.clone()).unwrap(),
        ConstValue::UInt(64)
    );
    assert_eq!(
        eval_with_target(r#"public meta fn target_is_little_endian() -> Bool { @intrinsic("target_is_little_endian") }"#, linux_riscv.clone()).unwrap(),
        ConstValue::Bool(true)
    );

    // Positive: source-location meta fns from core/base/panic.vr.
    assert!(matches!(
        eval_with_target("public meta fn file() -> Text { @file }", linux_riscv.clone()).unwrap(),
        ConstValue::Text(_)
    ));
    assert!(matches!(
        eval_with_target("public meta fn line() -> Int { @line }", linux_riscv.clone()).unwrap(),
        ConstValue::Int(_)
    ));
    assert!(matches!(
        eval_with_target("public meta fn column() -> Int { @column }", linux_riscv.clone()).unwrap(),
        ConstValue::Int(_)
    ));
    assert!(matches!(
        eval_with_target(
            "public meta fn current_location() -> Location { Location { file: @file, line: @line, column: @column } }",
            linux_riscv.clone()
        ).unwrap(),
        ConstValue::Tuple(fields) if fields.len() == 3
    ));

    // Negative controls: runtime/unknown intrinsics, wrong arity, and invalid
    // target configuration must all still fail closed.
    for bad in [
        r#"public meta fn bad() -> UInt64 { @intrinsic("rdtsc") }"#,
        r#"public meta fn bad() -> Bool { @intrinsic("does_not_exist") }"#,
        r#"public meta fn bad() -> Bool { @intrinsic() }"#,
        r#"public meta fn bad() -> Bool { @intrinsic("is_debug", 1) }"#,
        r#"public meta fn bad() -> Text { @file(1) }"#,
    ] {
        assert!(
            matches!(
                eval_with_target(bad, linux_riscv.clone()),
                Err(MetaError::MetaEvaluationFailed { .. })
            ),
            "must fail closed: {bad}"
        );
    }

    let mut bad_target = linux_riscv.clone();
    bad_target.target_pointer_width = Text::from("0");
    assert!(matches!(
        eval_with_target(r#"public meta fn w() -> UInt32 { @intrinsic("target_pointer_width") }"#, bad_target),
        Err(MetaError::MetaEvaluationFailed { .. })
    ));
    let mut bad_endian = linux_riscv;
    bad_endian.target_endian = Text::from("middle");
    assert!(matches!(
        eval_with_target(r#"public meta fn e() -> Bool { @intrinsic("target_is_little_endian") }"#, bad_endian),
        Err(MetaError::MetaEvaluationFailed { .. })
    ));
}
