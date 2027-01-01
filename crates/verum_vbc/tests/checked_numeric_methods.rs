#![cfg(feature = "codegen")]

use verum_ast::{
    Expr, ExprKind, Span,
    expr::ResolvedCallTarget,
    visitor::{IterativeCallbacks, VisitControl, traverse_item_iteratively},
};
use verum_common::{List, Text};
use verum_fast_parser::Parser;
use verum_vbc::{
    Value,
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
};

#[derive(Default)]
struct Choices(List<(Text, Span)>);

impl IterativeCallbacks for Choices {
    fn enter_expr(&mut self, expr: &Expr) -> VisitControl {
        if let ExprKind::MethodCall { method, .. } = &expr.kind
            && method.name.as_str() == "keep"
        {
            let Some(ResolvedCallTarget::StaticCall {
                qualified_name,
                source_method: Some((module, site)),
                type_prefix_receiver: false,
                ..
            }) = expr.resolved_call_target()
            else {
                panic!(
                    "missing checked declaration: {:?}",
                    expr.resolved_call_target()
                );
            };
            assert_eq!(module.as_str(), "choices");
            self.0.push((qualified_name.clone(), *site));
        }
        VisitControl::Descend
    }
}

fn check_source(source: &str) -> verum_ast::Module {
    let mut ast = Parser::new(source).parse_module().unwrap();
    let mut checker = verum_types::TypeChecker::new();
    checker.set_current_cog("choices");
    checker.set_current_module_path("choices");
    checker.register_primitives();
    checker.register_builtins();
    let mut errors = checker.with_prepared_module(&ast, |c| {
        let body_errors = c.check_prepared_module_bodies(&ast);
        assert!(body_errors.is_empty(), "{body_errors:?}");
    });
    errors.extend(checker.take_deferred_errors());
    assert!(errors.is_empty(), "{errors:?}");
    assert!(
        checker.diagnostic_sources().is_empty(),
        "{:?}",
        checker.diagnostic_sources()
    );
    checker.commit_resolved_call_targets(&mut ast);

    ast
}

#[test]
fn computed_floats_keep_the_checked_method_when_the_carrier_is_shared() {
    // IEEE addition of +0 clears the sign of -0. Returning self preserves it.
    // Use an ordinary user method so no primitive-name intercept can supply the result.
    let plain_impl = "implement Float { public fn keep(self) -> Float { self + 0.0 } }";
    let sized_impl = "implement Float64 { public fn keep(self) -> Float64 { self } }";
    for (first, second) in [(plain_impl, sized_impl), (sized_impl, plain_impl)] {
        let source = format!(
            r#"
            module choices;
            {first}
            {second}
            public fn plain(x: Float) -> Float {{ (x + x).keep() }}
            public fn sized(x: Float64) -> Float64 {{ (x + x).keep() }}
        "#
        );
        let ast = check_source(&source);
        let mut choices = Choices::default();
        for item in &ast.items {
            choices = traverse_item_iteratively(choices, item).unwrap();
        }
        assert_eq!(choices.0.len(), 2);
        for ((name, span), (expected, block)) in choices
            .0
            .iter()
            .zip([("Float.keep", plain_impl), ("Float64.keep", sized_impl)])
        {
            assert_eq!(name.as_str(), expected);
            let start = source.find(block).unwrap();
            assert!(
                span.start < span.end
                    && start <= span.start as usize
                    && span.end as usize <= start + block.len(),
                "{name} selected {span:?}"
            );
        }
        let module = VbcCodegen::with_config(CodegenConfig::new("choices").with_strict_codegen())
            .compile_module(&ast)
            .unwrap();
        let restored = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
        for image in [module, restored] {
            let plain = image.find_function_by_name("choices.plain").unwrap();
            let sized = image.find_function_by_name("choices.sized").unwrap();
            let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
            for (id, zero) in [(plain, 0.0_f64), (sized, -0.0_f64)] {
                for (input, expected) in [(-0.0, zero), (-1.25, -2.5)] {
                    let result = vm
                        .execute_function_with_args(id, &[Value::from_f64(input)])
                        .unwrap();
                    assert_eq!(
                        result.as_f64().to_bits(),
                        expected.to_bits(),
                        "{first} / {id:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn checked_numeric_result_supplies_the_next_receivers_layout() {
    // Both receiver families share the same physical argument slot.
    // The returned owner, its fields and the next receiver differ.
    let source = r#"
        module choices;
        public type One is { number: Int };
        public type Two is { pad: Int, number: Int };
        implement One { public fn score(self) -> Int { self.number } }
        implement Two { public fn score(self) -> Int { self.number } }
        implement Float { public fn keep(self) -> One { One { number: 17 } } }
        implement Float64 { public fn keep(self) -> Two { Two { pad: 77, number: 43 } } }
        public fn chain(x: Float, y: Float64) -> Int {
            (x + x).keep().score() * 100 + (x + y).keep().score()
        }
    "#;
    let ast = check_source(source);
    let mut choices = Choices::default();
    for item in &ast.items {
        choices = traverse_item_iteratively(choices, item).unwrap();
    }
    let names: List<_> = choices.0.iter().map(|(name, _)| name.as_str()).collect();
    assert_eq!(names.as_slice(), &["Float.keep", "Float64.keep"]);
    let module = VbcCodegen::with_config(CodegenConfig::new("choices").with_strict_codegen())
        .compile_module(&ast)
        .unwrap();
    let restored = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for image in [module, restored] {
        let chain = image.find_function_by_name("choices.chain").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        for _ in 0..2 {
            let value = vm
                .execute_function_with_args(chain, &[Value::from_f64(2.0), Value::from_f64(3.0)])
                .unwrap();
            assert_eq!(value.try_as_i64(), Some(1743));
        }
    }
}
