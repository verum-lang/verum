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
    check_source_in("choices", "choices", source)
}

fn check_source_in(cog: &str, module: &str, source: &str) -> verum_ast::Module {
    let mut ast = Parser::new(source).parse_module().unwrap();
    let mut checker = verum_types::TypeChecker::new();
    checker.set_current_cog(cog);
    checker.set_current_module_path(module);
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

#[test]
fn a_stale_numeric_selection_cannot_fall_back_to_the_same_spelling() {
    use verum_ast::{FunctionBody, ItemKind};
    let source = r#"
        module choices;
        implement Float64 { public fn keep(self) -> Float64 { self } }
        public fn probe(x: Float64) -> Float64 { x.keep() }
    "#;
    let ast = check_source(source);
    let compile = |ast: &verum_ast::Module| {
        VbcCodegen::with_config(CodegenConfig::new("choices").with_strict_codegen())
            .compile_module(ast)
    };
    compile(&ast).unwrap();
    // Only Float64.keep exists. A stale selection must also be rejected
    // when Float.keep itself is absent and the binding spells Float64.
    for (change_module, normalized) in [(false, false), (true, false), (false, true)] {
        let mut altered = ast.clone();
        let ItemKind::Function(function) = &mut altered.items.last_mut().unwrap().kind else {
            panic!("probe")
        };
        let Some(FunctionBody::Block(body)) = &mut function.body else {
            panic!("probe body")
        };
        let call = body.expr.as_mut().unwrap();
        let call_span = call.span;
        let Some(ResolvedCallTarget::StaticCall {
            qualified_name,
            source_method: Some((owner, site)),
            ..
        }) = &mut call.resolved_call_target
        else {
            panic!("missing checked source")
        };
        assert_ne!(*site, call_span);
        assert_eq!(owner.as_str(), "choices");
        if normalized {
            *qualified_name = "Float.keep".into();
        }
        if change_module {
            *owner = "other".into();
        } else {
            *site = call_span;
        }
        let error =
            compile(&altered).expect_err("stale checked source must not become a lookup by name");
        assert!(
            matches!(
                error.kind,
                verum_vbc::codegen::CodegenErrorKind::InvalidSourceSignature(_)
            ),
            "{error}"
        );
    }
}

#[test]
fn a_checked_numeric_declaration_without_a_body_keeps_the_primitive_operation() {
    use verum_ast::{FunctionBody, ItemKind};
    let source = r#"
        module core.base.primitives;
        implement Float { public fn abs(self) -> Float; }
        public fn probe(x: Float) -> Float { x.abs() }
    "#;
    let ast = check_source_in("core", "core.base.primitives", source);
    let ItemKind::Function(function) = &ast.items.last().unwrap().kind else {
        panic!("probe")
    };
    let Some(FunctionBody::Block(body)) = &function.body else {
        panic!("probe body")
    };
    let call = body.expr.as_ref().unwrap();
    let Some(ResolvedCallTarget::StaticCall {
        source_method: Some((owner, _)),
        ..
    }) = call.resolved_call_target()
    else {
        panic!(
            "missing checked bodyless declaration: {:?}",
            call.resolved_call_target()
        )
    };
    assert_eq!(owner.as_str(), "core.base.primitives");
    let module =
        VbcCodegen::with_config(CodegenConfig::new("core.base.primitives").with_strict_codegen())
            .compile_module(&ast)
            .unwrap();
    let restored = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for image in [module, restored] {
        let probe = image
            .find_function_by_name("core.base.primitives.probe")
            .unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        for (input, expected) in [(-0.0, 0.0_f64), (-3.0, 3.0)] {
            let value = vm
                .execute_function_with_args(probe, &[Value::from_f64(input)])
                .unwrap();
            assert_eq!(value.as_f64().to_bits(), expected.to_bits());
        }
    }
}

#[test]
fn a_normalized_receiver_spelling_does_not_replace_the_selected_source() {
    use verum_ast::{FunctionBody, ItemKind};
    let source = r#"
        module choices;
        implement Float { public fn keep(self) -> Int { 17 } }
        implement Float64 { public fn keep(self) -> Int { 43 } }
        public fn probe(x: Float64) -> Int { (x + x).keep() }
    "#;
    let mut ast = check_source(source);
    let ItemKind::Function(function) = &mut ast.items.last_mut().unwrap().kind else {
        panic!("probe")
    };
    let Some(FunctionBody::Block(body)) = &mut function.body else {
        panic!("probe body")
    };
    let call = body.expr.as_mut().unwrap();
    let Some(ResolvedCallTarget::StaticCall {
        qualified_name,
        source_method: Some(_),
        ..
    }) = &mut call.resolved_call_target
    else {
        panic!("checked source")
    };
    // The fallback in the type checker can spell the family with the
    // receiver's normalized name. Its declaration site is still authoritative.
    assert_eq!(qualified_name.as_str(), "Float64.keep");
    *qualified_name = "Float.keep".into();
    let module = VbcCodegen::with_config(CodegenConfig::new("choices").with_strict_codegen())
        .compile_module(&ast)
        .unwrap();
    let restored = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for image in [module, restored] {
        let id = image.find_function_by_name("choices.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        assert_eq!(
            vm.execute_function_with_args(id, &[Value::from_f64(1.0)])
                .unwrap()
                .try_as_i64(),
            Some(43)
        );
    }
}

#[test]
fn unit_local_bootstrap_stub_yields_to_real_scalar_declaration_and_rejects_stale_stub() {
    use verum_vbc::codegen::{CodegenErrorKind, ItemFailurePolicy};
    use verum_vbc::module::FunctionId;
    use verum_vbc::stub_ranges::STAGE1_BASE;

    let source = r#"
        module core.base.primitives;
        implement Float {
            public fn keep(self) -> Float { self + 0.0 }
        }
        public fn probe(x: Float) -> Float { (x + x).keep() }
    "#;
    let ast = check_source_in("core", "core.base.primitives", source);

    // Stage 1: build the bootstrap declaration archive carrying Float.keep's
    // source signature, then map its function registry entries to a Stage-1
    // forward stub ID (mirroring `stdlib_bootstrap`'s pre-registration pass).
    let mut bootstrap = VbcCodegen::with_config(CodegenConfig::new("core.base"));
    let provider = bootstrap.compile_module(&ast).unwrap();
    let mut stub_registry = bootstrap.export_functions();
    let stub_id = FunctionId(STAGE1_BASE - 7);
    for (name, info) in stub_registry.iter_mut() {
        if name == "Float.keep" || name == "core.base.primitives.Float.keep" {
            info.id = stub_id;
        }
    }

    // Positive control: unit-local compilation imports the Stage-1 forward stub
    // first, then collects the real local declaration and compiles bodies.
    // The superseded unit-local stub must not collide with the real local ID.
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("core.base").with_strict_codegen());
    cg.import_functions(&stub_registry);
    cg.import_bootstrap_nominal_dependencies(&[&ast], &[&provider])
        .unwrap();
    cg.collect_owned_unit_declarations(&[("core.base", &ast)])
        .unwrap();
    cg.compile_owned_unit_items(&[("core.base", &ast)], ItemFailurePolicy::Strict)
        .unwrap();
    let compiled = cg.finalize_module_from_state().unwrap();
    let restored = deserialize_module_validated(&serialize_module(&compiled).unwrap()).unwrap();
    for image in [compiled, restored] {
        let probe = image
            .find_function_by_name("core.base.primitives.probe")
            .unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        let zero = vm
            .execute_function_with_args(probe, &[Value::from_f64(-0.0)])
            .unwrap();
        assert_eq!(zero.as_f64().to_bits(), 0.0_f64.to_bits());
        let val = vm
            .execute_function_with_args(probe, &[Value::from_f64(-1.25)])
            .unwrap();
        assert_eq!(val.as_f64().to_bits(), (-2.5_f64).to_bits());
    }

    // Negative control: if the real local file moved Float.keep to a different
    // span, skipping the superseded local stub must NOT silently rebind to the
    // moved body — checked_scalar_member must still fail closed.
    let shifted_source = r#"
        module core.base.primitives;
        // padding shifts Float.keep to a distinct source byte range
        implement Float {
            public fn keep(self) -> Float { self }
        }
        public fn probe(x: Float) -> Float { (x + x).keep() }
    "#;
    let mut shifted_ast = check_source_in("core", "core.base.primitives", shifted_source);
    // Point probe's checked source_method at the stale bootstrap stub's span.
    let stale_span = provider
        .functions
        .iter()
        .find(|f| {
            provider
                .get_string(f.name)
                .is_some_and(|n| n.ends_with("Float.keep"))
        })
        .and_then(|f| f.source_signature.as_deref())
        .map(|sig| sig.span)
        .expect("provider Float.keep signature");
    if let verum_ast::ItemKind::Function(function) = &mut shifted_ast.items.last_mut().unwrap().kind
        && let Some(verum_ast::FunctionBody::Block(body)) = &mut function.body
        && let Some(call) = body.expr.as_mut()
        && let Some(ResolvedCallTarget::StaticCall {
            source_method: Some((_, span)),
            ..
        }) = &mut call.resolved_call_target
    {
        *span = stale_span;
    } else {
        panic!("expected checked call in shifted probe");
    }

    let mut stale_cg =
        VbcCodegen::with_config(CodegenConfig::new("core.base").with_strict_codegen());
    stale_cg.import_functions(&stub_registry);
    stale_cg
        .import_bootstrap_nominal_dependencies(&[&shifted_ast], &[&provider])
        .unwrap();
    stale_cg
        .collect_owned_unit_declarations(&[("core.base", &shifted_ast)])
        .unwrap();
    let err = stale_cg
        .compile_owned_unit_items(&[("core.base", &shifted_ast)], ItemFailurePolicy::Strict)
        .expect_err("stale unit-local stub must not substitute for a moved local declaration");
    assert!(
        matches!(err.kind, CodegenErrorKind::InvalidSourceSignature(ref msg) if msg.contains("no unique scalar implementation")),
        "unexpected error: {err:?}"
    );
}
