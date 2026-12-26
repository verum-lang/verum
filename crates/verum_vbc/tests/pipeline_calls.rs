//! Pipelines invoke callable values via the same ABI as ordinary callbacks.
#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::{
    Instruction,
    bytecode::decode_instructions,
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
};

fn run(source: &str, expected: i64, indirect_calls: usize) {
    run_checked(source, expected, indirect_calls, |_| {});
}

fn run_checked(source: &str, expected: i64, indirect_calls: usize, check: impl Fn(&[Instruction])) {
    let parsed = Parser::new(source).parse_module().unwrap();
    let config = CodegenConfig::new("pipes").with_strict_codegen();
    let module = VbcCodegen::with_config(config)
        .compile_module(&parsed)
        .unwrap();
    let entry = module.find_function_by_name("pipes.run").unwrap();
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for image in [module, wire] {
        let f = image.get_function(entry).unwrap();
        let start = f.bytecode_offset as usize;
        let body = decode_instructions(&image.bytecode[start..start + f.bytecode_length as usize])
            .unwrap();
        assert!(
            !body
                .iter()
                .any(|op| matches!(op, Instruction::Push { .. } | Instruction::CallR { .. })),
            "{body:?}"
        );
        // A mutable captured binding also emits two-argument getter/setter
        // calls. The pipeline itself supplies exactly one argument.
        let calls = body.iter().filter(|op| {
            matches!(op,
                Instruction::CallClosure { args, .. } | Instruction::CallClosureTyped { args, .. }
                    if args.count == 1
            )
        });
        assert_eq!(calls.count(), indirect_calls, "{body:?}");
        check(&body);
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        assert_eq!(
            vm.execute_function(entry).unwrap().try_as_i64(),
            Some(expected)
        );
    }
}

#[test]
fn local_callback_shadows_the_named_function() {
    run(
        r#"module pipes;
        fn adjust(x: Int) -> Int { x - 100 }
        fn run() -> Int {
            let offset = 7;
            let adjust = |x: Int| x + offset;
            3 |> adjust
        }"#,
        10,
        1,
    );
}

#[test]
fn captured_closure_and_direct_function_chain() {
    run(
        r#"module pipes;
        fn twice(x: Int) -> Int { x * 2 }
        fn run() -> Int {
            let offset = 7;
            3 |> (|x: Int| x + offset) |> twice
        }"#,
        20,
        1,
    );
}

#[test]
fn receiver_is_evaluated_once_before_selecting_the_callback() {
    run(
        r#"module pipes;
        fn run() -> Int {
            let mut n = 1;
            let result = ({ n = n + 1; n }) |> ({ n = n * 10; |x: Int| x + n });
            result * 100 + n
        }"#,
        2220,
        1,
    );
}

#[test]
fn rhs_cannot_retroactively_change_a_local_input() {
    run(
        r#"module pipes;
        fn run() -> Int {
            let mut n = 3;
            let result = n |> ({ n = 8; |x: Int| x + 1 });
            result * 10 + n
        }"#,
        48,
        1,
    );
}

#[test]
fn named_target_supplies_its_own_declared_default() {
    use verum_ast::{Expr, FunctionParamKind, ItemKind, Literal};
    let source = "module pipes; fn combine(x: Int, y: Int) -> Int { x + y } fn run() -> Int { 3 |> combine }";
    let mut ast = Parser::new(source).parse_module().unwrap();
    // Model an existing declaration with a retained default independently
    // of the parser's surface syntax for parameter defaults.
    let function = ast
        .items
        .iter_mut()
        .find_map(|item| match &mut item.kind {
            ItemKind::Function(f) if f.name.as_str() == "combine" => Some(f),
            _ => None,
        })
        .expect("declaration of combine");
    let site = function.params[1].span;
    let FunctionParamKind::Regular { default_value, .. } = &mut function.params[1].kind else {
        panic!()
    };
    *default_value = Some(Expr::literal(Literal::int(4, site)));
    let module = VbcCodegen::with_config(CodegenConfig::new("pipes").with_strict_codegen())
        .compile_module(&ast)
        .unwrap();
    let entry = module.find_function_by_name("pipes.run").unwrap();
    let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
    assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(7));
}

#[test]
fn pipeline_does_not_drop_a_required_argument_or_invent_a_unit_slot() {
    use verum_vbc::codegen::CodegenErrorKind;
    for (declaration, target, required) in [
        ("fn skip() -> Int { 42 }", "skip", 0),
        ("fn combine(x: Int, y: Int) -> Int { x + y }", "combine", 2),
        ("", "(|x: Int, y: Int| x + y)", 2),
        ("", "(|| 42)", 0),
    ] {
        let source = format!("module pipes; {declaration} fn run() -> Int {{ 3 |> {target} }}");
        let parsed = Parser::new(&source).parse_module().unwrap();
        let error = VbcCodegen::with_config(CodegenConfig::new("pipes").with_strict_codegen())
            .compile_module(&parsed)
            .err()
            .expect("pipeline arity mismatch");
        assert!(
            matches!(error.kind,CodegenErrorKind::WrongArgumentCount { expected,found:1,.. } if expected == required),
            "{source}: {error:?}"
        );
        let span = error.span.unwrap();
        assert_eq!(
            source[span.start as usize..span.end as usize].trim_matches(['(', ')']),
            target.trim_matches(['(', ')'])
        );
    }
}

#[test]
fn checked_paths_beat_same_named_values_and_stale_pins_are_errors() {
    use verum_ast::{ExprKind, FunctionBody, ItemKind, expr::ResolvedCallTarget};
    let source = r#"module pipes;
        fn adjust(x: Int) -> Int { x + 20 }
        fn run() -> Int {
            let adjust = |x: Int| x - 200;
            3 |> adjust
        }"#;
    for owner in ["pipes", "missing"] {
        let mut ast = Parser::new(source).parse_module().unwrap();
        let ItemKind::Function(run) = &mut ast.items.last_mut().unwrap().kind else {
            panic!()
        };
        let Some(FunctionBody::Block(block)) = &mut run.body else {
            panic!()
        };
        let ExprKind::Pipeline { right, .. } = &mut block.expr.as_mut().unwrap().kind else {
            panic!()
        };
        right.set_resolved_call_target(ResolvedCallTarget::StaticCall {
            qualified_name: format!("{owner}.adjust").into(),
            source_method: None,
            type_prefix_receiver: false,
            resolver_pinned: true,
        });
        let result = VbcCodegen::with_config(CodegenConfig::new("pipes").with_strict_codegen())
            .compile_module(&ast);
        if owner == "missing" {
            let error = result.expect_err("a missing pinned target cannot fall back to the local");
            assert_eq!(
                error.undefined_function_name(),
                Some("missing.adjust"),
                "{error:?}"
            );
        } else {
            let module = result.unwrap();
            let entry = module.find_function_by_name("pipes.run").unwrap();
            let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
            assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(23));
        }
    }
}

// An integer dereferences to itself in the VM. The returned number alone
// cannot show that a typed call actually received a reference.
fn assert_borrow_before_callback(body: &[Instruction]) {
    use verum_vbc::TypeRef;
    let (site, argument) = body
        .iter()
        .enumerate()
        .find_map(|(index, op)| match op {
            Instruction::CallClosureTyped {
                args,
                type_ref: TypeRef::Function { params, .. },
                ..
            } if args.count == 1 && matches!(params.first(), Some(TypeRef::Reference { .. })) => {
                Some((index, args.start))
            }
            _ => None,
        })
        .expect("one typed call through a shared reference");
    let mut value = argument;
    for (index, op) in body[..site].iter().enumerate().rev() {
        match op {
            Instruction::Mov { dst, src } if *dst == value => value = *src,
            Instruction::Ref { dst, .. } if *dst == value => {
                assert!(
                    !body[..index]
                        .iter()
                        .any(|op| matches!(op, Instruction::NewClosure { .. })),
                    "{body:?}"
                );
                return;
            }
            _ => {}
        }
    }
    panic!("missing reference producer for {argument:?}: {body:?}");
}

#[test]
fn explicitly_borrowing_callbacks_receive_a_reference() {
    for source in [
        "module pipes; fn run() -> Int { let x = 3; x |> (|v: &Int| *v) }",
        "module pipes; fn run() -> Int { 3 |> (|v: &Int| *v) }",
        "module pipes; fn run() -> Int { let x = 3; x |> ({ |v: &Int| *v }) }",
    ] {
        run_checked(source, 3, 1, assert_borrow_before_callback);
    }
}

#[test]
fn both_callback_branches_require_the_same_input_borrow() {
    for (x, expected) in [(3, 3), (0, 1)] {
        let source = format!(
            "module pipes; fn run() -> Int {{ let x = {x}; x |> (if x > 0 {{ |v: &Int| *v }} else {{ |v: &Int| *v + 1 }}) }}"
        );
        run_checked(&source, expected, 1, assert_borrow_before_callback);
    }
}

#[test]
fn a_block_local_callback_cannot_authorize_a_late_implicit_borrow() {
    use verum_vbc::codegen::CodegenErrorKind;
    let target = "({ let scoped = |v: &Int| *v; scoped })";
    for outer in ["", "let scoped = |v: Int| v;"] {
        let source =
            format!("module pipes; fn run() -> Int {{ let x = 3; {outer} x |> {target} }}");
        let parsed = Parser::new(&source).parse_module().unwrap();
        let error = VbcCodegen::with_config(CodegenConfig::new("pipes").with_strict_codegen())
            .compile_module(&parsed)
            .expect_err("an implicit borrow must be known before evaluating the callable");
        assert!(
            matches!(&error.kind, CodegenErrorKind::InvalidSourceSignature(reason)
            if reason.contains("known reference")),
            "{error:?}"
        );
        let span = error.span.unwrap();
        assert_eq!(&source[span.start as usize..span.end as usize], target);
    }
    // The same callable is safe when the argument already carries a reference.
    run_checked(
        "module pipes; fn run() -> Int { let x = 3; let y = &x; y |> ({ let scoped = |v: &Int| *v; scoped }) }",
        3,
        1,
        assert_borrow_before_callback,
    );
}
