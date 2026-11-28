#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::codegen::{CodegenConfig, CodegenErrorKind, CodegenResult, VbcCodegen};
use verum_vbc::module::{FunctionDescriptor, VbcModule};
use verum_vbc::types::{TypeId, TypeRef};

fn compile(source: &str) -> VbcModule {
    lower(source).expect("compile")
}

fn lower(source: &str) -> CodegenResult<VbcModule> {
    let ast = Parser::new(source).parse_module().expect("parse");
    VbcCodegen::with_config(CodegenConfig::new("callable")).compile_module(&ast)
}

fn nominal(module: &VbcModule, name: &str) -> TypeRef {
    let desc = module
        .types
        .iter()
        .find(|t| module.get_string(t.name) == Some(name))
        .expect(name);
    TypeRef::Concrete(desc.id)
}

fn closures(module: &VbcModule) -> verum_common::List<&FunctionDescriptor> {
    module
        .functions
        .iter()
        .filter(|f| {
            module
                .get_string(f.name)
                .is_some_and(|n| n.contains("$closure$"))
        })
        .collect()
}

#[test]
fn a_callback_carried_through_a_sum_keeps_its_original_producer() {
    let module = compile(r#"
        type Choice<T> is Empty | Hold(T);
        fn seven() -> Int { 7 }
        fn invoke(callback: fn() -> Int) -> Choice<fn() -> Int> {
            callback();
            Choice.Hold(callback)
        }
        fn wrap(callback: fn() -> Int) -> Choice<fn() -> Int> { invoke(callback) }
        fn probe() -> Int {
            match wrap(seven) { Choice.Hold(read) => read(), Choice.Empty => 0 }
        }
    "#);
    let wire = verum_vbc::deserialize::deserialize_module(&verum_vbc::serialize::serialize_module(&module).unwrap()).unwrap();
    for module in [module, wire] {
        let entry = module.find_function_by_name("callable.probe").unwrap();
        let result = verum_vbc::interpreter::Interpreter::new(module.into()).execute_function(entry).unwrap();
        assert_eq!(result.try_as_i64(), Some(7));
    }
}

#[test]
fn annotated_nominal_parameter_reaches_closure_descriptor() {
    let module = compile(
        "type Payload is { value: Int }; fn probe() -> Int { let f = |x: Payload| -> Payload { x }; 0 }",
    );
    let f = closures(&module)[0];
    assert_eq!(f.params[1].type_ref, nominal(&module, "Payload"));
    assert_eq!(f.return_type, nominal(&module, "Payload"));
}

#[test]
fn closure_result_is_inferred_in_its_parameter_scope() {
    let module =
        compile("type Payload is { value: Int }; fn probe() -> Int { let f = |x: Payload| x; 0 }");
    assert_eq!(
        closures(&module)[0].return_type,
        nominal(&module, "Payload")
    );
}

#[test]
fn declared_callable_argument_types_contextualize_lambda_without_adapter_name() {
    let module = compile(
        r#"
type Payload is { value: Int };
type Stage<T> is { value: T };
implement<T> Stage<T> { fn transform<R, F: fn(T) -> R>(self, f: F) -> F { f } }
fn probe(stage: Stage<Payload>) -> Int { let f = stage.transform(|x| x); 0 }
"#,
    );
    let f = closures(&module)[0];
    assert_eq!(f.params[1].type_ref, nominal(&module, "Payload"));
    assert_eq!(f.return_type, nominal(&module, "Payload"));
}

#[test]
fn sibling_closures_keep_distinct_nominal_parameter_and_result_types() {
    let module = compile(
        r#"
type First is { value: Int };
type Second is { value: Int };
fn probe() -> Int { let f = |x: First| x; let g = |x: Second| x; 0 }
"#,
    );
    let fs = closures(&module);
    assert_eq!(fs.len(), 2);
    for (f, name) in fs.iter().zip(["First", "Second"]) {
        assert_eq!(f.params[1].type_ref, nominal(&module, name));
        assert_eq!(f.return_type, nominal(&module, name));
    }
}

#[test]
fn explicit_primitive_closure_signature_remains_exact() {
    let module = compile("fn probe() -> Int { let f = |x: Bool| -> Bool { x }; 0 }");
    let f = closures(&module)[0];
    assert_eq!(f.params[1].type_ref, TypeRef::Concrete(TypeId::BOOL));
    assert_eq!(f.return_type, TypeRef::Concrete(TypeId::BOOL));
}

#[test]
fn contextual_callback_slots_are_independent() {
    let module = compile(
        r#"
type Payload is { value: Int };
type Stage<T> is { value: T };
implement<T> Stage<T> { fn both(self, first: fn(T) -> T, second: fn(Bool) -> Bool) -> Int { 0 } }
fn probe(stage: Stage<Payload>) -> Int { stage.both(|x| x, |x| x) }
"#,
    );
    let fs = closures(&module);
    assert_eq!(fs.len(), 2);
    assert_eq!(fs[0].params[1].type_ref, nominal(&module, "Payload"));
    assert_eq!(fs[1].params[1].type_ref, TypeRef::Concrete(TypeId::BOOL));
    assert_eq!(fs[0].return_type, nominal(&module, "Payload"));
    assert_eq!(fs[1].return_type, TypeRef::Concrete(TypeId::BOOL));
}

#[test]
fn unrelated_same_named_method_cannot_supply_callback_context() {
    let module = compile(
        r#"
type Payload is { value: Int };
type Decoy is { other: Int };
type Stage<T> is { value: T };
type Other is { value: Int };
implement Other { fn transform(self, f: fn(Decoy) -> Decoy) -> Int { 0 } }
implement<T> Stage<T> { fn transform(self, f: fn(T) -> T) -> Int { 0 } }
fn probe(stage: Stage<Payload>) -> Int { stage.transform(|x| x) }
"#,
    );
    let f = closures(&module)[0];
    assert_eq!(f.params[1].type_ref, nominal(&module, "Payload"));
    assert_eq!(f.return_type, nominal(&module, "Payload"));
}

#[test]
fn nested_nominal_annotation_keeps_all_type_arguments() {
    let module = compile(
        r#"
type Payload is { value: Int };
type Envelope<T> is { value: T };
fn probe() -> Int { let f = |x: Envelope<Payload>| x; 0 }
"#,
    );
    let TypeRef::Concrete(base) = nominal(&module, "Envelope") else {
        panic!("nominal")
    };
    let expected = TypeRef::Instantiated {
        base,
        args: vec![nominal(&module, "Payload")],
    };
    let f = closures(&module)[0];
    assert_eq!(f.params[1].type_ref, expected);
    assert_eq!(f.return_type, expected);
}

#[test]
fn reference_annotation_is_preserved_in_parameter_and_result() {
    use verum_vbc::types::{CbgrTier, Mutability};
    let module =
        compile("type Payload is { value: Int }; fn probe() -> Int { let f = |x: &Payload| x; 0 }");
    let expected = TypeRef::Reference {
        inner: Box::new(nominal(&module, "Payload")),
        mutability: Mutability::Immutable,
        tier: CbgrTier::Tier0,
    };
    let f = closures(&module)[0];
    assert_eq!(f.params[1].type_ref, expected);
    assert_eq!(f.return_type, expected);
}

#[test]
fn caller_generic_annotation_stays_generic_despite_same_named_nominal() {
    use verum_vbc::types::TypeParamId;
    let module = compile("type T is { value: Int }; fn probe<T>() -> Int { let f = |x: T| x; 0 }");
    let f = closures(&module)[0];
    assert_eq!(f.params[1].type_ref, TypeRef::Generic(TypeParamId(0)));
    assert_eq!(f.return_type, TypeRef::Generic(TypeParamId(0)));
}

#[test]
fn tuple_owner_argument_is_one_contextual_parameter() {
    let module = compile(
        r#"
type Left is { value: Int };
type Right is { value: Int };
type Stage<T> is { value: T };
implement<T> Stage<T> { fn transform(self, f: fn(T) -> T) -> Int { 0 } }
fn probe(stage: Stage<(Left, Right)>) -> Int { stage.transform(|x| x) }
"#,
    );
    let expected = TypeRef::Tuple(vec![nominal(&module, "Left"), nominal(&module, "Right")]);
    let f = closures(&module)[0];
    assert_eq!(f.params[1].type_ref, expected);
    assert_eq!(f.return_type, expected);
}

#[test]
fn function_owner_argument_preserves_full_signature() {
    let module = compile(
        r#"
type Left is { value: Int };
type Right is { value: Int };
type Output is { value: Int };
type Stage<T> is { value: T };
implement<T> Stage<T> { fn transform(self, f: fn(T) -> T) -> Int { 0 } }
fn probe(stage: Stage<fn(Left, Right) -> Output>) -> Int { stage.transform(|x| x) }
"#,
    );
    let expected = TypeRef::Function {
        is_async: false,
        params: vec![nominal(&module, "Left"), nominal(&module, "Right")],
        return_type: Box::new(nominal(&module, "Output")),
        contexts: Default::default(),
    };
    let f = closures(&module)[0];
    assert_eq!(f.params[1].type_ref, expected);
    assert_eq!(f.return_type, expected);
}

#[test]
fn static_callable_parameters_do_not_skip_a_receiver_slot() {
    let module = compile(
        r#"
type Payload is { value: Int };
type Stage is { value: Int };
implement Stage { fn transform(first: fn(Payload) -> Payload, second: fn(Bool) -> Bool) -> Int { 0 } }
fn probe() -> Int { Stage.transform(|x| x, |x| x) }
"#,
    );
    let fs = closures(&module);
    assert_eq!(fs[0].params[1].type_ref, nominal(&module, "Payload"));
    assert_eq!(fs[1].params[1].type_ref, TypeRef::Concrete(TypeId::BOOL));
}

#[test]
fn static_method_values_preserve_type_arguments_absent_from_the_callback_signature() {
    let module = compile(r#"
        type Layout<T> is { value:T };
        type LayoutAlias<T> is Layout<T>;
        implement<T> Layout<T> { fn measure()->Int { T.size } }
        fn invoke(read:fn()->Int)->Int { read() }
        fn from_owner<T>()->Int { invoke(LayoutAlias<T>.measure) }
        fn probe()->Int { from_owner<UInt8>() * 100 + from_owner<UInt64>() }
    "#);
    let wire = verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(&module).unwrap()).unwrap();
    for module in [module, wire] {
        let entry = module.find_function_by_name("callable.probe").unwrap();
        let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(module.into()).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(108));
    }
}

#[test]
fn static_method_values_use_the_selected_impl_and_refuse_an_unmatched_owner() {
    let source = r#"
        type Device<T> is { value:T };
        implement Device<UInt8> { fn sample(value:Int)->Int { value+1 } }
        implement Device<UInt64> { fn sample(value:Int)->Int { value+8 } }
        fn invoke(read:fn(Int)->Int)->Int { read(10) }
    "#;
    let module = compile(&format!("{source} fn probe()->Int {{ invoke(Device<UInt8>.sample)*100+invoke(Device<UInt64>.sample) }}"));
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
    let entry = wire.find_function_by_name("callable.probe").unwrap();
    let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(wire.into()).unwrap();
    assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(1118));

    let error = lower(&format!("{source} fn probe()->Int {{ invoke(Device<Bool>.sample) }}")).unwrap_err();
    assert!(matches!(error.kind, CodegenErrorKind::InvalidSourceSignature(_)), "{error}");
}

#[test]
fn equal_offsets_in_distinct_source_files_keep_callback_contexts_separate() {
    let source = r#"
type Payload is { value: Int };
type Stage<T> is { value: T };
implement<T> Stage<T> { fn both(self, first: fn(T) -> T, second: fn(Bool) -> Bool) -> Int { 0 } }
fn probe(stage: Stage<Payload>) -> Int { stage.both(|x| x, |x| x) }
"#;
    let mut ast = Parser::new(source).parse_module().expect("parse");
    for item in &mut ast.items {
        let verum_ast::ItemKind::Function(func) = &mut item.kind else {
            continue;
        };
        let Some(verum_ast::FunctionBody::Block(block)) = func.body.as_mut() else {
            continue;
        };
        let Some(expr) = block.expr.as_mut() else {
            continue;
        };
        let verum_ast::ExprKind::MethodCall { args, .. } = &mut expr.kind else {
            continue;
        };
        for (index, arg) in args.iter_mut().enumerate() {
            arg.span = verum_ast::Span::new(10, 20, verum_ast::FileId::new(index as u32 + 1));
        }
    }
    let module = VbcCodegen::with_config(CodegenConfig::new("callable"))
        .compile_module(&ast)
        .expect("compile");
    let fs = closures(&module);
    assert_eq!(fs[0].params[1].type_ref, nominal(&module, "Payload"));
    assert_eq!(fs[1].params[1].type_ref, TypeRef::Concrete(TypeId::BOOL));
}

fn method_calls(module: &VbcModule, suffix: &str) -> verum_common::List<Vec<TypeRef>> {
    let mut calls = verum_common::List::new();
    for function in &module.functions {
        let mut pc = function.bytecode_offset as usize;
        let end = pc + function.bytecode_length as usize;
        while pc < end {
            if let verum_vbc::instruction::Instruction::CallG {
                func_id, type_args, ..
            } = verum_vbc::bytecode::decode_instruction(&module.bytecode, &mut pc)
                .expect("instruction")
            {
                if module
                    .functions
                    .iter()
                    .find(|f| f.id.0 == func_id)
                    .and_then(|f| module.get_string(f.name))
                    .is_some_and(|name| name.ends_with(suffix))
                {
                    calls.push(type_args);
                }
            }
        }
    }
    calls
}

#[test]
fn borrowed_callback_bound_keeps_the_element_and_predicate_witnesses_distinct() {
    use verum_vbc::types::{CbgrTier, Mutability, TypeParamId};
    for (borrow, mutability, tier) in [
        ("&", Mutability::Immutable, CbgrTier::Tier0),
        ("&mut ", Mutability::Mutable, CbgrTier::Tier0),
        ("&checked ", Mutability::Immutable, CbgrTier::Tier1),
        ("&unsafe ", Mutability::Immutable, CbgrTier::Tier2),
    ] {
        let module = compile(&format!(
            "fn accepts_predicate<A,F: fn({borrow}A) -> Bool>(predicate: F) -> Int {{ 8 }}
             fn probe() -> Int {{ accepts_predicate(|v: {borrow}Int| -> Bool {{ true }}) }}"
        ));
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let module = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
        let predicate = |element| TypeRef::Function {
            is_async: false,
            params: vec![TypeRef::Reference {
                inner: Box::new(element),
                mutability,
                tier,
            }],
            return_type: Box::new(TypeRef::Concrete(TypeId::BOOL)),
            contexts: Default::default(),
        };
        let decl = module
            .functions
            .iter()
            .find(|function| module.get_string(function.name)
                .is_some_and(|name| name.ends_with("accepts_predicate")))
            .expect("predicate factory");
        let template = predicate(TypeRef::Generic(TypeParamId(0)));
        assert_eq!(decl.params[0].type_ref, template);
        assert_eq!(decl.type_params[1].type_bounds.as_slice(), &[template]);
        let element = TypeRef::Concrete(TypeId::INT);
        assert_eq!(
            method_calls(&module, "accepts_predicate").as_slice(),
            &[vec![element.clone(), predicate(element)]],
        );
    }
}

#[test]
fn proven_callable_signature_binds_the_declared_method_parameter() {
    let module = compile(
        r#"
type Payload is { value: Int };
type Stage<T> is { value: T };
implement<T> Stage<T> { fn transform<R, F: fn(T) -> R>(self, f: F) -> F { f } }
fn probe(stage: Stage<Payload>) -> Int { let f = stage.transform(|x| x); 0 }
"#,
    );
    let payload = nominal(&module, "Payload");
    let function = TypeRef::Function {
        is_async: false,
        params: vec![payload.clone()],
        return_type: Box::new(payload.clone()),
        contexts: Default::default(),
    };
    assert_eq!(
        method_calls(&module, "Stage.transform").as_slice(),
        &[vec![payload.clone(), payload, function]]
    );
}

#[test]
fn untyped_callable_abi_fallback_is_not_a_generic_binding() {
    let source = r#"
type Stage<T> is { value: T };
implement<T> Stage<T> { fn transform<F>(self, f: F) -> F { f } }
fn probe(stage: Stage<Int>) -> Int { let f = stage.transform(|x| x); 0 }
"#;
    assert_missing_closure_owner(source);
    let module = compile(&source.replace("|x|", "|x: Int|"));
    assert_callable_witness(&module, "Stage.transform", TypeRef::Concrete(TypeId::INT), false);
}

fn assert_missing_closure_owner(source: &str) {
    let error = lower(source).expect_err("a closure with an unknown owned parameter was admitted");
    assert!(matches!(&error.kind, CodegenErrorKind::UnsupportedExpr(reason)
        if reason == "owned closure parameter requires a complete declaration and binding inventory"), "{error}");
}

fn assert_callable_witness(module: &VbcModule, method: &str, ty: TypeRef, is_async: bool) {
    let wire = verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(module).expect("serialize"),
    ).expect("deserialize");
    let expected = TypeRef::Function {
        is_async,
        params: vec![ty.clone()],
        return_type: Box::new(ty),
        contexts: Default::default(),
    };
    for artifact in [module, &wire] {
        let calls = method_calls(artifact, method);
        assert_eq!(calls.len(), 1);
        assert_eq!(calls[0][1], expected);
    }
}

#[test]
fn generic_projection_arguments_preserve_borrows_and_refuse_an_exclusive_copy() {
    let module = compile(r#"
        type affine Ticket is { number: Int };
        type Slot<T> is { item: T };
        implement<T> Slot<T> {
            fn read<R, F: fn(T) -> R>(&self, f: F) -> R { f(self.item) }
            fn edit<F: fn(&mut T) -> Int>(&mut self, f: F) -> Int { f(&mut self.item) }
        }
        fn consume(ticket: Ticket) -> Int { ticket.number }
        fn change(ticket: &mut Ticket) -> Int { ticket.number = 73; 0 }
        fn borrowed() -> Int {
            let mut slot: Slot<Ticket> = Slot { item: Ticket { number: 7 } };
            slot.edit(change);
            slot.item.number
        }
        fn exclusive() -> Int {
            let slot: Slot<Ticket> = Slot { item: Ticket { number: 7 } };
            slot.read(consume)
        }
    "#);
    let wire = verum_vbc::deserialize::deserialize_module(&verum_vbc::serialize::serialize_module(&module).unwrap()).unwrap();
    for module in [module, wire] {
        let borrowed = module.find_function_by_name("callable.borrowed").unwrap();
        let exclusive = module.find_function_by_name("callable.exclusive").unwrap();
        let mut vm = verum_vbc::interpreter::Interpreter::new(module.into());
        assert_eq!(vm.execute_function(borrowed).unwrap().try_as_i64(), Some(73));
        let error = vm.execute_function(exclusive).unwrap_err();
        assert!(error.to_string().contains("Affine"), "{error}");
    }
}

#[test]
fn callback_value_executes_with_the_same_proven_nominal_signature() {
    let module = compile(include_str!("fixtures/projected_callback_owner.vr"));
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
    for module in [module, wire] {
        let entry = module.find_function_by_name("callable.probe").unwrap();
        let result = verum_vbc::interpreter::Interpreter::new(module.into())
            .execute_function(entry)
            .expect("execute callback after the source stage was dropped");
        assert_eq!(result.try_as_i64(), Some(7));
    }
}

#[test]
fn callable_parameter_identity_survives_serialized_declaration_and_shadow() {
    let module = compile(
        r#"
type Payload is { value: Int };
type Stage<F> is { value: F };
implement<F> Stage<F> { fn transform<F: fn(Payload) -> Payload>(self, f: F) -> F { f } }
fn probe(stage: Stage<Int>) -> Int { let f = stage.transform(|x| x); 0 }
"#,
    );
    let module = verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(&module).expect("serialize"),
    )
    .expect("deserialize");
    let f = module
        .functions
        .iter()
        .find(|f| {
            module
                .get_string(f.name)
                .is_some_and(|n| n.ends_with("Stage.transform"))
        })
        .expect("method");
    assert_eq!(
        f.parameter_generic_id(1, |id| module.get_string(id)),
        Some(verum_vbc::types::TypeParamId(0x8000))
    );
    let payload = nominal(&module, "Payload");
    let function = TypeRef::Function {
        is_async: false,
        params: vec![payload.clone()],
        return_type: Box::new(payload),
        contexts: Default::default(),
    };
    assert_eq!(
        method_calls(&module, "Stage.transform").as_slice(),
        &[vec![TypeRef::Concrete(TypeId::INT), function]]
    );
}

#[test]
fn empty_parameter_name_cannot_alias_nonempty_string_slot_zero() {
    use verum_vbc::types::{StringId, TypeParamId};
    let mut f = FunctionDescriptor::default();
    f.params.push(verum_vbc::module::ParamDescriptor {
        name: StringId(1),
        type_ref: TypeRef::Concrete(TypeId::INT),
        is_mut: false,
        default: None,
        type_name: StringId::EMPTY,
    });
    f.type_params.push(verum_vbc::types::TypeParamDescriptor {
        name: StringId(1),
        id: TypeParamId(7),
        ..Default::default()
    });
    assert_eq!(f.parameter_generic_id(0, |_| Some("F")), None);
}

#[test]
fn sibling_callback_values_bind_distinct_return_and_callable_slots() {
    let module = compile(
        r#"
type Payload is { value: Int };
type Other is { value: Int };
type Stage<T> is { value: T };
implement<T> Stage<T> { fn transform<R, F: fn(T) -> R>(self, f: F) -> F { f } }
fn probe(stage: Stage<Payload>) -> Int {
    let first = stage.transform(|x| x);
    let second = stage.transform(|x| -> Other { Other { value: 3 } });
    0
}
"#,
    );
    let payload = nominal(&module, "Payload");
    let other = nominal(&module, "Other");
    assert_eq!(
        method_calls(&module, "Stage.transform").as_slice(),
        &[
            vec![
                payload.clone(),
                payload.clone(),
                TypeRef::Function {
                    is_async: false,
                    params: vec![payload.clone()],
                    return_type: Box::new(payload.clone()),
                    contexts: Default::default(),
                }
            ],
            vec![
                payload.clone(),
                other.clone(),
                TypeRef::Function {
                    is_async: false,
                    params: vec![payload],
                    return_type: Box::new(other),
                    contexts: Default::default(),
                }
            ],
        ]
    );
}

#[test]
fn ambiguous_legacy_parameter_names_do_not_invent_scope_ownership() {
    use verum_vbc::types::{StringId, TypeParamId};
    let mut f = FunctionDescriptor::default();
    f.params.push(verum_vbc::module::ParamDescriptor {
        name: StringId(2),
        type_ref: TypeRef::Concrete(TypeId::INT),
        is_mut: false,
        default: None,
        type_name: StringId(1),
    });
    for id in [TypeParamId(0), TypeParamId(0x8000)] {
        f.type_params.push(verum_vbc::types::TypeParamDescriptor {
            name: StringId(1),
            id,
            ..Default::default()
        });
    }
    assert_eq!(f.parameter_generic_id(0, |_| Some("F")), None);
    f.explicit_type_param_ids.push(Some(TypeParamId(0x8000)));
    assert_eq!(
        f.parameter_generic_id(0, |_| Some("F")),
        Some(TypeParamId(0x8000))
    );
}

#[test]
fn async_callable_is_not_certified_as_an_ordinary_function() {
    let source = r#"
type Stage<T> is { value: T };
implement<T> Stage<T> { fn transform<F>(self, f: F) -> F { f } }
fn probe(stage: Stage<Int>) -> Int { let f = stage.transform(async |x: Int| x); 0 }
"#;
    let integer = TypeRef::Concrete(TypeId::INT);
    assert_callable_witness(&compile(source), "Stage.transform", integer.clone(), true);
    assert_callable_witness(&compile(&source.replace("async |", "|")), "Stage.transform", integer, false);
}

#[test]
fn self_annotation_keeps_existing_abi_type_even_without_callable_proof() {
    let module = compile(
        r#"
type Payload is { value: Int };
implement Payload { fn probe(self) -> Int { let f = |x: Self| -> Self { x }; 0 } }
"#,
    );
    let f = closures(&module)[0];
    assert_eq!(f.params[1].type_ref, nominal(&module, "Payload"));
    assert_eq!(f.return_type, nominal(&module, "Payload"));
}

#[test]
fn callable_identity_survives_the_following_generic_method() {
    let module = compile(
        r#"
type Payload is { value: Int };
type Stage<T> is { value: T };
type Wrapped<I, F> is { owner: I, callback: F };
implement<T> Stage<T> {
    fn transform<R, F: fn(T) -> R>(self, f: F) -> Wrapped<Self, F> { Wrapped { owner: self, callback: f } }
}
implement<I, F> Wrapped<I, F> { fn finish<C>(self) -> C { C.default() } }
fn probe(stage: Stage<Payload>) -> Int { stage.transform(|x| x).finish<Int>() }
"#,
    );
    let payload = nominal(&module, "Payload");
    let TypeRef::Concrete(stage) = nominal(&module, "Stage") else {
        panic!("stage")
    };
    let expected = vec![
        TypeRef::Instantiated {
            base: stage,
            args: vec![payload.clone()],
        },
        TypeRef::Function {
            is_async: false,
            params: vec![payload.clone()],
            return_type: Box::new(payload),
            contexts: Default::default(),
        },
        TypeRef::Concrete(TypeId::INT),
    ];
    assert_eq!(
        method_calls(&module, "Wrapped.finish").as_slice(),
        &[expected]
    );
}

#[test]
fn callable_identity_survives_a_binding_and_multiple_method_results() {
    let module = compile(
        r#"
type Payload is { value: Int };
type Stage<T> is { value: T };
type Wrapped<I, F> is { owner: I, callback: F };
implement<T> Stage<T> {
    fn transform<R, F: fn(T) -> R>(self, f: F) -> Wrapped<Self, F> { Wrapped { owner: self, callback: f } }
}
implement<I, F> Wrapped<I, F> {
    fn keep(self) -> Self { self }
    fn finish<C>(self) -> C { C.default() }
}
fn probe(stage: Stage<Payload>) -> Int {
    let mapped = stage.transform(|x| x).keep();
    mapped.finish<Int>()
}
"#,
    );
    let payload = nominal(&module, "Payload");
    let expected = TypeRef::Function {
        is_async: false,
        params: vec![payload.clone()],
        return_type: Box::new(payload),
        contexts: Default::default(),
    };
    assert_eq!(method_calls(&module, "Wrapped.keep")[0][1], expected);
    assert_eq!(method_calls(&module, "Wrapped.finish")[0][1], expected);
}

#[test]
fn unknown_callable_in_chain_cannot_bind_an_unrelated_nominal_f() {
    let source = r#"
type F is { decoy: Int };
type Stage<T> is { value: T };
type Wrapped<I, F> is { owner: I, callback: F };
implement<T> Stage<T> {
    fn transform<F>(self, f: F) -> Wrapped<Self, F> { Wrapped { owner: self, callback: f } }
}
implement<I, F> Wrapped<I, F> { fn keep(self) -> Self { self } fn finish<C>(self) -> C { C.default() } }
fn probe(stage: Stage<Int>) -> Int { stage.transform(|x| x).keep().keep().finish<Int>() }
"#;
    assert_missing_closure_owner(source);
    let module = compile(&source.replace("|x|", "|x: Int|"));
    assert_callable_witness(&module, "Wrapped.finish", TypeRef::Concrete(TypeId::INT), false);
}

#[test]
fn method_shadow_callable_keeps_its_owner_binding_in_the_result() {
    let module = compile(
        r#"
type Payload is { value: Int };
type Stage<F> is { value: F };
type Wrapped<I, F> is { owner: I, callback: F };
implement<F> Stage<F> {
    fn transform<F: fn(Payload) -> Payload>(self, f: F) -> Wrapped<Self, F> { Wrapped { owner: self, callback: f } }
}
implement<I, F> Wrapped<I, F> { fn finish<C>(self) -> C { C.default() } }
fn probe(stage: Stage<Int>) -> Int { stage.transform(|x| x).finish<Int>() }
"#,
    );
    let payload = nominal(&module, "Payload");
    let TypeRef::Concrete(stage) = nominal(&module, "Stage") else {
        panic!("stage")
    };
    assert_eq!(
        method_calls(&module, "Wrapped.finish")[0],
        vec![
            TypeRef::Instantiated {
                base: stage,
                args: vec![TypeRef::Concrete(TypeId::INT)]
            },
            TypeRef::Function {
                is_async: false,
                params: vec![payload.clone()],
                return_type: Box::new(payload),
                contexts: Default::default()
            },
            TypeRef::Concrete(TypeId::INT),
        ]
    );
}

#[test]
fn static_callable_result_uses_parameter_zero_in_the_following_chain() {
    let module = compile(
        r#"
type Payload is { value: Int };
type Factory is { value: Int };
type Wrapped<I, F> is { owner: I, callback: F };
implement Factory {
    fn make<F: fn(Payload) -> Payload>(f: F) -> Wrapped<Payload, F> {
        Wrapped { owner: Payload { value: 7 }, callback: f }
    }
}
implement<I, F> Wrapped<I, F> { fn finish<C>(self) -> C { C.default() } }
fn probe() -> Int { Factory.make(|x| x).finish<Int>() }
"#,
    );
    let payload = nominal(&module, "Payload");
    assert_eq!(
        method_calls(&module, "Wrapped.finish")[0],
        vec![
            payload.clone(),
            TypeRef::Function {
                is_async: false,
                params: vec![payload.clone()],
                return_type: Box::new(payload),
                contexts: Default::default()
            },
            TypeRef::Concrete(TypeId::INT),
        ]
    );
}

#[test]
fn overlong_explicit_roster_does_not_partially_certify_a_callable_result() {
    // Public VBC lowering can be invoked without the source checker. An
    // invalid explicit roster must not become a partial semantic proof here.
    let source = r#"
type Payload is { value: Int };
type Stage<T> is { value: T };
type Wrapped<I, F> is { owner: I, callback: F };
implement<T> Stage<T> {
    fn transform<R, F: fn(T) -> R>(self, f: F) -> Wrapped<Self, F> { Wrapped { owner: self, callback: f } }
}
implement<I, F> Wrapped<I, F> { fn finish<C>(self) -> C { C.default() } }
fn probe(stage: Stage<Payload>) -> Int {
    stage.transform<Payload, _, Bool>(|x| x).finish<Int>()
}
"#;
    let error = lower(source).expect_err("an excess explicit argument was admitted");
    assert!(matches!(&error.kind, CodegenErrorKind::TypeInference(reason)
        if reason == "explicit generic argument exceeds the selected declaration's roster"), "{error}");
    let module = compile(&source.replace("<Payload, _, Bool>", "<Payload, _>"));
    assert_callable_witness(&module, "Wrapped.finish", nominal(&module, "Payload"), false);
}
