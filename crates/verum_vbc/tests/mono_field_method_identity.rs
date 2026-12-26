#![cfg(feature = "codegen")]

use verum_vbc::{
    bytecode::{
        decode_instructions, encode_instructions_with_fixup, jump_offsets_to_instr_indices,
    },
    codegen::{CodegenConfig, VbcCodegen},
    instruction::{Instruction as I, Reg, RegRange},
    module::{FunctionId, VbcModule},
    mono::{
        BytecodeSpecializer, InstantiationGraph, TypeSubstitution, discover_call_instantiations,
        monomorphize_minimal,
    },
    types::{TypeId, TypeRef},
};

fn source(nested: bool, borrowed: bool) -> String {
    let field = if nested { "Boxed<Item>" } else { "Item" };
    let value = if nested {
        "self.value.inner"
    } else {
        "self.value"
    };
    let input = if nested { "Boxed { inner: 7 }" } else { "7" };
    let receiver = if borrowed { "&self" } else { "self" };
    format!(
        r#"
module field_calls;
type FromValue<T> is protocol {{ fn from_value(value: T) -> Self; }};
type Answer is {{ value: Int }};
implement FromValue<Int> for Answer {{ fn from_value(value: Int) -> Self {{ Answer {{ value }} }} }}
type Boxed<T> is {{ inner: T }};
type Factory<Item> is {{ value: {field} }};
implement<Item> Factory<Item> {{ fn build<Output: FromValue<Item>>({receiver}) -> Output {{ Output.from_value({value}) }} }}
fn probe() -> Int {{ let factory: Factory<Int> = Factory {{ value: {input} }}; factory.build<Answer>().value }}
"#
    )
}

fn compile(text: &str) -> verum_vbc::codegen::CodegenResult<VbcModule> {
    let ast = verum_fast_parser::Parser::new(text).parse_module().unwrap();
    let mut module =
        VbcCodegen::with_config(CodegenConfig::new("field_calls")).compile_module(&ast)?;
    module.resolve_protocol_dispatch();
    Ok(module)
}

#[test]
fn bounded_source_uses_the_protocol_application_and_requires_its_input_declaration() {
    for (nested, borrowed) in [(false, false), (true, false), (false, true)] {
        let text = source(nested, borrowed);
        // A concrete implementation alone cannot establish input ownership.
        let unbound = text.replacen(": FromValue<Item>", "", 1);
        let error = compile(&unbound).expect_err("unbound static argument");
        assert!(
            matches!(&error.kind, verum_vbc::codegen::CodegenErrorKind::UnsupportedExpr(message)
                if message == "owned parameter requires a complete declaration and binding inventory"),
            "{error}"
        );
        let span = error.span.expect("static field application");
        let value = if nested {
            "self.value.inner"
        } else {
            "self.value"
        };
        assert_eq!(
            &unbound[span.start as usize..span.end as usize],
            format!("Output.from_value({value})")
        );

        let module = compile(&text).expect("declared static argument");
        let build = function(&module, "Factory.build");
        let ops = body(&module, build);
        assert!(
            ops.windows(2)
                .any(|ops| matches!(ops, [I::BindProtocolReceiver { .. }, I::CallM { .. }])),
            "missing bounded static dispatch: {ops:?}"
        );
        let entry = function(&module, "probe");
        let cost = check_execution(module.clone(), entry);
        let target = function(&module, "Answer.from_value");
        let result = specialize(module);
        let direct = specialized_body(&result);
        assert_eq!(direct.len() + 1, ops.len(), "{direct:?}");
        assert!(
            direct.iter().any(|op| matches!(op,
                I::CallG { func_id, type_args, .. } if *func_id == target.0 && type_args.is_empty()
            )),
            "wrong direct call: {direct:?}"
        );
        assert!(
            !direct
                .iter()
                .any(|op| matches!(op, I::CallM { .. } | I::BindProtocolReceiver { .. }))
        );
        assert_eq!(check_execution(result, entry), cost);
    }
}

// Exercise the ordinary type-token VBC form independently of how the front
// end lowers a bounded source call. Keep the real declarations, implementation
// table and caller, supplying only the straight-line body under test.
fn token_module(nested: bool, borrowed: bool) -> VbcModule {
    let mut module = compile(&source(nested, borrowed)).unwrap();
    let method_id = module.intern_string("from_value").0;
    let build = function(&module, "Factory.build");
    let f = module.get_function_mut(build).unwrap();
    let owner = f.params[0].type_ref.clone();
    let output = TypeRef::Generic(f.type_params[1].id);
    f.register_count = 5;
    let mut ops = vec![
        I::LoadT {
            dst: Reg(3),
            type_ref: output,
        },
        I::GetF {
            dst: Reg(1),
            obj: Reg(0),
            field_idx: 0,
        },
    ];
    let arg = if nested {
        ops.push(I::GetF {
            dst: Reg(2),
            obj: Reg(1),
            field_idx: 0,
        });
        Reg(2)
    } else {
        Reg(1)
    };
    // The only instantiation below reads a copyable Int leaf. Neither the
    // owner nor the intermediate Boxed record is passed to the static method.
    ops.push(I::CallM {
        dst: Reg(4),
        receiver: Reg(3),
        method_id,
        args: RegRange {
            start: arg,
            count: 1,
        },
    });
    if !borrowed {
        ops.push(I::DropTyped {
            src: Reg(0),
            type_ref: owner,
        });
    }
    ops.push(I::Ret { value: Reg(4) });
    install_body(&mut module, build, ops);
    module
}
fn body(module: &VbcModule, id: FunctionId) -> Vec<I> {
    let f = module.get_function(id).unwrap();
    decode_instructions(
        &module.bytecode
            [f.bytecode_offset as usize..(f.bytecode_offset + f.bytecode_length) as usize],
    )
    .unwrap()
}
fn function(module: &VbcModule, suffix: &str) -> FunctionId {
    module
        .functions
        .iter()
        .find(|f| {
            module
                .get_string(f.name)
                .is_some_and(|n| n.ends_with(suffix))
        })
        .unwrap()
        .id
}
fn specialize(module: VbcModule) -> VbcModule {
    specialize_named(module, "Answer.from_value")
}
fn specialize_named(module: VbcModule, implementation: &str) -> VbcModule {
    let mut graph = InstantiationGraph::new();
    for f in &module.functions {
        discover_call_instantiations(&module, &body(&module, f.id), 0, &mut graph).unwrap();
    }
    assert_eq!(graph.len(), 1);
    let request = &graph.all_instantiations()[0];
    assert_eq!(request.function_id, function(&module, "Factory.build"));
    let answer = module
        .get_function(function(&module, implementation))
        .unwrap();
    assert_eq!(
        request.type_args.as_slice(),
        [
            TypeRef::Concrete(TypeId::INT),
            TypeRef::Concrete(answer.parent_type.unwrap())
        ]
    );
    monomorphize_minimal(module, &graph).unwrap().module
}
fn specialized_body(module: &VbcModule) -> Vec<I> {
    let id = module
        .functions
        .iter()
        .find(|f| {
            module
                .get_string(f.name)
                .is_some_and(|n| n.contains("Factory.build$mono$"))
        })
        .unwrap()
        .id;
    body(module, id)
}
fn positive(nested: bool, borrowed: bool) {
    let source = token_module(nested, borrowed);
    let target = function(&source, "Answer.from_value");
    let entry = function(&source, "probe");
    check_execution(source.clone(), entry);
    let result = specialize(source);
    let ops = specialized_body(&result);
    assert!(
        ops.iter()
            .any(|op| matches!(op,I::Call {func_id,..} if *func_id==target.0)),
        "typed field must retain exact static target: {ops:?}"
    );
    assert!(
        !ops.iter().any(|op| matches!(op, I::CallM { .. })),
        "no unresolved from_value: {ops:?}"
    );
    check_execution(result, entry);
}
fn check_execution(result: VbcModule, entry: FunctionId) -> u64 {
    let bytes = verum_vbc::serialize::serialize_module(&result).unwrap();
    let decoded = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
    let mut count = None;
    for module in [result, decoded] {
        let mut vm =
            verum_vbc::interpreter::Interpreter::try_new_validated(std::sync::Arc::new(module))
                .expect("the module must validate at its execution boundary");
        vm.state.config.count_instructions = true;
        assert_eq!(vm.execute_function(entry).unwrap().as_i64(), 7);
        let executed = vm.state.global_instruction_count;
        assert!(executed > 0);
        if let Some(expected) = count.replace(executed) {
            assert_eq!(expected, executed);
        }
    }
    count.unwrap()
}
#[test]
fn source_field_argument_keeps_the_concrete_type_method_target() {
    positive(false, false);
}
#[test]
fn nested_generic_fields_substitute_each_declaring_owner() {
    positive(true, false);
}
#[test]
fn borrowed_receiver_field_uses_its_declared_pointee() {
    positive(false, true);
}

fn mutate_body(module: &mut VbcModule, change: impl FnOnce(&mut Vec<I>)) {
    let id = function(module, "Factory.build");
    let mut ops = body(module, id);
    jump_offsets_to_instr_indices(&mut ops);
    change(&mut ops);
    install_body(module, id, ops);
}
fn install_body(module: &mut VbcModule, id: FunctionId, ops: Vec<I>) {
    let offset = module.bytecode.len() as u32;
    let length = encode_instructions_with_fixup(&ops, &mut module.bytecode) as u32;
    let f = module.get_function_mut(id).unwrap();
    f.bytecode_offset = offset;
    f.bytecode_length = length;
    f.instructions = Some(ops);
}
fn remains_dynamic(module: VbcModule) {
    let result = specialize(module);
    assert!(
        specialized_body(&result)
            .iter()
            .any(|op| matches!(op, I::CallM { .. })),
        "unproved field must not select a target"
    );
}
#[test]
fn unknown_field_index_does_not_reuse_a_prior_argument_fact() {
    let mut module = token_module(false, false);
    mutate_body(&mut module, |ops| {
        let index = ops
            .iter()
            .position(|op| matches!(op, I::GetF { .. }))
            .unwrap();
        let I::GetF { dst, .. } = ops[index] else {
            unreachable!()
        };
        if let I::GetF { field_idx, .. } = &mut ops[index] {
            *field_idx = 900;
        }
        ops.insert(index, I::LoadI { dst, value: 7 });
    });
    remains_dynamic(module);
}
#[test]
fn field_write_to_type_token_register_invalidates_the_token() {
    let mut module = token_module(false, false);
    mutate_body(&mut module, |ops| {
        let token = ops
            .iter()
            .find_map(|op| {
                if let I::LoadT { dst, .. } = op {
                    Some(*dst)
                } else {
                    None
                }
            })
            .unwrap();
        let field = ops
            .iter()
            .find_map(|op| {
                if let I::GetF { obj, field_idx, .. } = op {
                    Some((*obj, *field_idx))
                } else {
                    None
                }
            })
            .unwrap();
        let call = ops
            .iter()
            .position(|op| matches!(op, I::CallM { .. }))
            .unwrap();
        ops.insert(
            call,
            I::GetF {
                dst: token,
                obj: field.0,
                field_idx: field.1,
            },
        );
    });
    remains_dynamic(module);
}
#[test]
fn incompatible_declared_field_type_does_not_borrow_another_owner() {
    let mut module = token_module(false, false);
    let owner = module
        .types
        .iter_mut()
        .find(|t| module.strings.get(t.name) == Some("Factory"))
        .unwrap();
    owner.fields[0].type_ref = TypeRef::Concrete(TypeId::TEXT);
    remains_dynamic(module);
}
#[test]
fn missing_owner_arguments_do_not_bind_fields_from_method_generic_ids() {
    let mut module = token_module(false, false);
    let id = function(&module, "Factory.build");
    let f = module.get_function_mut(id).unwrap();
    let TypeRef::Instantiated { base, .. } = &f.params[0].type_ref else {
        panic!("owner")
    };
    f.params[0].type_ref = TypeRef::Concrete(*base);
    remains_dynamic(module);
}

// Exercise the transformation in isolation for malformed evidence. Some of
// these inputs must subsequently be rejected by discovery or validation;
// the pass must never erase that error by manufacturing a direct edge.
fn assert_preserved_binding(module: &VbcModule) {
    let build = module
        .get_function(function(module, "Factory.build"))
        .unwrap();
    let answer = module
        .get_function(function(module, "Answer.from_value"))
        .unwrap();
    let types = [
        TypeRef::Concrete(TypeId::INT),
        TypeRef::Concrete(answer.parent_type.unwrap()),
    ];
    let substitution = TypeSubstitution::from_function(build, &types).unwrap();
    let graph = InstantiationGraph::new();
    let body = BytecodeSpecializer::new(module, &substitution, &graph)
        .specialize(build, &types)
        .unwrap();
    let ops = decode_instructions(&body.bytecode).unwrap();
    assert!(
        ops.windows(2)
            .any(|pair| matches!(pair, [I::BindProtocolReceiver { .. }, I::CallM { .. }])),
        "lost receiver binding: {ops:?}"
    );
}

#[test]
fn static_binding_requires_the_actual_argument_and_an_exclusive_entry() {
    let source = compile(&source(false, true)).unwrap();
    let changes: &[fn(&mut Vec<I>)] = &[
        |ops| {
            let Some(I::GetF { field_idx, .. }) = ops.first_mut() else {
                panic!("field")
            };
            *field_idx = 900;
        },
        |ops| {
            let Some(I::CloneTyped { type_ref, .. }) =
                ops.iter_mut().find(|op| matches!(op, I::CloneTyped { .. }))
            else {
                panic!("copy")
            };
            *type_ref = TypeRef::Concrete(TypeId::TEXT);
        },
        |ops| {
            let Some(I::CloneTyped { type_ref, .. }) =
                ops.iter_mut().find(|op| matches!(op, I::CloneTyped { .. }))
            else {
                panic!("copy")
            };
            *type_ref = TypeRef::Concrete(TypeId::BOOL);
        },
        |ops| {
            let Some(I::CallM { args, receiver, .. }) =
                ops.iter_mut().find(|op| matches!(op, I::CallM { .. }))
            else {
                panic!("call")
            };
            args.start = *receiver;
        },
        |ops| {
            let bind = ops
                .iter()
                .position(|op| matches!(op, I::BindProtocolReceiver { .. }))
                .unwrap();
            ops.insert(bind, I::SetCallWitness { type_args: vec![] });
        },
        |ops| {
            let bind = ops
                .iter()
                .position(|op| matches!(op, I::BindProtocolReceiver { .. }))
                .unwrap();
            // A later edge can reach the prefix without the field read.
            ops.push(I::Jmp {
                offset: bind as i32 - ops.len() as i32,
            });
        },
    ];
    for change in changes {
        let mut altered = source.clone();
        mutate_body(&mut altered, change);
        assert_preserved_binding(&altered);
    }
}

#[test]
fn static_binding_does_not_guess_a_method_from_the_receiver_or_its_name() {
    let mut module = compile(&source(false, true)).unwrap();
    let sibling = module
        .intern_string("dyn:field_calls.FromValue.from_value")
        .0;
    let mut instance = module.clone();
    mutate_body(&mut instance, |ops| {
        let Some(I::CallM { method_id, .. }) =
            ops.iter_mut().find(|op| matches!(op, I::CallM { .. }))
        else {
            panic!("call")
        };
        *method_id = sibling;
    });
    assert_preserved_binding(&instance);
    mutate_body(&mut module, |ops| {
        let Some(I::BindProtocolReceiver {
            application: TypeRef::Instantiated { args, .. },
            ..
        }) = ops
            .iter_mut()
            .find(|op| matches!(op, I::BindProtocolReceiver { .. }))
        else {
            panic!("application")
        };
        args[0] = TypeRef::Concrete(TypeId::BOOL);
    });
    assert_preserved_binding(&module);
}

#[test]
fn static_binding_requires_a_compatible_declared_body_and_signature() {
    use verum_vbc::module::{CallingConvention, FunctionDescriptor};
    let module = compile(&source(false, true)).unwrap();
    let target = function(&module, "Answer.from_value");
    let changes: &[fn(&mut FunctionDescriptor)] = &[
        |f| f.owned_value_parameters = false,
        |f| f.calling_convention = CallingConvention::Win64,
        |f| f.semantic_params = None,
        |f| f.semantic_return = Some(TypeRef::Concrete(TypeId::BOOL)),
        |f| f.source_definition = None,
        |f| f.source_receiver = None,
        |f| f.closure_capture_count = Some(0),
    ];
    for change in changes {
        let mut altered = module.clone();
        change(altered.get_function_mut(target).unwrap());
        assert_preserved_binding(&altered);
    }
}

#[test]
fn selected_source_body_survives_a_runtime_intercept_name() {
    // The ordinary Call interceptor for block_on returns its first operand.
    // Here that would be an integer instead of the declared Answer record.
    let text = source(false, false).replace("from_value", "block_on");
    let module = compile(&text).unwrap();
    let target = function(&module, "Answer.block_on");
    let entry = function(&module, "probe");
    let cost = check_execution(module.clone(), entry);
    let result = specialize_named(module, "Answer.block_on");
    assert!(specialized_body(&result).iter().any(|op| matches!(op,
        I::CallG { func_id, type_args, .. } if *func_id == target.0 && type_args.is_empty()
    )));
    assert_eq!(check_execution(result, entry), cost);
}

#[test]
fn static_binding_preserves_the_typed_copy_failure_and_cleanup_edge() {
    let module = compile(&source(false, false)).unwrap();
    let entry = function(&module, "probe");
    let result = specialize(module.clone());
    let mut ops = specialized_body(&result);
    jump_offsets_to_instr_indices(&mut ops);
    let Some(I::TryBegin { handler_offset }) = ops.first() else {
        panic!("handler")
    };
    assert!(matches!(
        &ops[*handler_offset as usize..],
        [I::DropTyped { src: Reg(0), .. }, I::RethrowException, ..]
    ));
    let failure = |module| {
        let mut vm =
            verum_vbc::interpreter::Interpreter::try_new_validated(std::sync::Arc::new(module))
                .unwrap();
        vm.state.config.count_instructions = true;
        vm.state.config.typed_copy_limits.max_work = 0;
        let error = vm
            .execute_function(entry)
            .expect_err("the copy must consume work");
        assert!(
            error
                .to_string()
                .contains(verum_vbc::copy_plan::CopyFailure::WorkLimit.message()),
            "{error}"
        );
        vm.state.global_instruction_count
    };
    assert_eq!(failure(module), failure(result));
}

#[test]
fn a_static_borrow_keeps_its_reference_and_method_binding() {
    let text = source(false, false)
        .replace("from_value(value: T)", "from_value(value: &T)")
        .replace("from_value(value: Int)", "from_value(value: &Int)")
        .replace("Answer { value }", "Answer { value: *value }")
        .replace(
            "Output.from_value(self.value)",
            "Output.from_value(&self.value)",
        );
    let module = compile(&text).unwrap();
    let entry = function(&module, "probe");
    let cost = check_execution(module.clone(), entry);
    let result = specialize(module);
    assert!(
        specialized_body(&result)
            .windows(2)
            .any(|pair| matches!(pair, [I::BindProtocolReceiver { .. }, I::CallM { .. }]))
    );
    assert_eq!(check_execution(result, entry), cost);
}
