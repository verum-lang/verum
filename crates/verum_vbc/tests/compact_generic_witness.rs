//! T1528: runtime witnesses follow declaration IDs without sparse wire padding.

use std::sync::Arc;
use verum_vbc::bytecode::encode_instruction;
use verum_vbc::instruction::{Instruction, Reg, RegRange};
use verum_vbc::interpreter::{Interpreter, InterpreterError};
use verum_vbc::module::{FunctionDescriptor, FunctionId, VbcModule};
use verum_vbc::types::{TypeId, TypeParamDescriptor, TypeParamId, TypeRef};

const SHADOW: u16 = 0x8000;

fn generic(id: u16) -> TypeRef {
    TypeRef::Generic(TypeParamId(id))
}

fn call(id: u32, type_args: Vec<TypeRef>) -> Instruction {
    Instruction::CallG {
        dst: Reg(0),
        func_id: id,
        type_args,
        args: RegRange {
            start: Reg(0),
            count: 0,
        },
    }
}

fn add_function(module: &mut VbcModule, ids: &[u16], instructions: &[Instruction]) {
    let id = module.functions.len() as u32;
    let name = module.intern_string(&format!("witness_{id}"));
    let mut function = FunctionDescriptor::new(name);
    function.id = FunctionId(id);
    function.register_count = 4;
    function.bytecode_offset = module.bytecode.len() as u32;
    function
        .type_params
        .extend(ids.iter().map(|id| TypeParamDescriptor {
            id: TypeParamId(*id),
            ..Default::default()
        }));
    for instruction in instructions {
        encode_instruction(instruction, &mut module.bytecode);
    }
    function.bytecode_length = module.bytecode.len() as u32 - function.bytecode_offset;
    module.functions.push(function);
}

fn returning(type_ref: TypeRef) -> [Instruction; 2] {
    [
        Instruction::LoadT {
            dst: Reg(0),
            type_ref,
        },
        Instruction::Ret { value: Reg(0) },
    ]
}

fn try_direct(ids: &[u16], args: Vec<TypeRef>, result: TypeRef)
    -> Result<verum_vbc::value::Value, InterpreterError> {
    let mut module = VbcModule::new("compact_witness".into());
    add_function(
        &mut module,
        &[],
        &[call(1, args), Instruction::Ret { value: Reg(0) }],
    );
    add_function(&mut module, ids, &returning(result));
    Interpreter::new(Arc::new(module)).execute_function(FunctionId(0))
}

fn direct(ids: &[u16], args: Vec<TypeRef>, result: TypeRef) -> verum_vbc::value::Value {
    try_direct(ids, args, result).unwrap()
}

#[test]
fn compact_method_shadow_and_parent_are_distinct_runtime_types() {
    let args = vec![
        TypeRef::Concrete(TypeId::INT),
        TypeRef::Concrete(TypeId::BOOL),
    ];
    assert_eq!(
        direct(&[0, SHADOW], args.clone(), generic(0)).as_type_id(),
        TypeId::INT
    );
    assert_eq!(
        direct(&[0, SHADOW], args, generic(SHADOW)).as_type_id(),
        TypeId::BOOL
    );
}

#[test]
fn compact_order_comes_from_declaration_ids() {
    let args = vec![
        TypeRef::Concrete(TypeId::TEXT),
        TypeRef::Concrete(TypeId::BOOL),
    ];
    assert_eq!(
        direct(&[7, 2], args.clone(), generic(7)).as_type_id(),
        TypeId::TEXT
    );
    assert_eq!(direct(&[7, 2], args, generic(2)).as_type_id(), TypeId::BOOL);
}

#[test]
fn missing_declared_witness_does_not_read_another_slot() {
    for slot in [2, 0] {
        let error = try_direct(&[7, 2], vec![TypeRef::Concrete(TypeId::TEXT)], generic(slot)).unwrap_err();
        assert!(matches!(error, InterpreterError::InvalidBytecode { ref message, .. }
            if message == &format!("unresolved generic witness slot {slot}")), "{error}");
    }
}

#[test]
fn legacy_missing_roster_and_indexed_vectors_still_resolve() {
    let args = vec![
        TypeRef::Concrete(TypeId::INT),
        TypeRef::Concrete(TypeId::BOOL),
    ];
    assert_eq!(direct(&[], args, generic(1)).as_type_id(), TypeId::BOOL);
    let mut sparse = vec![generic(0); SHADOW as usize + 1];
    sparse[SHADOW as usize] = TypeRef::Concrete(TypeId::TEXT);
    assert_eq!(
        direct(&[0, SHADOW], sparse, generic(SHADOW)).as_type_id(),
        TypeId::TEXT
    );
}

#[test]
fn legacy_indexed_const_slot_survives_an_incomplete_type_roster() {
    let result = direct(
        &[0],
        vec![TypeRef::Concrete(TypeId::INT), TypeRef::ConstValue(37)],
        generic(1),
    );
    assert_eq!(result.as_i64(), 37);
}

#[test]
fn compact_const_value_witness_loads_as_a_value() {
    assert_eq!(
        direct(
            &[0, SHADOW],
            vec![TypeRef::Concrete(TypeId::INT), TypeRef::ConstValue(37)],
            generic(SHADOW)
        )
        .as_i64(),
        37
    );
}

#[test]
fn nested_call_resolves_the_callers_shadow_before_entering_the_callee() {
    let mut module = VbcModule::new("nested_compact_witness".into());
    add_function(
        &mut module,
        &[],
        &[
            call(
                1,
                vec![
                    TypeRef::Concrete(TypeId::INT),
                    TypeRef::Concrete(TypeId::BOOL),
                ],
            ),
            Instruction::Ret { value: Reg(0) },
        ],
    );
    add_function(
        &mut module,
        &[0, SHADOW],
        &[
            call(2, vec![generic(SHADOW)]),
            Instruction::Ret { value: Reg(0) },
        ],
    );
    add_function(&mut module, &[3], &returning(generic(3)));
    let result = Interpreter::new(Arc::new(module))
        .execute_function(FunctionId(0))
        .unwrap();
    assert_eq!(result.as_type_id(), TypeId::BOOL);
}

#[test]
fn method_sidecar_resolves_shadow_witnesses_inside_nested_types() {
    use verum_vbc::interpreter::{DebugControl, DebugRunOutcome, dispatch_loop_debug};

    let mut module = VbcModule::new("sidecar_compact_witness".into());
    add_function(
        &mut module,
        &[],
        &[
            call(
                1,
                vec![
                    TypeRef::Concrete(TypeId::INT),
                    TypeRef::Concrete(TypeId::BOOL),
                ],
            ),
            Instruction::Ret { value: Reg(0) },
        ],
    );
    add_function(
        &mut module,
        &[0, SHADOW],
        &[
            Instruction::SetCallWitness {
                type_args: vec![
                    generic(SHADOW),
                    TypeRef::Instantiated {
                        base: TypeId::LIST,
                        args: vec![generic(SHADOW)],
                    },
                ],
            },
            Instruction::LoadUnit { dst: Reg(0) },
            Instruction::Ret { value: Reg(0) },
        ],
    );
    let registers = module.functions[0].register_count;
    let mut interpreter = Interpreter::new(Arc::new(module));
    let state = &mut interpreter.state;
    state
        .call_stack
        .push_frame(FunctionId(0), registers, 0, Reg(0))
        .unwrap();
    state.registers.try_push_frame(registers).unwrap();
    // Stop at the first instruction after SetCallWitness, while the
    // invocation that owns the sidecar and its shadow binding is live.
    let staged = dispatch_loop_debug(state, |_, function, pc| {
        if function == FunctionId(1) && pc != 0 {
            DebugControl::Stop
        } else {
            DebugControl::Continue
        }
    })
    .unwrap();
    assert!(matches!(staged, DebugRunOutcome::Stopped { .. }));
    assert_eq!(
        state.pending_call_witness.as_deref(),
        Some(
            [
                TypeRef::Concrete(TypeId::BOOL),
                TypeRef::Instantiated {
                    base: TypeId::LIST,
                    args: vec![TypeRef::Concrete(TypeId::BOOL)]
                },
            ]
            .as_slice()
        )
    );
    // An unused sidecar must not reach even the first resumed caller opcode.
    let done = dispatch_loop_debug(state, |s, function, _| {
        if function == FunctionId(0) {
            assert!(s.pending_call_witness.is_none());
        }
        DebugControl::Continue
    })
    .unwrap();
    assert!(matches!(done, DebugRunOutcome::Terminated(_)));
    assert!(state.pending_call_witness.is_none());
}

#[test]
fn direct_calls_discard_a_method_only_sidecar() {
    for invoke in [
        call(1, vec![]),
        Instruction::Call {
            dst: Reg(0),
            func_id: 1,
            args: RegRange {
                start: Reg(0),
                count: 0,
            },
        },
    ] {
        let mut module = VbcModule::new("sidecar_lifetime".into());
        add_function(
            &mut module,
            &[],
            &[
                Instruction::SetCallWitness {
                    type_args: vec![TypeRef::Concrete(TypeId::BOOL)],
                },
                invoke,
                Instruction::Ret { value: Reg(0) },
            ],
        );
        add_function(
            &mut module,
            &[],
            &[
                Instruction::LoadUnit { dst: Reg(0) },
                Instruction::Ret { value: Reg(0) },
            ],
        );
        let mut interpreter = Interpreter::new(Arc::new(module));
        interpreter.execute_function(FunctionId(0)).unwrap();
        assert!(
            interpreter.state.pending_call_witness.is_none(),
            "a direct call must not leave an old witness for a later method call"
        );
    }
}

#[test]
fn tail_replacement_never_borrows_the_previous_declarations_witnesses() {
    for target_ids in [vec![], vec![0]] {
        let mut module = VbcModule::new("tail_witness".into());
        add_function(&mut module, &[], &[
            call(1, vec![TypeRef::Concrete(TypeId::INT)]),
            Instruction::Ret { value: Reg(0) },
        ]);
        add_function(&mut module, &[0], &[Instruction::TailCall {
            func_id: 2, args: RegRange::new(Reg(0), 0),
        }]);
        add_function(&mut module, &target_ids, &[
            Instruction::TypeLayout { dst: Reg(0), type_ref: generic(0),
                property: verum_vbc::instruction::LayoutProperty::Size },
            Instruction::Ret { value: Reg(0) },
        ]);
        let error = Interpreter::new(Arc::new(module))
            .execute_function(FunctionId(0)).unwrap_err().to_string();
        if !target_ids.is_empty() {
            assert!(error.contains("generic tail call requires explicit type witnesses"), "{error}");
        } else {
            assert!(error.contains("layout"), "{error}");
        }
    }
}

#[test]
fn canonical_compact_witnesses_agree_with_substitution_by_binder() {
    use verum_vbc::mono::{TypeSubstitution, canonical_type_args};

    // Complete compact witnesses are in declaration order even when the
    // actual binder IDs live in separate scopes. Out-of-order and repeated
    // IDs exercise the fallback instead of proving the identity shortcut.
    let args = [
        TypeRef::Concrete(TypeId::INT),
        TypeRef::instantiated(TypeId::LIST, [TypeRef::Concrete(TypeId::BOOL)]),
    ];
    for ids in [[0, 1], [7, SHADOW], [SHADOW, u16::MAX], [7, 2], [1, 1]] {
        let mut module = VbcModule::new("compact".into());
        add_function(&mut module, &ids, &returning(generic(ids[0])));
        let function = &module.functions[0];
        let bindings = TypeSubstitution::from_function(function, &args).unwrap();
        let expected = ids.map(|id| bindings.get(TypeParamId(id)).unwrap().clone());
        assert_eq!(
            canonical_type_args(function, &args).unwrap().as_slice(),
            expected.as_slice(),
            "binder IDs {ids:?}"
        );
    }
}

#[test]
fn canonical_compact_witnesses_preserve_bounds_and_require_closed_arguments() {
    use verum_vbc::mono::canonical_type_args;
    use verum_vbc::types::MAX_TYPE_REF_DEPTH;

    let mut module = VbcModule::new("bounded".into());
    add_function(&mut module, &[1, SHADOW], &returning(generic(1)));
    let function = &module.functions[0];
    let first = TypeRef::Concrete(TypeId::INT);
    assert!(canonical_type_args(function, &[]).is_none());
    assert!(canonical_type_args(function, std::slice::from_ref(&first)).is_none());
    let mut nested = TypeRef::Concrete(TypeId::BOOL);
    for _ in 1..MAX_TYPE_REF_DEPTH {
        nested = TypeRef::Slice(verum_common::Heap::new(nested));
    }
    assert!(canonical_type_args(function, &[first.clone(), nested.clone()]).is_some());
    for invalid in [
        generic(SHADOW),
        TypeRef::instantiated(TypeId::LIST, [generic(1)]),
        TypeRef::Slice(verum_common::Heap::new(nested)),
    ] {
        assert!(canonical_type_args(function, &[first.clone(), invalid]).is_none());
    }
}
