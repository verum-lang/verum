//! T1710: callable conversion precedes lexical cleanup without removing it.
#![cfg(feature = "codegen")]
#[path = "fixtures/canonical_drop.rs"]
mod canonical_drop;
#[path = "fixtures/list_return_cleanup.rs"]
mod fixtures;

use verum_common::{List, Shared, Text};
use verum_fast_parser::Parser;
use verum_vbc::{
    TypeId,
    array_storage::{ArrayResultFact, ArrayResultFacts},
    codegen::VbcCodegen,
    drop_plan::{self, DropPlan},
    instruction::{Instruction, MemSubOpcode, Reg},
    interpreter::Interpreter,
    module::VbcModule,
    types::TypeRef,
};

fn source_and_wire(source: &str) -> [(&'static str, VbcModule); 2] {
    let parsed = Parser::new(source).parse_module().expect("fixture grammar");
    let mut codegen = VbcCodegen::new();
    canonical_drop::initialize(&mut codegen);
    let module = codegen.compile_additional_module(&parsed).expect("source lowering");
    let wire = verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(&module).expect("encode"),
    )
    .expect("decode");
    [("source", module), ("wire", wire)]
}

fn body(module: &VbcModule, name: &str) -> List<Instruction> {
    let function = module
        .functions
        .iter()
        .find(|function| module.get_string(function.name) == Some(name))
        .expect("exact function");
    let start = function.bytecode_offset as usize;
    let mut instructions = verum_vbc::bytecode::decode_instructions(
        &module.bytecode[start..start + function.bytecode_length as usize],
    )
    .expect("decode actual instructions");
    verum_vbc::bytecode::jump_offsets_to_instr_indices(&mut instructions);
    instructions.into_iter().collect()
}

fn locate_unwind_region(
    instructions: &[Instruction],
    conversion: usize,
) -> Result<(usize, usize, usize, usize), Text> {
    let try_begins: Vec<(usize, i32)> = instructions
        .iter()
        .enumerate()
        .filter_map(|(pc, op)| match op {
            Instruction::TryBegin { handler_offset } => Some((pc, *handler_offset)),
            _ => None,
        })
        .collect();
    if try_begins.len() != 1 {
        return Err(format!("expected unique TryBegin, found {try_begins:?}").into());
    }
    let (try_begin_pc, handler_offset) = try_begins[0];
    let handler_pc = try_begin_pc
        .checked_add_signed(handler_offset as isize)
        .ok_or_else(|| Text::from("TryBegin handler_offset underflowed"))?;

    let try_ends: Vec<usize> = instructions
        .iter()
        .enumerate()
        .filter_map(|(pc, op)| matches!(op, Instruction::TryEnd).then_some(pc))
        .collect();
    if try_ends.len() != 1 {
        return Err(format!("expected unique TryEnd, found {try_ends:?}").into());
    }
    let try_end_pc = try_ends[0];
    if try_end_pc <= conversion {
        return Err(format!("TryEnd at {try_end_pc} precedes conversion at {conversion}").into());
    }

    let Some(Instruction::Jmp { offset }) = instructions.get(try_end_pc + 1) else {
        return Err(
            format!("expected Jmp after TryEnd at {}, got {:?}", try_end_pc + 1, instructions.get(try_end_pc + 1)).into(),
        );
    };
    let resume_pc = (try_end_pc + 1)
        .checked_add_signed(*offset as isize)
        .ok_or_else(|| Text::from("Jmp after TryEnd underflowed"))?;

    if !(try_end_pc + 2 <= handler_pc && handler_pc < resume_pc && resume_pc < instructions.len()) {
        return Err(format!(
            "invalid unwind bounds: try_begin={try_begin_pc}, try_end={try_end_pc}, handler={handler_pc}, resume={resume_pc}, len={}",
            instructions.len()
        )
        .into());
    }
    if !matches!(instructions[resume_pc], Instruction::Ret { .. }) {
        return Err(format!("expected Ret at resume_pc {resume_pc}, got {:?}", instructions[resume_pc]).into());
    }
    if !matches!(instructions[resume_pc - 1], Instruction::RethrowException) {
        return Err(format!(
            "expected RethrowException before resume_pc {resume_pc}, got {:?}",
            instructions[resume_pc - 1]
        )
        .into());
    }
    Ok((try_begin_pc, try_end_pc, handler_pc, resume_pc))
}

fn check_payload(source: &str, expected: &[i64]) {
    let mut failures: List<Text> = List::new();
    for (route, module) in source_and_wire(source) {
        let probe = module
            .functions
            .iter()
            .find(|function| module.get_string(function.name) == Some("probe"))
            .expect("exact probe")
            .id;
        let mut interpreter = Interpreter::new(Shared::new(module).into_arc());
        let value = match interpreter.execute_function(probe) {
            Ok(value) => value,
            Err(error) => {
                failures.push(format!("{route}: {error}").into());
                continue;
            }
        };
        if !value.is_ptr() || !interpreter.state.heap.contains(value.as_ptr()) {
            failures.push(format!("{route}: returned value is not an owned object").into());
            continue;
        }
        let elements = interpreter.state.list_elements(value);
        let actual = elements.as_ref().and_then(|values| {
            values
                .iter()
                .map(|value| value.is_int().then(|| value.as_i64()))
                .collect::<Option<List<_>>>()
        });
        if actual.as_deref() != Some(expected) {
            failures.push(
                format!(
                    "{route}: expected actual boxed List payload {expected:?}, got {elements:?}"
                )
                .into(),
            );
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

macro_rules! signed_case {
    ($name:ident, $fixture:ident) => {
        #[test]
        fn $name() {
            check_payload(fixtures::$fixture, &[-32768, -1, 1]);
        }
    };
}
signed_case!(return_block_converts_before_scalar_cleanup, BLOCK_SIGNED);
signed_case!(explicit_return_keeps_current_conversion, EXPLICIT);
signed_case!(explicit_block_converts_before_its_cleanup, EXPLICIT_BLOCK);
signed_case!(expression_body_converts_before_its_cleanup, EXPRESSION_BODY);
signed_case!(nested_tail_block_converts_before_its_cleanup, NESTED_TAIL);
signed_case!(branch_tail_converts_before_its_cleanup, BRANCH_TAIL);
signed_case!(closure_uses_its_own_list_return_contract, LIST_CLOSURE);
#[test]
fn array_closure_does_not_inherit_outer_list_return() {
    check_payload(fixtures::ARRAY_CLOSURE, &[32768, 65535, 1]);
}
signed_case!(
    return_conversion_preserves_defer_and_owned_drop_order,
    OWNED_CLEANUP
);
signed_case!(
    return_conversion_does_not_destroy_borrowed_owner,
    BORROWED_OWNER
);

#[test]
fn unsigned_return_payload_keeps_high_bits_before_cleanup() {
    check_payload(fixtures::BLOCK_UNSIGNED, &[32768, 65535, 1]);
}

#[test]
fn callable_return_context_does_not_convert_array_closure_storage() {
    for (route, module) in source_and_wire(fixtures::ARRAY_CLOSURE) {
        let closure = module
            .functions
            .iter()
            .find(|function| module.get_string(function.name) == Some("probe$closure$0"))
            .expect("actual closure");
        let name = module.get_string(closure.name).unwrap();
        let instructions = body(&module, name);
        assert!(instructions.iter().any(|instruction| matches!(instruction,
            Instruction::MemExtended { sub_op, .. } if *sub_op == MemSubOpcode::NewTypedArray.to_byte()
        )), "{route}: array closure lost its packed producer: {instructions:?}");
        assert!(
            !instructions
                .iter()
                .any(|instruction| matches!(instruction, Instruction::NewList { .. })),
            "{route}: array closure acquired an enclosing List conversion: {instructions:?}"
        );
    }
}

#[test]
fn owned_cleanup_and_unknown_calls_still_revoke_storage_authority() {
    let expected_array = TypeRef::Array {
        element: Box::new(TypeRef::Concrete(TypeId::I16)),
        length: 3,
    };
    for (route, module) in source_and_wire(fixtures::OWNED_CLEANUP) {
        // 1. Validate that Watch carries its real declared DropPlan::Glue.
        let watch = module
            .types
            .iter()
            .find(|ty| module.get_string(ty.name) == Some("Watch"))
            .expect("actual Watch declaration");
        let watch_drop = watch.drop_fn.expect("actual Watch Drop declaration");
        match drop_plan::build(&module, &TypeRef::Concrete(watch.id)) {
            Ok(DropPlan::Glue {
                owner, function, ..
            }) => {
                assert_eq!(owner, watch.id, "{route}: Watch drop plan owner mismatch");
                assert_eq!(
                    function,
                    module.resolved_function_id(watch_drop),
                    "{route}: Watch drop plan function mismatch"
                );
            }
            other => panic!("{route}: expected DropPlan::Glue for Watch, got {other:?}"),
        }

        let instructions = body(&module, "make");
        assert!(
            !instructions
                .iter()
                .any(|op| matches!(op, Instruction::DropRef { .. })),
            "{route}: owned return cleanup must emit DropTyped, never DropRef: {instructions:?}"
        );

        let mut facts = ArrayResultFacts::default();
        let (register, producer) = instructions
            .iter()
            .find_map(|instruction| {
                facts.observe(instruction);
                let Instruction::MemExtended { sub_op, operands } = instruction else {
                    return None;
                };
                if *sub_op != MemSubOpcode::NewTypedArray.to_byte() {
                    return None;
                }
                let mut cursor = 0;
                let register = verum_vbc::encoding::decode_reg(operands, &mut cursor)
                    .expect("canonical producer");
                let fact = facts.get(register)?;
                Some((register, fact))
            })
            .expect("actual packed producer");
        assert!(matches!(producer, ArrayResultFact::Packed { .. }));

        // 2. Inspect BOTH normal-exit and unwind-exit typed cleanups.
        let conversion = instructions
            .iter()
            .position(|op| matches!(op, Instruction::NewList { .. }))
            .expect("actual List materialization");
        let packed_source = instructions
            .iter()
            .skip(conversion)
            .find_map(|instruction| {
                let Instruction::MemExtended { sub_op, operands } = instruction else {
                    return None;
                };
                if *sub_op != MemSubOpcode::TypedArrayLoad.to_byte() {
                    return None;
                }
                let mut cursor = 0;
                verum_vbc::encoding::decode_reg(operands, &mut cursor).ok()?;
                verum_vbc::encoding::decode_reg(operands, &mut cursor).ok()
            })
            .expect("actual TypedArrayLoad reading packed local");

        let mut binding_facts = ArrayResultFacts::default();
        let mut saw_producer = false;
        for instruction in instructions.as_slice()[..conversion].iter() {
            let kept = binding_facts.observe(instruction);
            if !saw_producer
                && let Instruction::MemExtended { sub_op, operands } = instruction
                && *sub_op == MemSubOpcode::NewTypedArray.to_byte()
            {
                let mut cursor = 0;
                let reg = verum_vbc::encoding::decode_reg(operands, &mut cursor)
                    .expect("canonical producer");
                assert_eq!(reg, register, "{route}: producer register mismatch");
                saw_producer = true;
            } else if saw_producer && !kept {
                break;
            }
            if saw_producer && binding_facts.get(packed_source) == Some(producer) {
                break;
            }
        }
        assert_eq!(
            binding_facts.get(packed_source),
            Some(producer),
            "{route}: packed local {packed_source:?} must inherit packed producer from {register:?}"
        );

        let (_try_begin_pc, try_end_pc, handler_pc, resume_pc) =
            locate_unwind_region(&instructions, conversion)
                .unwrap_or_else(|e| panic!("{route}: {e}"));

        let normal_drops: Vec<&Instruction> = instructions.as_slice()[conversion + 1..try_end_pc]
            .iter()
            .filter(|op| matches!(op, Instruction::DropTyped { .. }))
            .collect();
        let [
            Instruction::DropTyped {
                src: first_reg,
                type_ref: TypeRef::Concrete(scalar_id),
            },
            Instruction::DropTyped {
                src: arr_reg,
                type_ref: arr_ty,
            },
            Instruction::DropTyped {
                src: last_guard,
                type_ref: TypeRef::Concrete(last_id),
            },
            Instruction::DropTyped {
                src: first_guard,
                type_ref: TypeRef::Concrete(first_id),
            },
        ] = normal_drops.as_slice()
        else {
            panic!("{route}: unexpected normal-exit DropTyped sequence: {normal_drops:?}");
        };
        assert_eq!(*scalar_id, TypeId::I16, "{route}: normal scalar drop type");
        assert_eq!(*arr_ty, expected_array, "{route}: normal array drop type");
        assert_eq!(*arr_reg, packed_source, "{route}: normal array drop register");
        assert_eq!(*last_id, watch.id, "{route}: normal last_guard type");
        assert_eq!(*first_id, watch.id, "{route}: normal first_guard type");
        assert_ne!(last_guard, first_guard, "{route}: distinct Watch guards");
        assert_ne!(first_reg, arr_reg, "{route}: distinct scalar and array");
        assert_ne!(last_guard, arr_reg);
        assert_ne!(first_guard, arr_reg);
        assert_ne!(last_guard, first_reg);
        assert_ne!(first_guard, first_reg);

        let unwind_drops: Vec<&Instruction> = instructions.as_slice()[handler_pc..resume_pc - 1]
            .iter()
            .filter(|op| matches!(op, Instruction::DropTyped { .. }))
            .collect();
        let [
            Instruction::DropTyped {
                src: u_arr,
                type_ref: u_arr_ty,
            },
            Instruction::DropTyped {
                src: u_last,
                type_ref: TypeRef::Concrete(u_last_id),
            },
            Instruction::DropTyped {
                src: u_first,
                type_ref: TypeRef::Concrete(u_first_id),
            },
        ] = unwind_drops.as_slice()
        else {
            panic!("{route}: unexpected unwind-exit DropTyped sequence: {unwind_drops:?}");
        };
        assert_eq!(*u_arr, *arr_reg, "{route}: unwind array register");
        assert_eq!(*u_arr_ty, expected_array, "{route}: unwind array type");
        assert_eq!(*u_last, *last_guard, "{route}: unwind last_guard register");
        assert_eq!(*u_last_id, watch.id, "{route}: unwind last_guard type");
        assert_eq!(*u_first, *first_guard, "{route}: unwind first_guard register");
        assert_eq!(*u_first_id, watch.id, "{route}: unwind first_guard type");

        // 3. Contrast: unrelated scalar DropTyped preserves packed storage authority;
        // actual Watch DropTyped on BOTH normal and unwind exits revokes it.
        let mut scalar_probe = binding_facts.clone();
        assert!(
            scalar_probe.observe(normal_drops[0]),
            "{route}: scalar DropTyped must preserve unrelated packed fact"
        );
        assert_eq!(scalar_probe.get(register), Some(producer));
        assert_eq!(scalar_probe.get(packed_source), Some(producer));

        for (label, watch_cleanup) in [
            ("normal last_guard", normal_drops[2]),
            ("normal first_guard", normal_drops[3]),
            ("unwind last_guard", unwind_drops[1]),
            ("unwind first_guard", unwind_drops[2]),
        ] {
            let mut probe_facts = binding_facts.clone();
            assert!(
                !probe_facts.observe(watch_cleanup),
                "{route}: {label} Watch DropTyped must not transfer storage authority"
            );
            assert_eq!(
                probe_facts.get(register),
                None,
                "{route}: {label} Watch DropTyped must revoke producer packed authority"
            );
            assert_eq!(
                probe_facts.get(packed_source),
                None,
                "{route}: {label} Watch DropTyped must revoke bound packed authority"
            );
        }

        let mut fresh = ArrayResultFacts::default();
        for instruction in &instructions {
            fresh.observe(instruction);
            if fresh.get(register).is_some() {
                break;
            }
        }
        let call = body(&module, "probe")
            .into_iter()
            .find(|instruction| {
                matches!(
                    instruction,
                    Instruction::Call { .. } | Instruction::CallM { .. }
                )
            })
            .expect("actual source call");
        fresh.observe(&call);
        assert_eq!(
            fresh.get(register),
            None,
            "{route}: unknown call must revoke authority"
        );
    }
}

#[test]
fn post_producer_record_construction_remains_a_proof_barrier() {
    for (route, module) in source_and_wire(fixtures::POST_PRODUCER_OWNED_EFFECT) {
        let instructions = body(&module, "make");
        let mut facts = ArrayResultFacts::default();
        let mut packed = None;
        let mut barrier = None;
        for instruction in &instructions {
            let before = packed.and_then(|register| facts.get(register));
            let transfer = facts.observe(instruction);
            if before.is_some() && !transfer {
                assert!(
                    matches!(instruction, Instruction::New { .. }),
                    "{route}: unexpected first barrier {instruction:?}"
                );
                barrier = Some(instruction);
                break;
            }
            if let Instruction::MemExtended { sub_op, operands } = instruction {
                if *sub_op == MemSubOpcode::NewTypedArray.to_byte() {
                    let mut cursor = 0;
                    let register = verum_vbc::encoding::decode_reg(operands, &mut cursor).unwrap();
                    assert!(matches!(
                        facts.get(register),
                        Some(ArrayResultFact::Packed { .. })
                    ));
                    packed = Some(register);
                }
            }
        }
        let barrier = barrier.expect("actual later record construction revokes the packed fact");
        eprintln!("{route}: retained post-producer barrier {barrier:?}");
        assert!(
            !instructions
                .iter()
                .any(|instruction| matches!(instruction, Instruction::NewList { .. })),
            "{route}: lost proof was silently recreated"
        );
    }
}

fn verify_converted_packed_cleanup(instructions: &[Instruction]) -> Result<(Reg, Reg), Text> {
    let Some((conversion, list_dst)) = instructions.iter().enumerate().find_map(|(pc, op)| {
        if let Instruction::NewList { dst, .. } = op {
            Some((pc, *dst))
        } else {
            None
        }
    }) else {
        return Err(Text::from("missing NewList materialization"));
    };

    let Some(packed) = instructions.iter().skip(conversion).find_map(|instruction| {
        let Instruction::MemExtended { sub_op, operands } = instruction else {
            return None;
        };
        if *sub_op != MemSubOpcode::TypedArrayLoad.to_byte() {
            return None;
        }
        let mut cursor = 0;
        verum_vbc::encoding::decode_reg(operands, &mut cursor).ok()?;
        verum_vbc::encoding::decode_reg(operands, &mut cursor).ok()
    }) else {
        return Err(Text::from("missing TypedArrayLoad reading converted packed source"));
    };
    if packed == list_dst {
        return Err(Text::from("packed source aliases materialized List register"));
    }

    let (try_begin_pc, try_end_pc, handler_pc, resume_pc) =
        locate_unwind_region(instructions, conversion)?;
    if try_begin_pc >= conversion {
        return Err(format!("TryBegin {try_begin_pc} must precede conversion {conversion}").into());
    }
    if handler_pc != try_end_pc + 2 {
        return Err(format!("expected direct unwind handler at {}, got {handler_pc}", try_end_pc + 2).into());
    }

    if instructions
        .iter()
        .any(|op| matches!(op, Instruction::DropRef { .. }))
    {
        return Err(Text::from("legacy DropRef is forbidden on typed cleanup path"));
    }

    let in_normal = |pc: usize| pc > conversion && pc < try_end_pc;
    let in_unwind = |pc: usize| pc >= handler_pc && pc < resume_pc - 1;
    for (pc, op) in instructions.iter().enumerate() {
        if matches!(op, Instruction::DropTyped { .. }) && !in_normal(pc) && !in_unwind(pc) {
            return Err(format!("unexpected DropTyped outside cleanup regions at pc={pc}: {op:?}").into());
        }
    }

    let expected_array = TypeRef::Array {
        element: Box::new(TypeRef::Concrete(TypeId::I16)),
        length: 3,
    };

    let normal_drops: Vec<&Instruction> = instructions[conversion + 1..try_end_pc]
        .iter()
        .filter(|op| matches!(op, Instruction::DropTyped { .. }))
        .collect();
    let [
        Instruction::DropTyped {
            src: scalar,
            type_ref: TypeRef::Concrete(scalar_id),
        },
        Instruction::DropTyped {
            src: owner,
            type_ref: arr_ty,
        },
    ] = normal_drops.as_slice()
    else {
        return Err(format!("unexpected normal-exit cleanup sequence: {normal_drops:?}").into());
    };
    if *scalar_id != TypeId::I16 {
        return Err(format!("normal scalar cleanup had wrong element type {scalar_id:?}").into());
    }
    if *scalar == *owner || *owner != packed || *scalar == list_dst {
        return Err(format!("normal cleanup registers invalid: scalar={scalar:?}, owner={owner:?}, packed={packed:?}, list={list_dst:?}").into());
    }
    if arr_ty != &expected_array {
        return Err(format!("normal array cleanup had wrong type {arr_ty:?}").into());
    }

    let unwind_slice = &instructions[handler_pc..resume_pc];
    let [
        Instruction::DropTyped {
            src: unwind_owner,
            type_ref: unwind_ty,
        },
        Instruction::RethrowException,
    ] = unwind_slice
    else {
        return Err(format!("unexpected unwind handler sequence: {unwind_slice:?}").into());
    };
    if *unwind_owner != packed {
        return Err(format!("unwind cleanup targeted {unwind_owner:?}, expected {packed:?}").into());
    }
    if unwind_ty != &expected_array {
        return Err(format!("unwind array cleanup had wrong type {unwind_ty:?}").into());
    }

    Ok((*scalar, packed))
}

#[test]
fn converted_packed_source_keeps_its_own_scope_cleanup() {
    for (route, module) in source_and_wire(fixtures::BLOCK_SIGNED) {
        let instructions = body(&module, "probe");
        let (scalar, packed) = verify_converted_packed_cleanup(&instructions)
            .unwrap_or_else(|e| panic!("{route}: positive cleanup proof failed: {e}"));

        let conversion = instructions
            .iter()
            .position(|op| matches!(op, Instruction::NewList { .. }))
            .unwrap();
        let (_try_begin_pc, try_end_pc, handler_pc, resume_pc) =
            locate_unwind_region(&instructions, conversion).unwrap();
        let normal_pcs: Vec<usize> = (conversion + 1..try_end_pc)
            .filter(|&pc| matches!(instructions[pc], Instruction::DropTyped { .. }))
            .collect();
        let [scalar_pc, array_pc] = normal_pcs.as_slice() else {
            panic!("{route}: expected 2 normal DropTyped ops, got {normal_pcs:?}");
        };
        let scalar_pc = *scalar_pc;
        let array_pc = *array_pc;

        let wrong_u16_array = TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::U16)),
            length: 3,
        };
        let wrong_len_array = TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::I16)),
            length: 2,
        };

        // Negative controls: single-site mutations must all be rejected.
        let mutations: Vec<(&str, Box<dyn Fn(&mut Vec<Instruction>)>)> = vec![
            (
                "wrong scalar element type",
                Box::new(move |ops| {
                    ops[scalar_pc] = Instruction::DropTyped {
                        src: scalar,
                        type_ref: TypeRef::Concrete(TypeId::U16),
                    };
                }),
            ),
            (
                "scalar aliases packed owner",
                Box::new(move |ops| {
                    ops[scalar_pc] = Instruction::DropTyped {
                        src: packed,
                        type_ref: TypeRef::Concrete(TypeId::I16),
                    };
                }),
            ),
            (
                "wrong array element type on normal exit",
                Box::new({
                    let wrong = wrong_u16_array.clone();
                    move |ops| {
                        ops[array_pc] = Instruction::DropTyped {
                            src: packed,
                            type_ref: wrong.clone(),
                        };
                    }
                }),
            ),
            (
                "wrong array length on normal exit",
                Box::new({
                    let wrong = wrong_len_array.clone();
                    move |ops| {
                        ops[array_pc] = Instruction::DropTyped {
                            src: packed,
                            type_ref: wrong.clone(),
                        };
                    }
                }),
            ),
            (
                "wrong owner on normal exit",
                Box::new(move |ops| {
                    ops[array_pc] = Instruction::DropTyped {
                        src: scalar,
                        type_ref: TypeRef::Array {
                            element: Box::new(TypeRef::Concrete(TypeId::I16)),
                            length: 3,
                        },
                    };
                }),
            ),
            (
                "swapped normal-exit cleanup order",
                Box::new(move |ops| {
                    ops.swap(scalar_pc, array_pc);
                }),
            ),
            (
                "legacy DropRef on normal exit",
                Box::new(move |ops| {
                    ops[array_pc] = Instruction::DropRef { src: packed };
                }),
            ),
            (
                "legacy DropRef on unwind exit",
                Box::new(move |ops| {
                    ops[handler_pc] = Instruction::DropRef { src: packed };
                }),
            ),
            (
                "wrong array element type on unwind exit",
                Box::new({
                    let wrong = wrong_u16_array.clone();
                    move |ops| {
                        ops[handler_pc] = Instruction::DropTyped {
                            src: packed,
                            type_ref: wrong.clone(),
                        };
                    }
                }),
            ),
            (
                "wrong owner on unwind exit",
                Box::new(move |ops| {
                    ops[handler_pc] = Instruction::DropTyped {
                        src: scalar,
                        type_ref: TypeRef::Array {
                            element: Box::new(TypeRef::Concrete(TypeId::I16)),
                            length: 3,
                        },
                    };
                }),
            ),
            (
                "missing rethrow (Nop)",
                Box::new(move |ops| {
                    ops[resume_pc - 1] = Instruction::Nop;
                }),
            ),
            (
                "missing rethrow (Ret)",
                Box::new(move |ops| {
                    ops[resume_pc - 1] = Instruction::Ret { value: packed };
                }),
            ),
        ];

        for (label, mutate) in mutations {
            let mut mutated: Vec<Instruction> = instructions.iter().cloned().collect();
            mutate(&mut mutated);
            assert!(
                verify_converted_packed_cleanup(&mutated).is_err(),
                "{route}: negative control '{label}' was unexpectedly accepted"
            );
        }
    }
}

#[test]
fn operand_blocks_do_not_inherit_the_callable_return_demand() {
    let source = r#"
fn take(values: [UInt16; 3]) -> Int { values.len() }
fn probe() -> List<UInt16> {
    let values: [UInt16; 3] = { let input: [UInt16; 3] = [32768, 65535, 1]; input };
    let length = take({ let argument = values; argument });
    [32768, 65535, 1]
}
"#;
    check_payload(source, &[32768, 65535, 1]);
    for (route, module) in source_and_wire(source) {
        let instructions = body(&module, "probe");
        let call = instructions
            .iter()
            .position(|instruction| matches!(instruction, Instruction::Call { .. }))
            .expect("actual operand consumer");
        assert!(
            !instructions
                .iter()
                .take(call)
                .any(|instruction| matches!(instruction, Instruction::NewList { .. })),
            "{route}: initializer or argument acquired a return conversion"
        );
    }
}
