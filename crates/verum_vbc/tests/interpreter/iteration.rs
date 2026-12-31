//! Require an actual successful window and its exact continuation without
//! enabling permanent counters in the VM.
use super::{DispatchResult, FunctionId, InterpreterState, Reg, Value, run};
use crate::{
    FunctionDescriptor, Instruction as I, TypeId, TypeRef, VbcModule,
    bytecode::{decode_instruction, encode_instructions_with_fixup},
    instruction::{BinaryIntOp, CompareOp, Opcode},
    interpreter::{
        Interpreter, InterpreterConfig, InterpreterImage,
        dispatch_table::validate_frame_parameter_convention,
    },
    serialize::serialize_module,
};
use std::sync::Arc;

#[path = "iteration/cycle.rs"]
pub(super) mod cycle;

const ID: FunctionId = FunctionId(0);
fn frame() -> Interpreter {
    step_frame(false)
}

fn step_frame(update: bool) -> Interpreter {
    step_with_flag(update, Reg(3))
}

fn step_with_flag(update: bool, flag: Reg) -> Interpreter {
    step_with_store(update, flag, 0, Reg(1))
}

fn step_with_store(update: bool, flag: Reg, field_idx: u32, value: Reg) -> Interpreter {
    step_with_exit(update, flag, field_idx, value, &[])
}

fn step_with_exit(update: bool, flag: Reg, field_idx: u32, value: Reg, exit: &[I]) -> Interpreter {
    let mut module = VbcModule::new("window".into());
    let mut f = FunctionDescriptor::new(module.intern_string("inspect"));
    f.id = ID;
    f.register_count = 6;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    let mut code = vec![
        I::GetF {
            dst: Reg(1),
            obj: Reg(0),
            field_idx: 0,
        },
        I::GetF {
            dst: Reg(2),
            obj: Reg(0),
            field_idx: 1,
        },
        I::CmpI {
            op: CompareOp::Ge,
            dst: flag,
            a: Reg(1),
            b: Reg(2),
        },
        I::JmpIf {
            cond: flag,
            offset: 5,
        },
        I::GetF {
            dst: Reg(3),
            obj: Reg(0),
            field_idx: 1,
        },
        I::CloneTyped {
            dst: Reg(4),
            src: Reg(3),
            type_ref: TypeRef::Concrete(TypeId::INT),
        },
        I::LoadI {
            dst: Reg(5),
            value: -89,
        },
        I::Ret { value: Reg(4) },
        I::Ret { value: Reg(1) },
    ];
    if update {
        code[3] = I::JmpIf {
            cond: flag,
            offset: 8,
        };
        code.splice(
            7..7,
            [
                I::BinaryI {
                    op: BinaryIntOp::Sub,
                    dst: Reg(1),
                    a: Reg(1),
                    b: Reg(5),
                },
                I::SetF {
                    obj: Reg(0),
                    field_idx,
                    value,
                },
                I::MakeVariantTyped {
                    dst: Reg(1),
                    type_id: TypeId::FIRST_USER + 7,
                    tag: 0,
                    field_count: 1,
                },
            ],
        );
    }
    let branch = code.len() - 1;
    code.splice(branch..branch, exit.iter().cloned());
    encode_instructions_with_fixup(&code, &mut module.bytecode);
    f.bytecode_length = module.bytecode.len() as u32;
    module.add_function(f);
    module.header.function_table_count = 1;
    let mut vm = InterpreterImage::decode(&serialize_module(&module).unwrap())
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    let s = &mut vm.state;
    assert!(!s.transient.enter(0, &s.module));
    for _ in 0..2 {
        s.call_stack.push_frame(ID, 6, 0, Reg(0)).unwrap();
        s.registers.push_frame(6);
        validate_frame_parameter_convention(s).unwrap();
    }
    s.config.count_instructions = false;
    s.global_instruction_count = 1;
    vm
}

#[test]
fn predicate_replaces_either_input_on_both_edges_without_retyping_the_other() {
    for flag in [Reg(1), Reg(2)] {
        let mut vm = step_with_flag(false, flag);
        let s = &mut vm.state;
        for (x, y) in [(7, 11), (11, 7)] {
            let record = pair(s, x, y);
            s.set_reg(Reg(0), record);
            s.set_pc(0);
            s.global_instruction_count = 1;
            assert!(matches!(
                run(s, ID),
                Some((_, _, Ok(DispatchResult::Continue)))
            ));
            let taken = x >= y;
            assert_eq!(s.get_reg(flag), Value::from_bool(taken));
            let (other, expected) = if flag == Reg(1) {
                (Reg(2), y)
            } else {
                (Reg(1), x)
            };
            assert_eq!(s.get_reg(other).try_as_i64(), Some(expected));
            assert_eq!(s.global_instruction_count, if taken { 4 } else { 7 });
            if !taken {
                assert_eq!(s.get_reg(Reg(4)).try_as_i64(), Some(y));
            }
        }
    }

    // Reusing x for the flag kills the integer version. The subtraction
    // must see the new Bool through ordinary dispatch, never the old x.
    let mut vm = step_with_flag(true, Reg(1));
    let s = &mut vm.state;
    let record = pair(s, 7, 11);
    s.set_reg(Reg(0), record);
    assert!(matches!(
        run(s, ID),
        Some((_, _, Ok(DispatchResult::Continue)))
    ));
    assert_eq!(s.get_reg(Reg(1)), Value::from_bool(false));
    assert_eq!(s.global_instruction_count, 7);
    let mut cursor = s.pc() as usize;
    assert!(matches!(
        decode_instruction(&s.module.bytecode, &mut cursor).unwrap(),
        I::BinaryI {
            op: BinaryIntOp::Sub,
            a: Reg(1),
            ..
        }
    ));
    assert_eq!(
        super::memory_collections::direct_record(s, record)
            .unwrap()
            .field(0)
            .unwrap()
            .try_as_i64(),
        Some(7),
    );
}

#[test]
fn wide_update_preserves_the_same_box_in_the_slot_and_the_record() {
    use crate::value::MAX_SMALL_INT;
    let mut vm = step_frame(true);
    let s = &mut vm.state;
    let record = pair(s, MAX_SMALL_INT - 1, MAX_SMALL_INT);
    s.set_reg(Reg(0), record);
    assert!(matches!(
        run(s, ID),
        Some((
            _,
            Opcode::Extended,
            Err(crate::interpreter::InterpreterError::LayoutMismatch { .. })
        ))
    ));
    let value = s.get_reg(Reg(1));
    assert!(value.is_boxed_int());
    assert_eq!(value.try_as_i64(), Some(MAX_SMALL_INT + 88));
    let stored = super::memory_collections::direct_record(s, record)
        .unwrap()
        .field(0)
        .unwrap();
    assert_eq!(stored.bits(), value.bits());
    s.set_pc(0);
    refused(s);
}

fn pair(s: &mut InterpreterState, left: i64, right: i64) -> Value {
    let o = s
        .heap
        .alloc_with_init(TypeId(42_317), 2 * size_of::<Value>(), |data| {
            for (slot, n) in data.chunks_exact_mut(size_of::<Value>()).zip([left, right]) {
                slot.copy_from_slice(&Value::from_i64(n).bits().to_ne_bytes());
            }
        })
        .unwrap();
    Value::from_ptr(o.as_ptr())
}

fn exhausted(tag_owner: TypeId, second: Reg) -> Interpreter {
    step_with_exit(
        false,
        Reg(3),
        0,
        Reg(1),
        &[
            I::GetF {
                dst: Reg(4),
                obj: Reg(0),
                field_idx: 2,
            },
            I::Mov {
                dst: Reg(1),
                src: Reg(4),
            },
            I::JmpNot {
                cond: Reg(1),
                offset: 2,
            },
            I::Ret { value: Reg(1) },
            I::JmpNot {
                cond: second,
                offset: 2,
            },
            I::Ret { value: Reg(2) },
            I::MakeVariantTyped {
                dst: Reg(5),
                type_id: tag_owner.0,
                tag: 0,
                field_count: 0,
            },
            I::Ret { value: Reg(5) },
        ],
    )
}

fn boundary(s: &mut InterpreterState, flag: Value) {
    let fields = [Value::from_i64(13), Value::from_i64(11), flag];
    let record = s
        .heap
        .alloc_with_init(TypeId(42_317), size_of_val(&fields), |bytes| {
            for (slot, v) in bytes.chunks_exact_mut(size_of::<Value>()).zip(fields) {
                slot.copy_from_slice(&v.bits().to_ne_bytes());
            }
        })
        .unwrap();
    s.set_reg(Reg(0), Value::from_ptr(record.as_ptr()));
    s.set_pc(0);
    s.global_instruction_count = 1;
}

#[test]
fn exhausted_guard_rechecks_the_field_and_never_guesses_an_unknown_arm() {
    for second in [Reg(4), Reg(2)] {
        let mut vm = exhausted(TypeId::MAYBE, second);
        let s = &mut vm.state;
        for flag in [
            Value::from_bool(false),
            Value::from_bool(true),
            Value::from_i64(0),
        ] {
            boundary(s, flag);
            let before = s.heap.stats().total_allocs;
            let (_, opcode, result) = run(s, ID).unwrap();
            assert!(matches!(result, Ok(DispatchResult::Continue)));
            let mut pc = s.pc() as usize;
            let next = decode_instruction(&s.module.bytecode, &mut pc).unwrap();
            if second == Reg(4) && flag.is_bool() && !flag.is_truthy() {
                assert_eq!(opcode, Opcode::Extended);
                assert_eq!(s.global_instruction_count, 9);
                assert_eq!(s.get_reg(Reg(1)), flag);
                assert_eq!(s.get_reg(Reg(4)), flag);
                assert!(s.get_reg(Reg(5)).is_regular_ptr());
                assert_eq!(s.heap.stats().total_allocs, before + 1);
                assert!(matches!(next, I::Ret { value: Reg(5) }));
            } else {
                assert_eq!(s.global_instruction_count, 4);
                assert_eq!(s.heap.stats().total_allocs, before);
                assert_eq!(s.get_reg(Reg(1)).try_as_i64(), Some(13));
                assert!(matches!(next, I::GetF { field_idx: 2, .. }));
            }
        }
    }
}

#[test]
fn exhausted_constructor_keeps_the_exact_failing_pc_and_all_prior_versions() {
    use crate::interpreter::dispatch_table::DISPATCH_TABLE;
    let inspect = |lowered: bool| {
        let mut vm = exhausted(TypeId(TypeId::FIRST_USER + 7), Reg(4));
        let s = &mut vm.state;
        boundary(s, Value::from_bool(false));
        let (site, error) = if lowered {
            let (site, _, result) = run(s, ID).unwrap();
            (site, result.unwrap_err())
        } else {
            loop {
                let pc = s.pc() as usize;
                let opcode = s.module.bytecode[pc];
                s.set_pc(pc as u32 + 1);
                match DISPATCH_TABLE[opcode as usize](s) {
                    Ok(DispatchResult::Continue) => s.global_instruction_count += 1,
                    Ok(_) => panic!("unexpected control transfer"),
                    Err(e) => break (pc, e),
                }
            }
        };
        let slots = std::array::from_fn::<_, 5, _>(|i| s.get_reg(Reg(i as u16 + 1)).bits());
        (
            site,
            s.pc(),
            s.global_instruction_count,
            slots,
            format!("{error:?}"),
        )
    };
    assert_eq!(inspect(true), inspect(false));
}

#[test]
fn successful_regions_stop_before_the_exact_untouched_operation() {
    let mut vm = frame();
    let s = &mut vm.state;
    for (left, right, steps, result) in [(7, 11, 7, 4), (11, 11, 4, 1)] {
        let record = pair(s, left, right);
        s.registers.set_absolute(0, record);
        let borrowed = Value::cbgr_regref(0, s.registers.get_generation(0), true);
        s.set_reg(Reg(0), borrowed);
        s.set_pc(0);
        s.global_instruction_count = 1;
        assert!(matches!(
            run(s, ID),
            Some((_, _, Ok(DispatchResult::Continue)))
        ));
        assert_eq!(s.global_instruction_count, steps);
        let mut pc = s.pc() as usize;
        let next = decode_instruction(&s.module.bytecode, &mut pc).unwrap();
        assert!(matches!(next, I::Ret{value} if value==Reg(result)));
        if result == 4 {
            assert_eq!(s.get_reg(Reg(4)).try_as_i64(), Some(right));
            assert_eq!(s.get_reg(Reg(5)).try_as_i64(), Some(-89));
        } else {
            assert_eq!(s.get_reg(Reg(1)).try_as_i64(), Some(left));
        }
    }
}

fn refused(s: &mut InterpreterState) {
    let slots = || {
        (0..6)
            .map(|i| s.get_reg(Reg(i)).bits())
            .collect::<verum_common::List<_>>()
    };
    let initial = slots();
    let count = s.global_instruction_count;
    assert!(run(s, ID).is_none());
    assert_eq!(s.global_instruction_count, count);
    assert_eq!(s.pc(), 0);
    for (i, bits) in initial.iter().enumerate() {
        assert_eq!(s.get_reg(Reg(i as u16)).bits(), *bits);
    }
}

#[test]
fn a_cached_success_carries_no_borrow_or_image_authority() {
    let mut vm = frame();
    let s = &mut vm.state;
    let record = pair(s, 7, 11);
    s.registers.set_absolute(0, record);
    let borrowed = Value::cbgr_regref(0, s.registers.get_generation(0), true);
    s.set_reg(Reg(0), borrowed);
    assert!(matches!(
        run(s, ID),
        Some((_, _, Ok(DispatchResult::Continue)))
    ));
    s.set_pc(0);
    s.registers.bump_generation(0);
    s.registers.set_absolute(0, record);
    refused(s);
    s.set_reg(
        Reg(0),
        Value::cbgr_regref(
            s.reg_base() + 1,
            s.registers.get_generation(s.reg_base() + 1),
            true,
        ),
    );
    s.set_reg(Reg(1), record);
    refused(s);
    s.set_reg(Reg(0), record);
    let addr = record.as_ptr::<u8>() as usize;
    s.cbgr_mutable_ptrs.insert(addr);
    refused(s);
    s.cbgr_mutable_ptrs.remove(&addr);
    s.module = Arc::new((*s.module).clone());
    refused(s);
}

#[test]
fn live_guards_are_checked_even_after_a_plan_was_selected() {
    let mut vm = frame();
    let s = &mut vm.state;
    let record = pair(s, 7, 11);
    s.set_reg(Reg(0), record);
    assert!(matches!(
        run(s, ID),
        Some((_, _, Ok(DispatchResult::Continue)))
    ));
    s.set_pc(0);
    s.grad_recording = true;
    refused(s);
    s.grad_recording = false;
    s.call_stack.current_mut().unwrap().operand_end = 4;
    refused(s);
    s.call_stack.current_mut().unwrap().operand_end = u32::MAX;
    let saved = s.transient.enter(1, &s.module);
    refused(s);
    s.transient.leave(saved);
    s.global_instruction_count = 254;
    refused(s);
    s.global_instruction_count = 1;
    s.config.max_instructions = 5;
    refused(s);
    s.config.max_instructions = 0;
    assert!(matches!(
        run(s, ID),
        Some((_, _, Ok(DispatchResult::Continue)))
    ));
}

#[test]
fn a_store_checks_live_write_authority_then_commits_once_before_constructor_failure() {
    let mut vm = step_frame(true);
    let s = &mut vm.state;
    let record = pair(s, 7, 11);
    s.registers.set_absolute(0, record);
    let generation = s.registers.get_generation(0);
    for mutable in [false, true] {
        s.set_reg(Reg(0), Value::cbgr_regref(0, generation, mutable));
        s.set_pc(0);
        s.global_instruction_count = 1;
        let (site, op, result) = run(s, ID).expect("registered update");
        let error = result.unwrap_err();
        if mutable {
            assert!(matches!(
                error,
                crate::interpreter::InterpreterError::LayoutMismatch { .. }
            ));
            assert_eq!(op, Opcode::Extended);
            assert_eq!(s.global_instruction_count, 10);
        } else {
            assert!(matches!(
                error,
                crate::interpreter::InterpreterError::CapabilityDenied { .. }
            ));
            assert_eq!(op, Opcode::SetF);
            assert_eq!(s.global_instruction_count, 9);
        }
        let mut cursor = site;
        decode_instruction(&s.module.bytecode, &mut cursor).unwrap();
        assert_eq!(s.pc() as usize, cursor);
        let actual = super::memory_collections::direct_record(s, record)
            .unwrap()
            .field(0)
            .unwrap();
        assert_eq!(actual.try_as_i64(), Some(if mutable { 96 } else { 7 }));
        assert_eq!(s.get_reg(Reg(1)).try_as_i64(), Some(96));
        assert_eq!(s.get_reg(Reg(4)).try_as_i64(), Some(11));
    }
}

#[test]
fn direct_store_reborrows_the_current_record_and_its_write_authority() {
    use super::memory_collections::{RecordUpdate, direct_record};
    let mut vm = step_frame(true);
    let s = &mut vm.state;
    let old = pair(s, 7, 11);
    let next = pair(s, 13, 17);
    let field =
        |s: &InterpreterState, v| direct_record(s, v).unwrap().field(0).unwrap().try_as_i64();
    let try_store_scalar = |s: &mut InterpreterState, receiver, index, value| {
        RecordUpdate::borrow(s, receiver)
            .is_some_and(|record| record.try_store_scalar(index, value))
    };
    let value = Value::from_i64(23);
    s.registers.set_absolute(0, old);
    let generation = s.registers.get_generation(0);
    let writable = Value::cbgr_regref(0, generation, true);
    let shared = Value::cbgr_regref(0, generation, false);
    let read = RecordUpdate::borrow(s, shared).unwrap();
    assert_eq!(read.field(0).unwrap().try_as_i64(), Some(7));
    assert!(read.field(usize::MAX).is_none());
    assert!(!read.try_store_scalar(0, value));
    assert!(!try_store_scalar(s, shared, 0, value));
    assert!(!try_store_scalar(s, writable, usize::MAX, value));
    assert!(!try_store_scalar(s, writable, 0, next));
    assert_eq!(field(s, old), Some(7));
    assert!(try_store_scalar(s, writable, 0, value));
    assert_eq!(field(s, old), Some(23));

    s.registers.set_absolute(0, next);
    assert!(try_store_scalar(s, writable, 0, Value::from_i64(31)));
    s.registers.bump_generation(0);
    s.registers.set_absolute(0, next);
    assert!(RecordUpdate::borrow(s, writable).is_none());
    assert!(!try_store_scalar(s, writable, 0, value));
    assert_eq!(field(s, old), Some(23));
    assert_eq!(field(s, next), Some(31));
    assert!(try_store_scalar(s, next, 0, value));
    assert_eq!(field(s, next), Some(23));
}

#[test]
fn forwarded_update_matches_dispatch_at_both_errors_and_with_an_unrelated_result() {
    use crate::interpreter::dispatch_table::DISPATCH_TABLE;
    for (field, src, mutable, expected) in [
        (0, Reg(1), true, 96), // computed update, constructor fails
        (0, Reg(4), true, 11), // SetF reads the saved field, not the subtraction
        (0, Reg(1), false, 7), // read-only receiver
        (2, Reg(1), true, 7),  // out-of-range field
    ] {
        let execute = |lowered: bool| {
            let mut vm = step_with_store(true, Reg(3), field, src);
            let s = &mut vm.state;
            let record = pair(s, 7, 11);
            s.registers.set_absolute(0, record);
            let generation = s.registers.get_generation(0);
            s.set_reg(Reg(0), Value::cbgr_regref(0, generation, mutable));
            let (pc, err) = if lowered {
                s.config.max_instructions = 12;
                refused(s);
                assert_eq!(
                    super::memory_collections::direct_record(s, record)
                        .unwrap()
                        .field(0)
                        .unwrap()
                        .try_as_i64(),
                    Some(7)
                );
                s.config.max_instructions = 13;
                let (site, _, result) = run(s, ID).unwrap();
                (site, result.unwrap_err())
            } else {
                loop {
                    let pc = s.pc() as usize;
                    let opcode = s.module.bytecode[pc];
                    s.set_pc(pc as u32 + 1);
                    match DISPATCH_TABLE[opcode as usize](s) {
                        Ok(DispatchResult::Continue) => s.global_instruction_count += 1,
                        Ok(_) => panic!("unexpected control transfer"),
                        Err(e) => break (pc, e),
                    }
                }
            };
            assert_eq!(
                super::memory_collections::direct_record(s, record)
                    .unwrap()
                    .field(0)
                    .unwrap()
                    .try_as_i64(),
                Some(expected)
            );
            let slots = std::array::from_fn::<_, 6, _>(|i| s.get_reg(Reg(i as u16)).bits());
            (
                pc,
                s.pc(),
                s.global_instruction_count,
                slots,
                format!("{err:?}"),
            )
        };
        assert_eq!(execute(true), execute(false));
    }
}

const CALLER: FunctionId = FunctionId(1);
const SLOTS: u16 = 6;

// The update overwrites its input. The constructor then kills the bound,
// two moves kill the literal and predicate, and DropTyped kills the payload.
// One continuation consumes the result in place, another reads it twice.
fn returning_frame(payload: Reg) -> Interpreter {
    returning_into(payload, None)
}

fn returning_into(payload: Reg, consumer: verum_common::Maybe<&[I]>) -> Interpreter {
    configured_return(payload, consumer, |_| {})
}

fn configured_return(
    payload: Reg,
    consumer: verum_common::Maybe<&[I]>,
    configure: impl FnOnce(&mut VbcModule),
) -> Interpreter {
    use crate::types::{FieldDescriptor, TypeDescriptor, TypeKind, VariantDescriptor, VariantKind};
    let mut module = VbcModule::new("returning".into());
    let owner = TypeId(TypeId::FIRST_USER);
    let int = TypeRef::Concrete(TypeId::INT);
    let mut ty = TypeDescriptor {
        id: owner,
        name: module.intern_string("Turn"),
        kind: TypeKind::Sum,
        ..Default::default()
    };
    ty.variants.push(VariantDescriptor {
        name: module.intern_string("End"),
        ..Default::default()
    });
    let mut item = VariantDescriptor {
        name: module.intern_string("Element"),
        tag: 1,
        kind: VariantKind::Tuple,
        arity: 1,
        payload: Some(int.clone()),
        ..Default::default()
    };
    item.fields.push(FieldDescriptor {
        name: module.intern_string("_0"),
        type_ref: int.clone(),
        declaration_type: Some(int.clone()),
        ..Default::default()
    });
    ty.variants.push(item);
    module.types.push(ty);
    module.header.type_table_count = 1;
    let mut add = |name: &str, id, output: TypeRef, body: &[I]| {
        let mut f = FunctionDescriptor::new(module.intern_string(name));
        f.id = id;
        f.return_type = output;
        f.register_count = SLOTS;
        f.bytecode_offset = module.bytecode.len() as u32;
        encode_instructions_with_fixup(body, &mut module.bytecode);
        f.bytecode_length = module.bytecode.len() as u32 - f.bytecode_offset;
        module.add_function(f);
    };
    add(
        "advance",
        ID,
        TypeRef::Concrete(owner),
        &[
            I::GetF {
                dst: Reg(1),
                obj: Reg(0),
                field_idx: 0,
            },
            I::GetF {
                dst: Reg(2),
                obj: Reg(0),
                field_idx: 1,
            },
            I::CmpI {
                op: CompareOp::Ge,
                dst: Reg(3),
                a: Reg(1),
                b: Reg(2),
            },
            I::JmpIf {
                cond: Reg(3),
                offset: 11,
            },
            I::Mov {
                dst: Reg(4),
                src: Reg(1),
            },
            I::LoadI {
                dst: Reg(5),
                value: 2,
            },
            I::BinaryI {
                op: BinaryIntOp::Add,
                dst: Reg(1),
                a: Reg(1),
                b: Reg(5),
            },
            I::SetF {
                obj: Reg(0),
                field_idx: 0,
                value: Reg(1),
            },
            I::MakeVariantTyped {
                dst: Reg(2),
                type_id: owner.0,
                tag: 1,
                field_count: 1,
            },
            I::SetVariantData {
                variant: Reg(2),
                field: 0,
                value: payload,
            },
            I::Mov {
                dst: Reg(5),
                src: Reg(2),
            },
            I::DropTyped {
                src: payload,
                type_ref: int.clone(),
            },
            I::Mov {
                dst: Reg(3),
                src: Reg(5),
            },
            I::Ret { value: Reg(3) },
            I::MakeVariantTyped {
                dst: Reg(2),
                type_id: owner.0,
                tag: 0,
                field_count: 0,
            },
            I::Ret { value: Reg(2) },
        ],
    );
    add(
        "consume",
        CALLER,
        int,
        consumer.unwrap_or(&[
            I::IsVar {
                dst: Reg(2),
                value: Reg(1),
                tag: 0,
            },
            I::JmpIf {
                cond: Reg(2),
                offset: 2,
            },
            I::GetVariantData {
                dst: Reg(2),
                variant: Reg(1),
                field: 0,
            },
            I::Ret { value: Reg(2) },
            I::IsVar {
                dst: Reg(2),
                value: Reg(1),
                tag: 0,
            },
            I::JmpIf {
                cond: Reg(2),
                offset: 3,
            },
            I::GetVariantData {
                dst: Reg(3),
                variant: Reg(1),
                field: 0,
            },
            I::GetVariantData {
                dst: Reg(4),
                variant: Reg(1),
                field: 0,
            },
            I::Ret { value: Reg(4) },
        ]),
    );
    module.header.function_table_count = 2;
    configure(&mut module);
    let mut vm = InterpreterImage::decode(&serialize_module(&module).unwrap())
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    let s = &mut vm.state;
    assert!(!s.transient.enter(0, &s.module));
    s.config.count_instructions = false;
    let slots = s.module.get_function(CALLER).unwrap().register_count;
    s.call_stack.push_frame(CALLER, slots, 0, Reg(0)).unwrap();
    s.registers.push_frame(slots);
    validate_frame_parameter_convention(s).unwrap();
    vm
}

fn enter(s: &mut InterpreterState, left: i64) -> Value {
    let record = pair(s, left, left + 1);
    s.set_reg(Reg(0), record);
    s.set_pc(0);
    s.call_stack.push_frame(ID, SLOTS, 0, Reg(1)).unwrap();
    s.registers.push_frame(SLOTS);
    validate_frame_parameter_convention(s).unwrap();
    let generation = s.registers.get_generation(0);
    s.set_reg(Reg(0), Value::cbgr_regref(0, generation, true));
    s.global_instruction_count = 1;
    record
}

// The iterator payload overwrites the condition, then its use as the
// first index is live only in the copy. The first read kills the projection.
fn indexed_frame(src: Reg) -> Interpreter {
    returning_into(
        Reg(4),
        Some(&[
            I::IsVar {
                dst: Reg(2),
                value: Reg(1),
                tag: 0,
            },
            I::JmpIf {
                cond: Reg(2),
                offset: 6,
            },
            I::GetVariantData {
                dst: Reg(2),
                variant: Reg(1),
                field: 0,
            },
            I::Mov { dst: Reg(3), src },
            I::LoadI {
                dst: Reg(4),
                value: 1,
            },
            I::GetE {
                dst: Reg(2),
                arr: Reg(5),
                idx: Reg(3),
            },
            I::GetE {
                dst: Reg(4),
                arr: Reg(5),
                idx: Reg(4),
            },
            I::Ret { value: Reg(4) },
        ]),
    )
}

#[test]
fn indexed_step_proves_only_closed_continuations_before_publication() {
    use crate::instruction::{CbgrSubOpcode, RegRange};
    let element = |index| I::CbgrExtended {
        sub_op: CbgrSubOpcode::RefListElement as u8,
        operands: vec![3, 5, index, 1],
    };
    let exact = I::CallG {
        dst: Reg(4),
        func_id: ID.0,
        type_args: vec![],
        args: RegRange {
            start: Reg(0),
            count: 0,
        },
    };
    let sidecar = I::SetCallWitness {
        type_args: vec![TypeRef::Concrete(TypeId::INT)],
    };
    let dynamic = I::CallM {
        dst: Reg(4),
        method_id: 0,
        receiver: Reg(3),
        args: RegRange {
            start: Reg(1),
            count: 0,
        },
    };
    for (projection, before, call, allowed) in [
        (element(2), I::Nop, exact.clone(), true),
        (element(1), I::Nop, exact, false),
        (element(2), sidecar.clone(), dynamic.clone(), false),
        (element(2), I::Nop, dynamic.clone(), false),
        // The hidden method operands cannot observe the earlier lifetime
        // once an unconditional, non-reading replacement has completed.
        (I::LoadUnit { dst: Reg(1) }, sidecar, dynamic, true),
    ] {
        let mut vm = returning_into(
            Reg(4),
            Some(&[
                I::IsVar {
                    dst: Reg(2),
                    value: Reg(1),
                    tag: 0,
                },
                I::JmpIf {
                    cond: Reg(2),
                    offset: 5,
                },
                I::GetVariantData {
                    dst: Reg(2),
                    variant: Reg(1),
                    field: 0,
                },
                projection.clone(),
                before,
                call,
                I::Ret { value: Reg(2) },
            ]),
        );
        let s = &mut vm.state;
        let values = list(s, 2, 19);
        s.set_reg(Reg(5), values);
        enter(s, 0);
        let issued = s.heap.stats().elided_allocs;
        run(s, ID).unwrap().2.unwrap();
        assert_eq!(s.heap.stats().elided_allocs, issued + u64::from(allowed));
        if allowed {
            assert_eq!(s.call_stack.depth(), 1);
            assert_eq!(s.global_instruction_count, 17);
            assert_eq!(s.get_reg(Reg(1)), Value::unit());
            assert_eq!(s.get_reg(Reg(2)).try_as_i64(), Some(0));
            assert_eq!(next(s), projection);
        } else {
            assert_eq!(s.call_stack.depth(), 2);
            assert_eq!(s.global_instruction_count, 9);
        }
    }
}

fn list(s: &mut InterpreterState, len: i64, first: i64) -> Value {
    let data = pair(s, first, first + 1);
    let fields = [Value::from_i64(len), Value::from_i64(2), data];
    let owner = s
        .heap
        .alloc_with_init(TypeId::LIST, size_of_val(&fields), |bytes| {
            for (slot, v) in bytes.chunks_exact_mut(size_of::<Value>()).zip(fields) {
                slot.copy_from_slice(&v.bits().to_ne_bytes());
            }
        })
        .unwrap();
    Value::from_ptr(owner.as_ptr())
}

fn next(s: &InterpreterState) -> I {
    let mut pc = (s.module.get_function(CALLER).unwrap().bytecode_offset + s.pc()) as usize;
    decode_instruction(&s.module.bytecode, &mut pc).unwrap()
}

#[test]
fn return_edge_reuses_the_projected_integer_but_rechecks_every_list_and_budget() {
    let mut vm = indexed_frame(Reg(2));
    let s = &mut vm.state;
    for (start, limit, cost, index, first) in [
        (1, 21, 21, 0, 41),
        (1, 17, 17, 1, 53),
        (1, 20, 18, 0, 73),
        (super::POLL_MASK - 16, 0, 17, 0, 83),
        (super::POLL_MASK - 17, 0, 18, 1, 93),
        (super::POLL_MASK - 20, 0, 21, 1, 103),
    ] {
        let values = list(s, 2, first);
        s.set_reg(Reg(5), values);
        s.set_reg(Reg(3), Value::unit());
        s.set_reg(Reg(4), Value::unit());
        let record = enter(s, index);
        s.global_instruction_count = start;
        s.config.max_instructions = limit;
        assert!(matches!(
            run(s, ID),
            Some((_, _, Ok(DispatchResult::Continue)))
        ));
        assert_eq!(s.global_instruction_count, start + cost - 1);
        assert_eq!(s.call_stack.depth(), 1);
        assert_eq!(s.get_reg(Reg(1)), Value::unit());
        assert_eq!(s.get_reg(Reg(5)), values);
        assert_eq!(
            super::memory_collections::direct_record(s, record)
                .unwrap()
                .field(0)
                .unwrap()
                .try_as_i64(),
            Some(index + 2)
        );
        if cost == 21 {
            assert!(matches!(next(s), I::Ret { value: Reg(4) }));
            assert_eq!(s.get_reg(Reg(2)).try_as_i64(), Some(first + index));
            assert_eq!(s.get_reg(Reg(3)).try_as_i64(), Some(index));
            assert_eq!(s.get_reg(Reg(4)).try_as_i64(), Some(first + 1));
        } else {
            assert_eq!(s.get_reg(Reg(2)).try_as_i64(), Some(index));
            assert_eq!(s.get_reg(Reg(4)), Value::unit());
            if cost == 18 {
                assert!(matches!(next(s), I::LoadI { .. }));
                assert_eq!(s.get_reg(Reg(3)).try_as_i64(), Some(index));
            } else {
                assert!(matches!(next(s), I::Mov { .. }));
                assert_eq!(s.get_reg(Reg(3)), Value::unit());
            }
        }
    }
}

#[test]
fn a_late_bad_index_returns_to_dispatch_after_the_move_and_never_replays_the_store() {
    use crate::interpreter::dispatch_table::DISPATCH_TABLE;
    let mut vm = indexed_frame(Reg(2));
    let s = &mut vm.state;
    let full = list(s, 2, 19);
    s.set_reg(Reg(5), full);
    enter(s, 1);
    run(s, ID).unwrap().2.unwrap();
    assert_eq!(s.global_instruction_count, 21);
    let short = list(s, 1, 47);
    s.set_reg(Reg(5), short);
    let record = enter(s, 0);
    run(s, ID).unwrap().2.unwrap();
    assert_eq!(s.global_instruction_count, 18);
    assert!(matches!(next(s), I::LoadI { .. }));
    assert_eq!(s.get_reg(Reg(2)).try_as_i64(), Some(0));
    assert_eq!(s.get_reg(Reg(3)).try_as_i64(), Some(0));
    assert_eq!(s.get_reg(Reg(4)).try_as_i64(), Some(20));
    for i in 0..3 {
        let pc = s.pc();
        let start = s.module.get_function(CALLER).unwrap().bytecode_offset;
        let opcode = s.module.bytecode[(start + pc) as usize];
        s.set_pc(pc + 1);
        s.global_instruction_count += 1;
        let result = DISPATCH_TABLE[opcode as usize](s);
        assert_eq!(result.is_err(), i == 2);
    }
    assert_eq!(s.get_reg(Reg(2)).try_as_i64(), Some(47));
    assert_eq!(s.get_reg(Reg(4)).try_as_i64(), Some(1));
    assert_eq!(
        super::memory_collections::direct_record(s, record)
            .unwrap()
            .field(0)
            .unwrap()
            .try_as_i64(),
        Some(2)
    );
}

#[test]
fn unrelated_source_does_not_receive_a_projected_index() {
    let mut vm = indexed_frame(Reg(4));
    let s = &mut vm.state;
    let values = list(s, 2, 16);
    s.set_reg(Reg(5), values);
    s.set_reg(Reg(3), Value::unit());
    s.set_reg(Reg(4), Value::from_i64(1));
    enter(s, 0);
    run(s, ID).unwrap().2.unwrap();
    assert_eq!(s.global_instruction_count, 17);
    assert!(matches!(next(s), I::Mov { src: Reg(4), .. }));
    assert_eq!(s.get_reg(Reg(3)), Value::unit());
}

#[test]
fn private_return_forwards_the_selected_version_and_preserves_retired_slots() {
    for (payload, survivor) in [(Reg(4), Reg(1)), (Reg(1), Reg(4))] {
        let mut vm = returning_frame(payload);
        let s = &mut vm.state;
        for left in [7, -80] {
            let record = enter(s, left);
            let base = s.reg_base();
            let retired = base + u32::from(payload.0);
            let kept = base + u32::from(survivor.0);
            let generation = s.registers.get_generation(retired);
            let other = s.registers.get_generation(kept);
            let before = s.heap.stats().clone();
            s.config.max_instructions = 17;
            assert!(matches!(
                run(s, ID),
                Some((_, Opcode::Extended, Ok(DispatchResult::Continue)))
            ));
            assert_eq!(s.global_instruction_count, 17);
            assert_eq!(s.call_stack.depth(), 1);
            assert_eq!(s.registers.top(), usize::from(SLOTS));
            let mut pc = (s.module.get_function(CALLER).unwrap().bytecode_offset + s.pc()) as usize;
            assert!(matches!(
                decode_instruction(&s.module.bytecode, &mut pc).unwrap(),
                I::Ret { value: Reg(2) }
            ));
            assert_eq!(s.heap.stats().total_allocs, before.total_allocs + 1);
            assert_eq!(s.heap.stats().total_frees, before.total_frees + 1);
            assert_eq!(s.heap.stats().elided_allocs, before.elided_allocs + 1);
            assert_eq!(s.get_reg(Reg(1)), Value::unit());
            let expected = |reg| if reg == Reg(1) { left + 2 } else { left };
            assert_eq!(s.get_reg(Reg(2)).try_as_i64(), Some(expected(payload)));
            assert_eq!(s.registers.get(base, payload), Value::unit());
            assert_eq!(
                s.registers.get(base, survivor).try_as_i64(),
                Some(expected(survivor))
            );
            let vacant = s.registers.get(base, Reg(2));
            assert!(vacant.is_regular_ptr());
            for copy in [Reg(3), Reg(5)] {
                assert_eq!(s.registers.get(base, copy).bits(), vacant.bits());
            }
            let plan = s.transient.iterations.selected(0);
            assert_eq!(plan.returning.as_ref().unwrap().surviving, 1);
            assert_eq!(
                super::memory_collections::direct_record(s, record)
                    .unwrap()
                    .field(0)
                    .unwrap()
                    .try_as_i64(),
                Some(left + 2)
            );
            // Re-open the same register range to inspect both generation deltas.
            assert_eq!(s.registers.push_frame(SLOTS), base);
            assert_eq!(s.registers.get_generation(retired), generation + 3);
            assert_eq!(s.registers.get_generation(kept), other + 2);
            s.registers.pop_frame(base);
        }
    }
}

#[test]
fn a_cached_projection_never_skips_publication_across_a_limit_or_a_poll() {
    for (limit, start) in [(16, 1), (0, super::POLL_MASK - 15)] {
        let mut vm = returning_frame(Reg(4));
        let s = &mut vm.state;
        enter(s, 12);
        assert!(matches!(
            run(s, ID),
            Some((_, _, Ok(DispatchResult::Continue)))
        ));
        assert_eq!(s.call_stack.depth(), 1);
        let record = enter(s, 37);
        if limit == 0 {
            s.config.cancel_flag = Some(std::sync::Arc::new(std::sync::atomic::AtomicBool::new(
                false,
            )));
        }
        s.global_instruction_count = start;
        s.config.max_instructions = limit;
        let before = s.heap.stats().clone();
        assert!(matches!(
            run(s, ID),
            Some((_, Opcode::Extended, Ok(DispatchResult::Continue)))
        ));
        assert_eq!(s.call_stack.depth(), 2);
        assert_eq!(s.global_instruction_count, start + 8);
        assert_eq!(s.heap.stats().elided_allocs, before.elided_allocs);
        assert_eq!(s.heap.stats().total_allocs, before.total_allocs + 1);
        assert_eq!(s.heap.stats().total_frees, before.total_frees);
        assert_eq!(s.get_reg(Reg(1)).try_as_i64(), Some(39));
        assert!(s.get_reg(Reg(2)).is_regular_ptr());
        assert_eq!(s.get_reg(Reg(3)), Value::from_bool(false));
        assert_eq!(s.get_reg(Reg(4)).try_as_i64(), Some(37));
        assert_eq!(s.get_reg(Reg(5)).try_as_i64(), Some(2));
        let mut pc = s.pc() as usize;
        assert!(matches!(
            decode_instruction(&s.module.bytecode, &mut pc).unwrap(),
            I::SetVariantData { value: Reg(4), .. }
        ));
        assert_eq!(
            super::memory_collections::direct_record(s, record)
                .unwrap()
                .field(0)
                .unwrap()
                .try_as_i64(),
            Some(39)
        );
    }
}

#[test]
fn boxed_return_forwards_the_stored_word_only_with_a_complete_single_use() {
    use crate::{interpreter::dispatch_table::DISPATCH_TABLE, value::MAX_SMALL_INT};
    for (twice, limited) in [(false, false), (false, true), (true, false)] {
        let mut vm = returning_frame(Reg(1));
        let s = &mut vm.state;
        enter(s, 7);
        assert!(matches!(
            run(s, ID),
            Some((_, _, Ok(DispatchResult::Continue)))
        ));
        assert_eq!(s.call_stack.depth(), 1);
        let left = if twice { 9 } else { MAX_SMALL_INT - 1 };
        let record = enter(s, left);
        if twice {
            let offset = s.module.get_function(CALLER).unwrap().bytecode_offset as usize;
            let mut pc = offset;
            for _ in 0..4 {
                decode_instruction(&s.module.bytecode, &mut pc).unwrap();
            }
            s.call_stack.current_mut().unwrap().return_pc = (pc - offset) as u32;
        }
        // The private projection finishes at 17. One step less must publish
        // the real wrapper even when this return was folded on the last visit.
        if limited {
            s.config.max_instructions = 16;
        }
        let before = s.heap.stats().clone();
        assert!(matches!(
            run(s, ID),
            Some((_, Opcode::Extended, Ok(DispatchResult::Continue)))
        ));
        if !twice && !limited {
            assert_eq!(s.global_instruction_count, 17);
            assert_eq!(s.call_stack.depth(), 1);
            assert!(matches!(next(s), I::Ret { value: Reg(2) }));
            assert_eq!(s.get_reg(Reg(1)), Value::unit());
            let result = s.get_reg(Reg(2));
            assert!(result.is_boxed_int());
            assert_eq!(result.try_as_i64(), Some(left + 2));
            let stored = super::memory_collections::direct_record(s, record)
                .unwrap()
                .field(0)
                .unwrap();
            assert_eq!(result.bits(), stored.bits());
            assert_eq!(s.heap.stats().total_allocs, before.total_allocs + 1);
            assert_eq!(s.heap.stats().total_frees, before.total_frees + 1);
            assert_eq!(s.heap.stats().elided_allocs, before.elided_allocs + 1);
            continue;
        }
        assert_eq!(s.global_instruction_count, 9);
        assert_eq!(s.heap.stats().total_allocs, before.total_allocs + 1);
        assert_eq!(s.heap.stats().total_frees, before.total_frees);
        s.config.max_instructions = 0;
        assert_eq!(s.heap.stats().elided_allocs, before.elided_allocs);
        assert_eq!(s.call_stack.depth(), 2);
        let updated = s.get_reg(Reg(1));
        assert_eq!(updated.is_boxed_int(), !twice);
        assert_eq!(updated.try_as_i64(), Some(left + 2));
        assert_eq!(
            updated.bits(),
            super::memory_collections::direct_record(s, record)
                .unwrap()
                .field(0)
                .unwrap()
                .bits()
        );
        // Resume ordinary dispatch. The ticket expires only on the last
        // actual read, without changing the old cursor position again.
        for _ in 0..8 + usize::from(twice) {
            let f = s
                .module
                .get_function(s.call_stack.current().unwrap().function)
                .unwrap();
            let opcode = s.module.bytecode[(f.bytecode_offset + s.pc()) as usize];
            s.set_pc(s.pc() + 1);
            s.global_instruction_count += 1;
            DISPATCH_TABLE[opcode as usize](s).unwrap();
        }
        assert_eq!(s.call_stack.depth(), 1);
        assert_eq!(s.heap.stats().total_frees, before.total_frees + 1);
        assert_eq!(s.get_reg(Reg(1)), Value::unit());
        for dst in if twice { &[3, 4][..] } else { &[2][..] } {
            assert_eq!(s.get_reg(Reg(*dst)).bits(), updated.bits());
        }
    }
}

#[test]
fn colliding_return_sites_share_no_authority_or_payload() {
    use crate::interpreter::{dispatch_table::DISPATCH_TABLE, transient::Candidate};
    const _: () = assert!(size_of::<Candidate>() <= 4 * size_of::<Value>());
    let mut vm = returning_frame(Reg(4));
    let s = &mut vm.state;
    // Only the destination changes. These sites probe the same cluster, but
    // only r1 is consumed by the caller's tag test and scalar projection.
    for (left, dst) in [(37, 3), (-9, 4), (7, 1), (3, 2), (6, 1), (11, 3), (41, 1)] {
        enter(s, left);
        s.call_stack.current_mut().unwrap().return_reg = Reg(dst);
        let before = s.heap.stats().elided_allocs;
        run(s, ID).unwrap().2.unwrap();
        if dst == 1 {
            assert_eq!(s.call_stack.depth(), 1);
            assert_eq!(s.heap.stats().elided_allocs, before + 1);
            assert_eq!(s.get_reg(Reg(2)).try_as_i64(), Some(left));
        } else {
            assert_eq!(s.call_stack.depth(), 2);
            assert_eq!(s.heap.stats().elided_allocs, before);
            let object = s.get_reg(Reg(2));
            assert!(object.is_regular_ptr());
            for _ in 0..5 {
                let pc = s.pc();
                let opcode = s.module.bytecode[pc as usize];
                s.set_pc(pc + 1);
                s.global_instruction_count += 1;
                DISPATCH_TABLE[opcode as usize](s).unwrap();
            }
            assert_eq!(s.call_stack.depth(), 1);
            assert_eq!(s.get_reg(Reg(dst)).bits(), object.bits());
        }
    }
}

#[test]
fn a_projection_can_cross_only_an_unobservable_poll_at_commit() {
    use std::sync::{Arc, atomic::AtomicBool};
    use std::time::{Duration, Instant};

    for (cancel, timeout, armed, expired, folded) in [
        (None, 0, false, false, true),
        (None, 60_000, true, false, true),
        (None, 60_000, true, true, false),
        (None, 60_000, false, false, false),
        (Some(false), 0, false, false, false),
        (Some(true), 0, false, false, false),
    ] {
        let mut vm = returning_frame(Reg(4));
        let s = &mut vm.state;
        enter(s, 12);
        assert!(matches!(
            run(s, ID),
            Some((_, _, Ok(DispatchResult::Continue)))
        ));
        assert_eq!(s.call_stack.depth(), 1);
        let record = enter(s, 37);
        let start = super::POLL_MASK - 15;
        s.global_instruction_count = start;
        s.config.max_instructions = start + 16;
        s.config.cancel_flag = cancel.map(|value| Arc::new(AtomicBool::new(value)));
        s.config.timeout_ms = timeout;
        s.dispatch_deadline = armed.then(|| {
            if expired {
                Instant::now() - Duration::from_secs(1)
            } else {
                Instant::now() + Duration::from_secs(60)
            }
        });
        let before = s.heap.stats().clone();
        assert!(matches!(
            run(s, ID),
            Some((_, Opcode::Extended, Ok(DispatchResult::Continue)))
        ));
        assert_eq!(
            s.global_instruction_count,
            start + if folded { 16 } else { 8 }
        );
        assert_eq!(s.heap.stats().total_allocs, before.total_allocs + 1);
        assert_eq!(
            s.heap.stats().elided_allocs,
            before.elided_allocs + u64::from(folded)
        );
        assert_eq!(
            s.heap.stats().total_frees,
            before.total_frees + u64::from(folded)
        );
        assert_eq!(
            super::memory_collections::direct_record(s, record)
                .unwrap()
                .field(0)
                .unwrap()
                .try_as_i64(),
            Some(39)
        );
        if folded {
            assert_eq!(s.call_stack.depth(), 1);
            assert_eq!(s.get_reg(Reg(2)).try_as_i64(), Some(37));
        } else {
            assert_eq!(s.call_stack.depth(), 2);
            assert!(s.get_reg(Reg(2)).is_regular_ptr());
        }
    }
}
