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
        &[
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
        ],
    );
    module.header.function_table_count = 2;
    let mut vm = InterpreterImage::decode(&serialize_module(&module).unwrap())
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    let s = &mut vm.state;
    assert!(!s.transient.enter(0, &s.module));
    s.config.count_instructions = false;
    s.call_stack.push_frame(CALLER, SLOTS, 0, Reg(0)).unwrap();
    s.registers.push_frame(SLOTS);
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
fn another_consumer_or_a_boxed_payload_keeps_the_real_result_after_a_fold() {
    use crate::{interpreter::dispatch_table::DISPATCH_TABLE, value::MAX_SMALL_INT};
    for twice in [false, true] {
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
        let before = s.heap.stats().clone();
        assert!(matches!(
            run(s, ID),
            Some((_, Opcode::Extended, Ok(DispatchResult::Continue)))
        ));
        assert_eq!(s.global_instruction_count, 9);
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
