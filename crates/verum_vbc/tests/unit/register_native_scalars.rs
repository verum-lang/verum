use super::{Reg, RegRange, RegisterFile, TaskRegisters, Value};
use crate::module::CType;

fn untraced() -> bool {
    !super::env_flags::is_set(super::Flag::TrapSelfref)
}

#[test]
fn exposed_wide_seed_blocks_only_the_overlapping_runtime_window() {
    use crate::value::ValueTableUsage;

    let mut file = RegisterFile::new();
    file.push_frame(2);
    let base = file.push_frame(3);
    file.set(base, Reg(1), Value::try_from_i64(i64::MAX).unwrap());
    let slot = file.physical_slot(base + 1);
    assert!(!file.has_native_cell_in_window(base, 3));
    file.expose_scalar(slot, CType::I64, 8).unwrap();
    let before = ValueTableUsage::current_thread().boxed_i64.entries;
    assert!(file.has_native_cell_in_window(base, 3));
    assert!(!file.has_native_cell_in_window(0, 2));
    assert!(!file.has_native_cell_in_window(base, 1));
    assert_eq!(ValueTableUsage::current_thread().boxed_i64.entries, before);
}

#[test]
fn seeded_windows_match_slotwise_push_and_pop_across_the_inline_boundary() {
    let mut ordinary = RegisterFile::with_capacity(32);
    let mut seeded = RegisterFile::with_capacity(32);
    for file in [&mut ordinary, &mut seeded] {
        file.push_frame(2);
        file.push_frame(12);
        for i in 0..12 {
            file.set(2, Reg(i), Value::from_i64(-100 - i64::from(i)));
        }
        // Stale words in the previous invocation must not become locals.
        let previous = file.push_frame(12);
        for i in 0..12 {
            file.set(previous, Reg(i), Value::from_bool(true));
        }
        file.pop_frame(previous);
    }
    for receiver in [None, Some(Value::from_f64(-0.0))] {
        let prefix = u16::from(receiver.is_some());
        for width in prefix..=11 {
            for arguments in 0..=width - prefix {
                let start = if arguments == 0 { u16::MAX } else { 12 - arguments };
                let args = RegRange::new(Reg(start), arguments as u8);
                let accepted = seeded.try_push_call(2, 14, width, args, receiver);
                assert_eq!(accepted, untraced());
                if !accepted {
                    assert_eq!(seeded.top(), 14);
                    continue;
                }
                let base = ordinary.push_frame(width);
                if let Some(value) = receiver {
                    ordinary.set(base, Reg(0), value);
                }
                for i in 0..arguments {
                    let value = ordinary.get(2, Reg(start + i));
                    ordinary.set(base, Reg(prefix + i), value);
                }
                assert_eq!(ordinary.top(), seeded.top());
                assert!(ordinary.registers.iter().zip(&seeded.registers)
                    .all(|(a, b)| a.to_bits() == b.to_bits()));
                assert_eq!(ordinary.slot_generations, seeded.slot_generations);
                assert_eq!(ordinary.slot_epochs, seeded.slot_epochs);
                let mut expected = seeded.slot_generations.clone();
                for generation in &mut expected[14..seeded.top()] {
                    *generation += 1;
                }
                ordinary.pop_frame(base);
                seeded.pop_frame(base);
                assert_eq!(seeded.top(), 14);
                assert_eq!(seeded.slot_generations, expected);
                assert_eq!(ordinary.slot_generations, expected);
            }
        }
    }
}

#[test]
fn shrinking_a_paged_frame_retires_cells_before_reusing_pages() {
    let mut file = RegisterFile::new();
    let mut parked = TaskRegisters::default();
    file.push_frame(1);
    file.set(0, Reg(0), Value::from_i64(61));
    let parked_generation = file.get_generation_epoch(0);
    file.switch_task(&mut parked);
    let page = super::RegisterPages::from_root(1).reserve(1).unwrap() as u16;
    file.push_frame(page - 1);
    let base = file.push_frame(page + 2);
    let parent = file.physical_slot(base - 1);
    let parent_generation = file.get_generation_epoch(parent);
    let kept = file.physical_slot(base);
    let removed = file.physical_slot(base + u32::from(page) + 1);
    file.set(base, Reg(0), Value::from_i64(9));
    file.set(base, Reg(page + 1), Value::from_i64(267));
    let a = file.expose_scalar(kept, CType::U8, 1).unwrap();
    let b = file.expose_scalar(removed, CType::U8, 1).unwrap();
    let previous = file.get_generation_epoch(removed);
    file.replace_tail_frame(base, page + 2, 2, RegRange::new(Reg(page + 1), 1));
    assert_eq!(file.get(base, Reg(0)).as_i64(), 11);
    assert!(file.get(base, Reg(1)).is_unit());
    assert!(file.is_retired_scalar_address(a as usize));
    assert!(file.is_retired_scalar_address(b as usize));
    assert!(!file.is_live_slot(removed));
    assert_eq!(file.get_generation_epoch(parent), parent_generation);
    let next = file.push_frame(page);
    assert_eq!(file.physical_slot(next + u32::from(page) - 1), removed);
    assert!(!file.validate_ref(removed, previous.0, previous.1));
    file.pop_frame(base);
    assert!(!file.is_live_slot(kept));
    assert!(!file.is_live_slot(removed));
    assert_eq!(file.get_generation_epoch(parent), parent_generation);
    file.switch_task(&mut parked);
    assert_eq!(file.get_generation_epoch(0), parked_generation);
    assert_eq!(file.get(0, Reg(0)).as_i64(), 61);
}

#[test]
fn method_frame_preserves_receiver_bits_arguments_and_slot_lifetimes() {
    let mut ordinary = RegisterFile::with_capacity(32);
    let mut seeded = RegisterFile::with_capacity(32);
    for file in [&mut ordinary, &mut seeded] {
        file.push_frame(4);
        file.set(0, Reg(1), Value::from_f64(-0.0));
        file.set(0, Reg(2), Value::from_i64(73));
        file.set(0, Reg(3), Value::from_bool(true));
    }
    for (width, n) in [(1, 0), (12, 0), (4, 3), (8, 1), (12, 2)] {
        let receiver = Value::cbgr_regref(2, ordinary.get_generation(2), true);
        let args = RegRange::new(Reg(1), n);
        assert_eq!(seeded.try_push_call(0, 4, width, args, Some(receiver)), untraced());
        if !untraced() {
            assert_eq!(seeded.top(), 4);
            return;
        }
        let base = ordinary.push_frame(width);
        ordinary.set(base, Reg(0), receiver);
        for i in 1..=u16::from(n) {
            ordinary.set(base, Reg(i), ordinary.get(0, Reg(i)));
        }
        assert_eq!(ordinary.top(), seeded.top());
        for slot in 0..4 + u32::from(width) {
            assert_eq!(ordinary.get_absolute(slot).to_bits(), seeded.get_absolute(slot).to_bits());
            assert_eq!(ordinary.get_generation_epoch(slot), seeded.get_generation_epoch(slot));
        }
        ordinary.pop_frame(base);
        seeded.pop_frame(base);
    }
}

#[test]
fn rejected_method_frame_preserves_the_entire_register_window() {
    let mut file = RegisterFile::with_capacity(7);
    file.push_frame(1);
    let caller = file.push_frame(3);
    for i in 0..3 {
        file.set(caller, Reg(i), Value::from_i64(19 - i64::from(i)));
    }
    let callee = file.push_frame(3);
    file.set(callee, Reg(0), Value::from_f64(-0.0));
    file.pop_frame(callee);
    let receiver = Some(Value::cbgr_regref(caller, file.get_generation(caller), false));
    let words = file.registers.clone();
    let generations = file.slot_generations.clone();
    let epochs = file.slot_epochs.clone();
    for (base, width, start, n) in [
        (callee, 0, 0, 0), // no room for self
        (callee, 2, 0, 2), // arguments fit only without self
        (callee, 3, 2, 2), // reads the first callee slot
        (callee, 3, u16::MAX, 1),
        (callee - 1, 2, 0, 1),
        (callee, 4, 0, 1), // requires growth
    ] {
        assert!(!file.try_push_call(caller, base, width, RegRange::new(Reg(start), n), receiver));
        assert_eq!(file.top(), callee as usize);
        assert_eq!(file.slot_generations, generations);
        assert_eq!(file.slot_epochs, epochs);
        assert!(file.registers.iter().zip(&words).all(|(a, b)| a.to_bits() == b.to_bits()));
    }
}

#[test]
fn direct_and_paged_slots_preserve_the_same_words_across_growth() {
    let mut flat = RegisterFile::with_capacity(2);
    let mut paged = RegisterFile::with_capacity(2);
    let mut other = TaskRegisters::default();
    for file in [&mut flat, &mut paged] {
        file.push_frame(2);
        file.set(0, Reg(2), Value::from_bool(false));
        assert!(file.get(0, Reg(2)).is_unit());
        assert!(!file.direct_access());
        file.set(0, Reg(0), Value::from_i64(73));
        assert_eq!(file.direct_access(), untraced());
        file.set(0, Reg(2), Value::from_bool(true));
        assert!(file.get(0, Reg(2)).is_unit());
    }
    paged.switch_task(&mut other);
    assert!(!paged.direct_access());
    // The other task has no live slots yet. It must not touch the parked root.
    paged.set(0, Reg(0), Value::from_i64(17));
    assert!(paged.get(0, Reg(0)).is_unit());
    paged.push_frame(2);
    assert_ne!(paged.physical_slot(0), 0);
    assert_eq!(flat.push_frame(256), 2);
    assert_eq!(paged.push_frame(256), 2);
    let words = [
        (0, Value::from_i64(-11)),
        (1, Value::from_bool(true)),
        (61, Value::from_f64(-0.0)),
        (62, Value::cbgr_regref(0, 2, true)),
        (127, Value::cbgr_regref(0, 2, false)),
        (128, Value::nil()),
        (255, Value::from_i64(513)),
    ];
    for (reg, word) in words {
        flat.set(2, Reg(reg), word);
        paged.set(2, Reg(reg), word);
    }
    assert_eq!(flat.direct_access(), untraced());
    assert!(!paged.direct_access());
    for (reg, word) in words {
        assert_eq!(flat.get(2, Reg(reg)).to_bits(), word.to_bits());
        assert_eq!(paged.get(2, Reg(reg)).to_bits(), word.to_bits());
    }
    paged.pop_frame(0);
    paged.switch_task(&mut other);
    assert_eq!(paged.get(0, Reg(0)).as_i64(), 73);
    assert!(!paged.try_push_call(0, 2, 1, RegRange::new(Reg(0), 1), None));
    assert!(!paged.try_push_call(0, 2, 1, RegRange::new(Reg(0), 0), Some(Value::unit())));
    paged.clear();
    assert!(!paged.direct_access());
    paged.push_frame(1);
    assert!(paged.get(0, Reg(0)).is_unit());
    paged.set(0, Reg(0), Value::from_bool(true));
    assert_eq!(paged.direct_access(), untraced());
}

#[test]
fn a_plain_call_observes_the_write_trap_even_before_the_first_relative_store() {
    let mut file = RegisterFile::with_capacity(4);
    file.push_frame(2);
    file.set_absolute(0, Value::from_i64(73));
    assert!(!file.direct_access());
    let arg = RegRange::new(Reg(0), 1);
    assert!(!file.try_push_call(0, 2, 3, arg, None));
    assert!(!file.direct_access());
    assert_eq!(file.try_push_call(0, 2, 2, arg, None), untraced());
    assert_eq!(file.direct_access(), untraced());
    if untraced() {
        assert_eq!(file.get(2, Reg(0)).as_i64(), 73);
        assert!(file.get(2, Reg(1)).is_unit());
        file.pop_frame(2);
    }
    assert_eq!(file.top(), 2);
    file.clear();
    assert!(!file.direct_access());
}

#[test]
fn native_slots_revoke_direct_access_until_the_last_cell_retires() {
    let mut file = RegisterFile::with_capacity(8);
    file.push_frame(2);
    file.set(0, Reg(0), Value::from_i64(257));
    file.set(0, Reg(1), Value::from_i64(258));
    assert!(file.expose_scalar(0, CType::Bool, 1).is_none());
    assert_eq!(file.direct_access(), untraced());
    let (generation, epoch) = file.get_generation_epoch(1);
    let first = file.expose_scalar(0, CType::U8, 1).unwrap();
    assert!(!file.direct_access());
    let second = file.expose_scalar(1, CType::U8, 1).unwrap();
    assert_eq!(file.get(0, Reg(0)).as_i64(), 1);
    file.set(0, Reg(0), Value::unit());
    assert!(file.is_retired_scalar_address(first as usize));
    assert!(!file.direct_access());
    assert!(!file.try_push_call(0, 2, 2, RegRange::new(Reg(0), 2), None));
    assert!(!file.try_push_call(0, 2, 3, RegRange::new(Reg(0), 2), Some(Value::unit())));
    assert_eq!(file.top(), 2);
    file.set(0, Reg(1), Value::from_i64(513));
    assert_eq!(file.get(0, Reg(1)).as_i64(), 1);
    assert!(file.validate_ref(1, generation, epoch));
    file.bump_generation(1);
    assert!(file.is_retired_scalar_address(second as usize));
    assert!(!file.validate_ref(1, generation, epoch));
    file.set(0, Reg(0), Value::from_i64(123));
    assert_eq!(file.direct_access(), untraced());
    assert_eq!(file.get(0, Reg(1)).as_i64(), 1);
    file.clear();
    file.push_frame(2);
    assert!(file.get(0, Reg(1)).is_unit());
    assert!(!file.validate_ref(1, generation, epoch));
}

#[test]
fn exposed_and_ordinary_slots_coexist_until_the_last_cell_is_retired() {
    let mut file = RegisterFile::new();
    let caller = file.push_frame(3);
    let base = file.push_frame(2);
    let slot = file.physical_slot(base);
    file.set(base, Reg(0), Value::from_i64(258));
    assert_eq!(file.get_absolute(slot).as_i64(), 258);

    let address = file.expose_scalar(slot, CType::U8, 1).unwrap();
    assert_eq!(file.get(base, Reg(0)).as_i64(), 2);
    assert!(file.live_slot_mut(slot).is_none());

    // The same logical register in the caller has no native storage.
    file.set(caller, Reg(0), Value::from_i64(259));
    assert_eq!(file.get(caller, Reg(0)).as_i64(), 259);
    file.set_absolute(slot + 1, Value::from_i64(260));
    assert_eq!(file.get(base, Reg(1)).as_i64(), 260);

    file.set(base, Reg(0), Value::from_i64(511));
    assert_eq!(file.get_absolute(slot).as_i64(), 255);
    file.set_absolute(slot, Value::from_i64(257));
    assert_eq!(file.get(base, Reg(0)).as_i64(), 1);
    assert_eq!(file.exposed_scalar(slot), Some((address, CType::U8, 1)));

    file.set(base, Reg(0), Value::from_bool(true));
    assert!(file.get_absolute(slot).as_bool());
    assert!(file.native_scalars.is_empty());
    assert!(file.exposed_scalar_at(address as usize).is_none());
    assert!(file.is_retired_scalar_address(address as usize));
    assert!(file.live_slot_mut(slot).is_some());
    file.set_absolute(slot, Value::from_i64(512));
    assert_eq!(file.get(base, Reg(0)).as_i64(), 512);
}

#[test]
fn task_pages_and_generation_changes_follow_physical_cells() {
    let mut file = RegisterFile::new();
    let parent = file.push_frame(1);
    file.set(parent, Reg(0), Value::from_i64(255));
    let parent_address = file.expose_scalar(parent, CType::I8, 1).unwrap();
    let mut other = TaskRegisters::default();
    file.switch_task(&mut other);
    let child = file.push_frame(1);
    let slot = file.physical_slot(child);
    assert_eq!(parent, child);
    assert_ne!(slot, parent);

    file.set(child, Reg(0), Value::from_i64(999));
    assert_eq!(file.get(child, Reg(0)).as_i64(), 999);
    let address = file.expose_scalar(slot, CType::U8, 1).unwrap();
    let generation = file.get_generation(slot);
    // A native write changes only the cell. Both reads and detachment
    // must use its current value instead of the stale ordinary slot.
    assert!(
        file.native_scalars
            .get(&slot)
            .unwrap()
            .write(Value::from_i64(37))
    );
    assert_eq!(file.get(child, Reg(0)).as_i64(), 37);
    file.bump_generation(slot);
    assert_eq!(file.get_generation(slot), generation + 1);
    assert_eq!(file.get_absolute(slot).as_i64(), 37);
    assert!(file.is_retired_scalar_address(address as usize));
    assert!(file.exposed_scalar(slot).is_none());

    file.pop_frame(child);
    file.switch_task(&mut other);
    assert_eq!(file.get(parent, Reg(0)).as_i64(), -1);
    assert_eq!(
        file.exposed_scalar(parent),
        Some((parent_address, CType::I8, 1))
    );
    file.pop_frame(parent);
    assert!(file.native_scalars.is_empty());
    assert!(file.is_retired_scalar_address(parent_address as usize));
}

#[test]
fn numeric_method_preserves_witness_and_tape_across_a_paged_return() {
    use crate::{
        FunctionDescriptor, FunctionId, TypeId, TypeRef, VbcModule,
        bytecode::encode_instruction,
        instruction::{Instruction as I, Opcode},
        interpreter::{
            InterpreterState, autodiff::TensorId,
            dispatch_table::{DISPATCH_TABLE, DispatchResult},
        },
        module::ParamDescriptor,
    };
    let mut module = VbcModule::new("method_window".into());
    let name = module.intern_string("Float.project");
    let mut caller = FunctionDescriptor::new(module.intern_string("entry"));
    caller.id = FunctionId(0);
    caller.register_count = 4;
    caller.return_type = TypeRef::Concrete(TypeId::FLOAT);
    caller.has_source_body = true;
    let resume = encode_instruction(
        &I::CallM {
            dst: Reg(0),
            receiver: Reg(1),
            method_id: name.0,
            args: RegRange::new(Reg(2), 2),
        },
        &mut module.bytecode,
    ) as u32;
    encode_instruction(&I::Ret { value: Reg(0) }, &mut module.bytecode);
    caller.bytecode_length = module.bytecode.len() as u32;
    module.add_function(caller);
    let mut method = FunctionDescriptor::new(name);
    method.id = FunctionId(1);
    method.register_count = 4;
    method.return_type = TypeRef::Concrete(TypeId::FLOAT);
    method.has_source_body = true;
    for parameter in ["self", "left", "right"] {
        method.params.push(ParamDescriptor {
            name: module.intern_string(parameter),
            type_ref: TypeRef::Concrete(TypeId::FLOAT),
            ..Default::default()
        });
    }
    method.bytecode_offset = module.bytecode.len() as u32;
    method.bytecode_length = encode_instruction(&I::Ret { value: Reg(1) }, &mut module.bytecode) as u32;
    module.add_function(method);
    module.header.function_table_count = 2;

    let mut state = InterpreterState::new(module.into());
    state.call_stack.push_frame(FunctionId(0), 4, 0, Reg(0)).unwrap();
    state.call_stack.set_generic_witnesses(Box::new([TypeRef::Concrete(TypeId::INT)]));
    state.pending_call_witness = Some([TypeRef::Concrete(TypeId::FLOAT)].into());
    let mut parked = TaskRegisters::default();
    state.registers.push_frame(1);
    state.registers.switch_task(&mut parked);
    state.registers.push_frame(4);
    let caller_slot = state.registers.physical_slot(0);
    assert_ne!(caller_slot, 0);
    let callee = state.registers.push_frame(4);
    let callee_slot = state.registers.physical_slot(callee);
    state.registers.pop_frame(callee);
    // Three identical values with different histories. Only the receiver
    // and the first argument have an origin in this invocation.
    for index in 1..4 {
        state.set_reg(Reg(index), Value::from_f64(3.25));
    }
    let receiver = (TensorId(7), 3.25f64.to_bits());
    let argument = (TensorId(8), 3.25f64.to_bits());
    state.grad_reg_nodes.insert(caller_slot + 1, receiver);
    state.grad_reg_nodes.insert(caller_slot + 2, argument);
    state.grad_reg_nodes.insert(callee_slot + 2, argument);
    state.grad_recording = true;
    state.set_pc(1);
    let call = DISPATCH_TABLE[Opcode::CallM as usize];
    assert!(matches!(call(&mut state), Ok(DispatchResult::Continue)));
    assert_eq!(state.pc(), 0);
    assert_eq!(state.reg_base(), callee);
    assert!(state.pending_call_witness.is_none());
    assert_eq!(state.call_stack.current_generic_witnesses().unwrap(), &[TypeRef::Concrete(TypeId::FLOAT)]);
    assert_eq!(state.grad_reg_nodes.get(&callee_slot), Some(&receiver));
    assert_eq!(state.grad_reg_nodes.get(&(callee_slot + 1)), Some(&argument));
    assert!(!state.grad_reg_nodes.contains_key(&(callee_slot + 2)));
    assert!(state.get_reg(Reg(3)).is_unit());
    state.set_pc(1);
    let ret = DISPATCH_TABLE[Opcode::Ret as usize];
    assert!(matches!(ret(&mut state), Ok(DispatchResult::Continue)));
    assert_eq!(state.pc(), resume);
    assert_eq!(state.call_stack.current_generic_witnesses().unwrap(), &[TypeRef::Concrete(TypeId::INT)]);
    assert_eq!(state.registers.top(), 4);
    assert_eq!(state.get_reg(Reg(0)).try_as_f64(), Some(3.25));
    assert_eq!(state.grad_reg_nodes.get(&caller_slot), Some(&argument));
}

#[test]
fn call_rolls_back_a_refused_page_and_retries_with_the_original_argument() {
    use super::{MAX_SIZE, RegisterPages};
    use crate::{
        FunctionDescriptor, FunctionId, VbcModule,
        bytecode::encode_instruction,
        instruction::{Instruction as I, Opcode},
        interpreter::{
            InterpreterError, InterpreterState,
            dispatch_table::{DISPATCH_TABLE, DispatchResult},
        },
        module::ParamDescriptor,
        types::{TypeId, TypeRef},
    };

    // Only page zero has backing storage. Model other tasks occupying all
    // remaining physical pages using the allocator's page directory alone.
    // Every caller slot, including the last argument, is real and in bounds.
    let page = RegisterPages::from_root(1).reserve(1).unwrap();
    let width = u16::try_from(page).unwrap();
    let argument = Reg(width - 1);
    let mut module = VbcModule::new("frame_limit".into());
    let mut caller = FunctionDescriptor::new(module.intern_string("entry"));
    caller.id = FunctionId(0);
    caller.register_count = width;
    caller.return_type = TypeRef::Concrete(TypeId::INT);
    caller.has_source_body = true;
    let resume = encode_instruction(
        &I::Call {
            dst: Reg(0),
            func_id: 1,
            args: RegRange::new(argument, 1),
        },
        &mut module.bytecode,
    ) as u32;
    let ret = I::Ret { value: Reg(0) };
    encode_instruction(&ret, &mut module.bytecode);
    caller.bytecode_length = module.bytecode.len() as u32;
    module.add_function(caller);
    let mut callee = FunctionDescriptor::new(module.intern_string("identity"));
    callee.id = FunctionId(1);
    callee.register_count = 1;
    callee.params.push(ParamDescriptor {
        name: module.intern_string("value"),
        type_ref: TypeRef::Concrete(TypeId::INT),
        ..Default::default()
    });
    callee.return_type = TypeRef::Concrete(TypeId::INT);
    callee.has_source_body = true;
    callee.bytecode_offset = module.bytecode.len() as u32;
    callee.bytecode_length = encode_instruction(&ret, &mut module.bytecode) as u32;
    module.add_function(callee);
    module.header.function_table_count = 2;

    let mut state = InterpreterState::new(module.into());
    state.config.count_instructions = true;
    state.call_stack.push_frame(FunctionId(0), width, 0, Reg(0)).unwrap();
    state.registers = RegisterFile::with_capacity(page);
    state.registers.push_frame(width);
    let mut full = RegisterPages::from_root(MAX_SIZE);
    full.active.truncate(1);
    state.registers.pages = Some(full);
    state.set_reg(Reg(0), Value::from_i64(17));
    state.set_reg(argument, Value::from_i64(73));
    let generations = state.registers.slot_generations.clone();
    let epochs = state.registers.slot_epochs.clone();
    let call = DISPATCH_TABLE[Opcode::Call as usize];
    // The dispatch loop has already consumed the opcode at offset zero.
    state.set_pc(1);
    assert!(matches!(
        call(&mut state),
        Err(InterpreterError::StackOverflow { depth, max_depth: MAX_SIZE })
            if depth == MAX_SIZE + page
    ));
    assert_eq!(state.call_stack.depth(), 1);
    assert_eq!(state.call_stack.current().unwrap().function, FunctionId(0));
    assert_eq!(state.pc(), resume);
    assert_eq!(state.stats.calls, 0);
    assert_eq!(state.registers.top(), page);
    assert_eq!(state.registers.capacity(), page);
    assert_eq!(state.registers.slot_generations, generations);
    assert_eq!(state.registers.slot_epochs, epochs);
    assert_eq!(state.get_reg(Reg(0)).as_i64(), 17);
    assert_eq!(state.get_reg(argument).as_i64(), 73);

    // The same caller can now enter the callee. Only Ret publishes r0.
    state.registers.pages = Some(RegisterPages::from_root(page));
    state.set_pc(1);
    assert!(matches!(call(&mut state), Ok(DispatchResult::Continue)));
    assert_eq!(state.call_stack.depth(), 2);
    assert_eq!(state.stats.calls, 1);
    assert_eq!(state.registers.top(), page + 1);
    assert_eq!(state.get_reg(Reg(0)).as_i64(), 73);
    assert_eq!(state.registers.get(0, Reg(0)).as_i64(), 17);
    state.set_pc(1);
    let restore = DISPATCH_TABLE[Opcode::Ret as usize];
    assert!(matches!(restore(&mut state), Ok(DispatchResult::Continue)));
    assert_eq!(state.call_stack.depth(), 1);
    assert_eq!(state.registers.top(), page);
    assert_eq!(state.pc(), resume);
    assert_eq!(state.get_reg(Reg(0)).as_i64(), 73);
    assert_eq!(state.get_reg(argument).as_i64(), 73);
}

fn tail_caller(
    width: u16, next: u16, first: Reg, ty: crate::TypeId,
) -> crate::interpreter::InterpreterState {
    use crate::{
        FunctionDescriptor, FunctionId, TypeRef, VbcModule,
        bytecode::encode_instruction, instruction::Instruction as I,
        interpreter::InterpreterState, module::ParamDescriptor,
    };
    let mut module = VbcModule::new("tail_window".into());
    let mut caller = FunctionDescriptor::new(module.intern_string("entry"));
    caller.id = FunctionId(0);
    caller.register_count = width;
    caller.return_type = TypeRef::Concrete(ty);
    caller.has_source_body = true;
    caller.bytecode_length = encode_instruction(
        &I::TailCall {
            func_id: 1,
            args: RegRange::new(first, 2),
        },
        &mut module.bytecode,
    ) as u32;
    module.add_function(caller);
    let mut callee = FunctionDescriptor::new(module.intern_string("first"));
    callee.id = FunctionId(1);
    callee.register_count = next;
    for name in ["left", "right"] {
        callee.params.push(ParamDescriptor {
            name: module.intern_string(name),
            type_ref: TypeRef::Concrete(ty),
            ..Default::default()
        });
    }
    callee.return_type = TypeRef::Concrete(ty);
    callee.has_source_body = true;
    callee.bytecode_offset = module.bytecode.len() as u32;
    callee.bytecode_length =
        encode_instruction(&I::Ret { value: Reg(0) }, &mut module.bytecode) as u32;
    module.add_function(callee);
    module.header.function_table_count = 2;
    let mut state = InterpreterState::new(module.into());
    state.call_stack.push_frame(FunctionId(0), width, 0, Reg(0)).unwrap();
    state.set_pc(1);
    state
}

#[test]
fn tail_call_admits_growth_before_retiring_a_native_argument() {
    use super::{MAX_SIZE, RegisterPages};
    use crate::{
        FunctionId, TypeId, instruction::Opcode,
        interpreter::{
            InterpreterError,
            dispatch_table::{DISPATCH_TABLE, DispatchResult},
        },
    };
    let page = RegisterPages::from_root(1).reserve(1).unwrap();
    let width = u16::try_from(page).unwrap();
    let mut state = tail_caller(width, width + 1, Reg(1), TypeId::INT);
    state.registers = RegisterFile::with_capacity(page);
    state.registers.push_frame(width);
    let mut full = RegisterPages::from_root(MAX_SIZE);
    full.active.truncate(1);
    state.registers.pages = Some(full);
    for reg in 0..width {
        state.set_reg(Reg(reg), Value::from_i64(17));
    }
    // Overlap r1,r2 -> r0,r1. Only the native cell knows the first
    // argument. The replacement in r1 must not be narrowed to U8.
    let address = state.registers.expose_scalar(1, CType::U8, 1).unwrap();
    assert!(state.registers.native_scalars.get(&1).unwrap().write(Value::from_i64(73)));
    state.set_reg(Reg(2), Value::from_i64(1025));
    let generations = state.registers.slot_generations.clone();
    let epochs = state.registers.slot_epochs.clone();
    let words = state.registers.registers.clone();
    let tail = DISPATCH_TABLE[Opcode::TailCall as usize];
    assert!(matches!(
        tail(&mut state),
        Err(InterpreterError::StackOverflow { depth, max_depth: MAX_SIZE })
            if depth == MAX_SIZE + page
    ));
    assert_eq!(state.call_stack.depth(), 1);
    let frame = state.call_stack.current().unwrap();
    assert_eq!(frame.function, FunctionId(0));
    assert_eq!(frame.reg_count, width);
    assert_eq!(frame.pc, state.module.get_function(FunctionId(0)).unwrap().bytecode_length);
    assert_eq!(state.registers.top(), page);
    assert_eq!(state.registers.slot_generations, generations);
    assert_eq!(state.registers.slot_epochs, epochs);
    assert!(state.registers.registers.iter().zip(&words).all(|(a, b)| a.to_bits() == b.to_bits()));
    assert_eq!(state.registers.exposed_scalar(1), Some((address, CType::U8, 1)));
    assert_eq!(state.get_reg(Reg(1)).as_i64(), 73);

    state.registers.pages = Some(RegisterPages::from_root(page));
    state.set_pc(1);
    assert!(matches!(tail(&mut state), Ok(DispatchResult::Continue)));
    assert_eq!(state.call_stack.depth(), 1);
    let frame = state.call_stack.current().unwrap();
    assert_eq!(frame.function, FunctionId(1));
    assert_eq!(frame.reg_count, width + 1);
    assert_eq!(frame.pc, 0);
    assert_eq!(state.registers.top(), page + 1);
    assert!(state.registers.is_retired_scalar_address(address as usize));
    assert_eq!(state.get_reg(Reg(0)).as_i64(), 73);
    assert_eq!(state.get_reg(Reg(1)).as_i64(), 1025);
    for slot in 0..page {
        assert!(!state.registers.validate_ref(slot as u32, generations[slot], epochs[slot]));
    }
    for reg in 2..=width {
        assert!(state.get_reg(Reg(reg)).is_unit(), "r{reg}");
    }
}

#[test]
fn tail_call_moves_tape_origins_before_unmapping_the_source_page() {
    use crate::{
        TypeId, instruction::Opcode,
        interpreter::{
            autodiff::TensorId,
            dispatch_table::{DISPATCH_TABLE, DispatchResult},
        },
    };
    let page = super::RegisterPages::from_root(1).reserve(1).unwrap();
    let first = u16::try_from(page).unwrap();
    let mut state = tail_caller(first + 2, 2, Reg(first), TypeId::FLOAT);
    // Park page zero. The new task's physical slots differ from its logical
    // registers, and both sources disappear when the tail frame shrinks.
    let mut other = TaskRegisters::default();
    state.registers.push_frame(1);
    state.registers.switch_task(&mut other);
    state.registers.push_frame(first + 2);
    let src = state.registers.physical_slot(u32::from(first));
    let dst = state.registers.physical_slot(0);
    assert_ne!(dst, 0);
    state.set_reg(Reg(first), Value::from_f64(-0.0));
    state.set_reg(Reg(first + 1), Value::from_f64(3.25));
    state.set_reg(Reg(1), Value::from_f64(3.25));
    state.grad_recording = true;
    let origin = (TensorId(8), (-0.0f64).to_bits());
    state.grad_reg_nodes.insert(src, origin);
    state.grad_reg_nodes.insert(dst + 1, (TensorId(9), 3.25f64.to_bits()));
    let tail = DISPATCH_TABLE[Opcode::TailCall as usize];
    assert!(matches!(tail(&mut state), Ok(DispatchResult::Continue)));
    assert_eq!(state.registers.top(), 2);
    assert!(!state.registers.is_live_slot(src));
    assert_eq!(state.get_reg(Reg(0)).to_bits(), Value::from_f64(-0.0).to_bits());
    assert_eq!(state.get_reg(Reg(1)).to_bits(), Value::from_f64(3.25).to_bits());
    assert_eq!(state.grad_reg_nodes.get(&dst), Some(&origin));
    assert!(!state.grad_reg_nodes.contains_key(&(dst + 1)));
    assert!(!state.grad_reg_nodes.contains_key(&src));
}

fn check_frame_epoch_accounting(file: &mut RegisterFile, mapped: bool) {
    use super::{GEN_INITIAL, GEN_MAX};

    // Discover physical slots through an ordinary allocation. Only the
    // existing test fixture seeds counters, before entering the parent.
    assert_eq!(file.push_frame(4), 0);
    let slots = [1, 2, 3].map(|r| file.physical_slot(r));
    assert_eq!(slots[0] != 1, mapped);
    file.pop_frame(0);
    for (slot, spare) in slots.into_iter().zip([0, 1, 3]) {
        file.seed_observer_generation(u16::try_from(slot).unwrap(), GEN_MAX - spare);
    }

    assert_eq!(file.push_frame(1), 0);
    let parent = file.physical_slot(0);
    let previous = file.get_generation_epoch(parent);
    let epoch = file.global_epoch();
    let child = file.push_frame(3);
    assert_eq!(child, 1);
    assert_eq!([1, 2, 3].map(|r| file.physical_slot(r)), slots);
    // First slot rolls on entry. Reaching GEN_MAX in the second slot
    // is still legal and must not consume its epoch until retirement.
    assert_eq!(
        slots.map(|i| file.get_generation_epoch(i)),
        [(GEN_INITIAL, 1), (GEN_MAX, 0), (GEN_MAX - 2, 0)]
    );
    assert_eq!(file.global_epoch(), epoch + 1);
    file.pop_frame(child);
    assert_eq!(file.global_epoch(), epoch + 2);
    assert_eq!(file.get_generation_epoch(parent), previous);

    // Read live counters only. Re-entering the same window charges one
    // more increment, bringing the third slot exactly to GEN_MAX.
    assert_eq!(file.push_frame(3), child);
    assert_eq!([1, 2, 3].map(|r| file.physical_slot(r)), slots);
    assert_eq!(
        slots.map(|i| file.get_generation_epoch(i)),
        [(GEN_INITIAL + 2, 1), (GEN_INITIAL + 1, 1), (GEN_MAX, 0)]
    );
    assert_eq!(file.global_epoch(), epoch + 2);
    file.pop_frame(child);
    assert_eq!(file.global_epoch(), epoch + 3);
    assert_eq!(file.get_generation_epoch(parent), previous);
    file.pop_frame(0);
}

#[test]
fn flat_frame_entry_and_retirement_account_for_generation_rollover() {
    check_frame_epoch_accounting(&mut RegisterFile::new(), false);
}

#[test]
fn mapped_frame_entry_and_retirement_account_for_generation_rollover() {
    let mut file = RegisterFile::new();
    let mut parked = TaskRegisters::default();
    file.push_frame(4);
    let previous = [0, 1, 2, 3].map(|i| file.get_generation_epoch(i));
    file.switch_task(&mut parked);
    check_frame_epoch_accounting(&mut file, true);
    file.switch_task(&mut parked);
    assert_eq!(file.top(), 4);
    assert_eq!([0, 1, 2, 3].map(|i| file.get_generation_epoch(i)), previous);
}

#[test]
fn fused_calls_and_tail_replacements_account_for_markers_and_rollovers() {
    use super::{GEN_MAX, GEN_NO_CHECK};
    if !untraced() {
        return;
    }
    let marker = (1 << 22) | GEN_NO_CHECK;
    for width in [5, 12] {
        let mut file = RegisterFile::with_capacity(16);
        for (slot, gen_id) in [marker - 1, GEN_MAX, GEN_MAX, marker - 2, GEN_MAX - 1]
            .into_iter()
            .enumerate()
        {
            file.seed_observer_generation(1 + slot as u16, gen_id);
        }
        file.push_frame(1);
        file.set(0, Reg(0), Value::from_i64(42));
        let args = RegRange::new(Reg(0), 1);
        assert!(file.try_push_call(0, 1, width, args, Some(Value::from_bool(true))));
        assert_eq!(file.get(1, Reg(1)).as_i64(), 42);
        let state = |f: &RegisterFile| [1, 2, 3, 4, 5].map(|r| f.get_generation_epoch(r));
        assert_eq!(
            state(&file),
            [
                (marker + 1, 0),
                (1, 1),
                (1, 1),
                (marker - 1, 0),
                (GEN_MAX, 0)
            ]
        );
        assert_eq!(file.global_epoch(), 2);
        file.replace_tail_frame(1, width, 5, RegRange::new(Reg(1), 1));
        assert_eq!(file.get(1, Reg(0)).as_i64(), 42);
        assert_eq!(
            state(&file),
            [(marker + 2, 0), (2, 1), (2, 1), (marker + 1, 0), (1, 1)]
        );
        assert_eq!(file.global_epoch(), 3);
    }
}

#[test]
fn batch_and_scalar_slots_skip_the_same_markers_and_refuse_epoch_crossings() {
    use super::{GEN_MAX, GEN_NO_CHECK, LoopFrames, after_typed_drop};
    if !untraced() {
        return;
    }
    for marker in [GEN_NO_CHECK, (1 << 22) | GEN_NO_CHECK] {
        let mut file = RegisterFile::new();
        file.prepare_entry();
        for (slot, gen_id) in [marker - 4, marker - 7, marker - 6, GEN_MAX - 2]
            .into_iter()
            .enumerate()
        {
            file.seed_observer_generation(slot as u16, gen_id);
        }
        let initial = file.inactive_generation_epochs::<4>(0);
        assert!(!file.try_retire_scalar_frames(0, &[4, 8, 5, 3]));
        assert_eq!(file.inactive_generation_epochs::<4>(0), initial);
        assert!(file.try_retire_scalar_frames(0, &[4, 8, 5, 0]));
        assert_eq!(
            file.inactive_generation_epochs::<4>(0),
            [
                (marker + 1, 0),
                (marker + 2, 0),
                (marker - 1, 0),
                (GEN_MAX - 2, 0)
            ]
        );
        assert!(file.can_repeat_frame(0, 3, 1));
        file.retire_repeated_frame(0, 3, 1, Some(Reg(2)));
        assert_eq!(
            file.inactive_generation_epochs::<3>(0),
            [(marker + 3, 0), (marker + 4, 0), (marker + 3, 0)]
        );
        file.push_frame(4);
        assert!(!file.try_retire_repeated_scalar(3, 2));
        assert_eq!(file.get_generation_epoch(3), (GEN_MAX - 1, 0));
        file.bump_generation(3);
        assert_eq!(after_typed_drop((GEN_MAX, 0), true), None);
        file.bump_generation(3);
        assert_eq!(file.get_generation_epoch(3), (1, 1));
        assert_eq!(file.global_epoch(), 1);
        file.pop_frame(0);
        file.seed_observer_generation(0, marker - 2);
        file.seed_observer_generation(1, marker - 4);
        file.push_frame(2);
        assert_eq!(
            after_typed_drop((marker - 1, 9), false),
            Some((marker - 1, 9))
        );
        assert_eq!(
            after_typed_drop((marker - 1, 9), true),
            Some((marker + 1, 9))
        );
        file.bump_generation(0);
        assert_eq!(file.get_generation_epoch(0), (marker + 1, 0));
        assert!(file.try_retire_repeated_scalar(1, 5));
        assert_eq!(file.get_generation_epoch(1), (marker + 3, 0));
        file.pop_frame(0);
        let frames = LoopFrames {
            transfer: 1,
            width: 2,
            turns: 2,
            step_drop: Some(Reg(0)),
            exit_drop: Some(Reg(0)),
        };
        // Slot zero owes 2 transfer, 6 push/pop, 3 drops and 2 callee steps.
        // Slot one owes 6 plus 1 callee step. Only the wider callee uses slot two.
        for (slot, distance) in [13, 6, 3].into_iter().enumerate() {
            file.seed_observer_generation(slot as u16, marker - distance);
        }
        let calls = [2, 1, 2];
        assert!(file.can_retire_loop(0, frames, &calls));
        file.retire_loop(frames, &calls);
        assert_eq!(
            file.inactive_generation_epochs::<3>(0),
            [(marker + 1, 0), (marker + 2, 0), (marker - 1, 0)]
        );
        assert_eq!(file.global_epoch(), 1);
    }
}
