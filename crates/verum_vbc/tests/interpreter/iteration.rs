//! Require an actual successful window and its exact continuation without
//! enabling permanent counters in the VM.
use super::{FunctionId, InterpreterState, Reg, Value, run};
use crate::{
    FunctionDescriptor, Instruction as I, TypeId, TypeRef, VbcModule,
    bytecode::{decode_instruction, encode_instructions_with_fixup},
    instruction::CompareOp,
    interpreter::{
        Interpreter, InterpreterConfig, InterpreterImage,
        dispatch_table::validate_frame_parameter_convention,
    },
    serialize::serialize_module,
};
use std::sync::Arc;

const ID: FunctionId = FunctionId(0);
fn frame() -> Interpreter {
    let mut module = VbcModule::new("window".into());
    let mut f = FunctionDescriptor::new(module.intern_string("inspect"));
    f.id = ID;
    f.register_count = 6;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    let code = [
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
        assert!(run(s, ID));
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
    assert!(!run(s, ID));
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
    assert!(run(s, ID));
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
    assert!(run(s, ID));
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
    assert!(run(s, ID));
}
