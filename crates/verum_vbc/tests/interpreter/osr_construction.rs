//! A clean scalar loop, two independently filled owners and a second
//! native loop. Inspect a single advance so plain VM fallback cannot
//! satisfy the assertion by executing the whole program.
use super::advance;
use crate::{
    bytecode::{decode_instruction, encode_instructions_with_fixup},
    instruction::{CompareOp, Instruction as I, Reg, UnaryFloatOp, UnaryIntOp},
    interpreter::{InterpreterConfig, InterpreterError, InterpreterImage, dispatch_loop_table},
    jit::{JitPolicy, LiveJitStep, host_supports_native_jit, try_execute_live_osr_loop},
    module::{FunctionDescriptor, FunctionId, VbcModule},
    typed_facts::TypedExecutionFacts,
    types::{TypeId, TypeRef},
};
use std::sync::Arc;
use verum_common::List;

const ENTRY: FunctionId = FunctionId(0);
const LIMIT: Reg = Reg(0);
const INDEX: Reg = Reg(1);
const TEMP: Reg = Reg(2);
const SEED: Reg = Reg(3);
const A: Reg = Reg(5);
const B: Reg = Reg(6);

fn two_fills() -> (Arc<VbcModule>, List<u32>) {
    let inc = || I::UnaryI {
        op: UnaryIntOp::Inc,
        dst: INDEX,
        src: INDEX,
    };
    let limit = || I::LoadI {
        dst: LIMIT,
        value: 17,
    };
    let reset = || I::LoadI {
        dst: INDEX,
        value: 0,
    };
    let mut code = List::from_iter([
        limit(),
        reset(),
        I::JmpCmp {
            op: CompareOp::Ge,
            a: INDEX,
            b: LIMIT,
            offset: 3,
        },
        inc(),
        I::Jmp { offset: -2 },
    ]);
    for (dst, builder, value) in [(A, Reg(4), 71.0), (B, Reg(7), 87.0)] {
        code.extend([
            limit(),
            I::NewList {
                dst: builder,
                capacity_hint: 0,
            },
            I::LoadF { dst: TEMP, value },
            I::Mov {
                dst: SEED,
                src: TEMP,
            },
            reset(),
            I::CmpI {
                op: CompareOp::Lt,
                dst: TEMP,
                a: INDEX,
                b: LIMIT,
            },
            I::JmpNot {
                cond: TEMP,
                offset: 5,
            },
            I::CloneTyped {
                dst: TEMP,
                src: SEED,
                type_ref: TypeRef::Concrete(TypeId::FLOAT),
            },
            I::ListPush {
                list: builder,
                val: TEMP,
            },
            inc(),
            I::Jmp { offset: -5 },
            I::DropTyped {
                src: SEED,
                type_ref: TypeRef::Concrete(TypeId::FLOAT),
            },
            I::Mov { dst, src: builder },
        ]);
    }
    code.extend([
        reset(),
        I::JmpCmp {
            op: CompareOp::Ge,
            a: INDEX,
            b: LIMIT,
            offset: 6,
        },
        I::GetE {
            dst: TEMP,
            arr: A,
            idx: INDEX,
        },
        I::UnaryF {
            op: UnaryFloatOp::Neg,
            dst: TEMP,
            src: TEMP,
        },
        I::SetE {
            arr: B,
            idx: INDEX,
            value: TEMP,
        },
        inc(),
        I::Jmp { offset: -5 },
        I::Ret { value: B },
    ]);
    let mut m = VbcModule::new("construct_and_resume".into());
    let mut f = FunctionDescriptor::new(m.intern_string("two_fills"));
    f.id = ENTRY;
    f.register_count = 8;
    f.return_type = TypeRef::Concrete(TypeId::LIST);
    f.bytecode_length = encode_instructions_with_fixup(&code, &mut m.bytecode) as u32;
    m.add_function(f);
    m.header.function_table_count = 1;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let mut cursor = 0;
    let mut pc = List::new();
    while cursor < m.bytecode.len() {
        pc.push(cursor as u32);
        decode_instruction(&m.bytecode, &mut cursor).unwrap();
    }
    (Arc::new(m), pc)
}

#[test]
fn a_clean_exit_runs_two_vm_fills_before_borrowing_the_new_owners() {
    if !host_supports_native_jit() {
        return;
    }
    let (m, pc) = two_fills();
    // Head = 2 + 17*3 + 1. Each fill = 5 + 17*6 + 2 + 2.
    // Tail = 1 + 17*6 + 1, followed by one ordinary Ret.
    for remaining in [105, 228, 1024] {
        let mut vm = InterpreterImage::from_linked(m.clone())
            .unwrap()
            .instantiate(InterpreterConfig {
                jit_policy: JitPolicy::AllowNative,
                cbgr_enabled: true,
                max_instructions: 1024,
                count_instructions: false,
                timeout_ms: 0,
                cancel_flag: None,
                ..Default::default()
            })
            .unwrap();
        let old = vm.execute_function(ENTRY).unwrap();
        let start = vm.state.global_instruction_count;
        assert_eq!(start, 381);
        // Stop with the first header already charged, just before OSR.
        vm.state.config.max_instructions = start + 2;
        assert!(matches!(vm.execute_function(ENTRY),
            Err(InterpreterError::InstructionLimitExceeded {count, ..}) if count == start + 3));
        let s = &mut vm.state;
        assert_eq!(s.pc(), pc[2]);
        let module = s.module.clone();
        assert!(!s.transient.enter(0, &module));
        let budget = start + 54 + remaining;
        s.config.max_instructions = budget;
        assert_eq!(
            try_execute_live_osr_loop(s, budget, None).unwrap(),
            LiveJitStep::OsrNormal
        );
        assert_eq!(s.pc(), pc[5]);
        assert_eq!(s.global_instruction_count, start + 54);
        let slot = s.reg_base() + u32::from(SEED.0);
        let generation = s.registers.get_generation(slot);
        let before = s.baseline_jit().unwrap().live_frame_exits();
        let exits = before.returned;
        let outcome = advance(s, &module.bytecode, ENTRY, budget, None);
        if remaining == 105 {
            // Last push committed. Inc and both retirements are still unpaid.
            assert!(matches!(outcome,
                Err(InterpreterError::InstructionLimitExceeded { count, limit })
                if count == budget + 1 && limit == budget));
            assert_eq!(s.pc(), pc[14]);
            assert_eq!(s.get_reg(INDEX).try_as_i64(), Some(16));
            assert_eq!(s.get_reg(SEED).try_as_f64(), Some(71.0));
            assert_eq!(s.list_elements(s.get_reg(Reg(4))).unwrap().len(), 17);
            assert_eq!(s.registers.get_generation(slot), generation);
            assert_eq!(s.baseline_jit().unwrap().live_frame_exits().returned, exits);
        } else if remaining == 228 {
            // Two 111-step fills and a reset leave five steps. The
            // six-op native segment cannot enter. The existing table
            // owes exactly the already charged JmpGe, no element read.
            assert!(matches!(
                outcome, Ok(Some((at, op, Ok(super::DispatchResult::Continue))))
                if at == pc[32] as usize && op == crate::instruction::Opcode::JmpGe as u8
            ));
            assert_eq!(s.pc(), pc[33]);
            assert_eq!(s.global_instruction_count, start + 54 + 224);
            assert_eq!(s.get_reg(INDEX).try_as_i64(), Some(0));
            assert_eq!(s.registers.get_generation(slot), generation + 2);
            assert_eq!(s.baseline_jit().unwrap().live_frame_exits(), before);
            for (reg, value) in [(A, 71.0), (B, 87.0)] {
                let values = s.list_elements(s.get_reg(reg)).unwrap();
                assert_eq!(values.len(), 17);
                assert!(values.iter().all(|v| v.try_as_f64() == Some(value)));
            }
        } else {
            assert!(outcome.unwrap().is_none());
            assert_eq!(s.pc(), pc[38]);
            assert_eq!(s.global_instruction_count, start + 380);
            assert_eq!(s.registers.get_generation(slot), generation + 2);
            assert_eq!(
                s.baseline_jit().unwrap().live_frame_exits().returned,
                exits + 1
            );
            assert_ne!(s.get_reg(A), s.get_reg(B));
            assert_ne!(s.get_reg(B), old);
            for (owner, value) in [(s.get_reg(A), 71.0), (s.get_reg(B), -71.0), (old, -71.0)] {
                let values = s.list_elements(owner).unwrap();
                assert_eq!(values.len(), 17);
                assert!(values.iter().all(|v| v.try_as_f64() == Some(value)));
            }
        }
        s.transient.leave(false);
        s.config.max_instructions = start + 1024;
        let result = dispatch_loop_table(s).unwrap();
        assert_eq!(
            s.global_instruction_count,
            start + 381 + u64::from(remaining == 105)
        );
        let values = s.list_elements(result).unwrap();
        assert_eq!(values.len(), 17);
        assert!(values.iter().all(|v| v.try_as_f64() == Some(-71.0)));
    }
}

#[test]
fn a_live_poll_stops_before_the_fifth_push_and_reentry_charges_it_once() {
    use std::sync::atomic::AtomicBool;
    use std::time::Instant;

    if !host_supports_native_jit() {
        return;
    }
    let (module, pc) = two_fills();
    // 54 head steps + 5 setup + 4*6 complete iterations + 3 before
    // the fifth ListPush. Its attempted charge coincides with a poll.
    const PAID: u64 = 54 + 5 + 4 * 6 + 3;
    const START: u64 = 512 - PAID - 1;
    for (cancel, expired) in [(true, false), (false, true), (false, false)] {
        let mut vm = InterpreterImage::from_linked(module.clone())
            .unwrap()
            .instantiate(InterpreterConfig {
                jit_policy: JitPolicy::AllowNative,
                cbgr_enabled: true,
                max_instructions: 1024,
                count_instructions: false,
                timeout_ms: 0,
                cancel_flag: None,
                ..Default::default()
            })
            .unwrap();
        let old = vm.execute_function(ENTRY).unwrap();
        assert_eq!(vm.state.global_instruction_count, 381);
        let native = vm.state.baseline_jit().unwrap().live_frame_exits().returned;
        let counted = !(cancel || expired);
        vm.state.config.count_instructions = counted;
        vm.state.config.cancel_flag = cancel.then(|| Arc::new(AtomicBool::new(true)));
        vm.state.dispatch_deadline = expired.then(Instant::now);
        vm.state.global_instruction_count = START;
        vm.state.config.max_instructions = 511;
        let instructions = vm.state.stats.instructions;
        let expected_limit = if counted { 511 } else { 0 };
        assert!(matches!(
            vm.execute_function(ENTRY),
            Err(InterpreterError::InstructionLimitExceeded { count: 512, limit })
                if limit == expected_limit
        ));
        let s = &mut vm.state;
        assert_eq!(s.pc(), pc[13]);
        assert_eq!(s.global_instruction_count, 512);
        assert_eq!(s.stats.instructions - instructions, if counted { PAID } else { 0 });
        let exits = s.baseline_jit().unwrap().live_frame_exits().returned;
        assert_eq!(exits > native, !counted);
        assert_eq!(s.get_reg(INDEX).try_as_i64(), Some(4));
        let prefix = s.list_elements(s.get_reg(Reg(4))).unwrap();
        assert_eq!(prefix.len(), 4);
        assert!(prefix.iter().all(|v| v.try_as_f64() == Some(71.0)));

        s.config.max_instructions = 1024;
        s.config.cancel_flag = None;
        s.dispatch_deadline = None;
        let result = dispatch_loop_table(s).unwrap();
        assert_eq!(s.global_instruction_count, START + 381 + 1);
        assert_eq!(s.stats.instructions - instructions, if counted { 381 } else { 0 });
        assert_ne!(old, result);
        for owner in [old, result] {
            let items = s.list_elements(owner).unwrap();
            assert_eq!(items.len(), 17);
            assert!(items.iter().all(|v| v.try_as_f64() == Some(-71.0)));
        }
    }
}
