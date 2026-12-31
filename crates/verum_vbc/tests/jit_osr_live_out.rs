//! T6895. A register written somewhere in a loop is not necessarily
//! initialized on the path taken by a given OSR activation.
use verum_vbc::{
    Value,
    bytecode::encode_instructions_with_fixup,
    instruction::{BinaryIntOp, CompareOp, Instruction as I, Reg, UnaryIntOp},
    interpreter::{Interpreter, InterpreterConfig, InterpreterError, InterpreterImage},
    jit::{
        JitCache, JitPolicy,
        verify::{ScalarSlotKind, verify_osr_loop_regions},
    },
    module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule},
    typed_facts::TypedExecutionFacts,
    types::{TypeId, TypeRef},
};

const ENTRY: FunctionId = FunctionId(0);
const LIMIT: Reg = Reg(0);
const OUTPUT: Reg = Reg(1);
const WRITE_AT: Reg = Reg(2);
const INDEX: Reg = Reg(3);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Update {
    Replace,
    Conditional,
    Divide,
    Increment,
}

fn module(update: Update) -> VbcModule {
    module_with_exit(update, false)
}

fn module_with_exit(update: Update, indirect: bool) -> VbcModule {
    let mut m = VbcModule::new("osr_live_out".into());
    let mut f = FunctionDescriptor::new(m.intern_string("loop_result"));
    f.id = ENTRY;
    f.register_count = 5;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    for name in ["limit", "seed", "write_at"] {
        f.params.push(ParamDescriptor {
            name: m.intern_string(name),
            type_ref: TypeRef::Concrete(TypeId::INT),
            ..Default::default()
        });
    }
    // NewList and Ref exclude whole-frame compilation. There are no callees,
    // so only an OSR loop can account for a successful native return.
    let mut body = verum_common::List::from_iter([
        I::LoadI {
            dst: INDEX,
            value: 0,
        },
        I::NewList {
            dst: Reg(4),
            capacity_hint: 0,
        },
        I::JmpCmp {
            op: CompareOp::Ge,
            a: INDEX,
            b: LIMIT,
            offset: 5,
        },
        if matches!(update, Update::Conditional | Update::Divide) {
            I::JmpCmp {
                op: CompareOp::Ne,
                a: INDEX,
                b: WRITE_AT,
                offset: 2,
            }
        } else {
            I::Nop
        },
        match update {
            Update::Increment => I::UnaryI {
                op: UnaryIntOp::Inc,
                dst: OUTPUT,
                src: OUTPUT,
            },
            Update::Divide => I::BinaryI {
                op: BinaryIntOp::Div,
                dst: OUTPUT,
                a: LIMIT,
                b: WRITE_AT,
            },
            Update::Replace | Update::Conditional => I::LoadI {
                dst: OUTPUT,
                value: 41,
            },
        },
        I::UnaryI {
            op: UnaryIntOp::Inc,
            dst: INDEX,
            src: INDEX,
        },
        I::Jmp { offset: -4 },
        I::Ret { value: OUTPUT },
    ]);
    if indirect {
        body[1] = I::Ref {
            dst: Reg(4),
            src: OUTPUT,
        };
        body[7] = I::Deref {
            dst: WRITE_AT,
            ref_reg: Reg(4),
        };
        body.push(I::Ret { value: WRITE_AT });
    }
    f.bytecode_length = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
    m.add_function(f);
    m.header.function_table_count = 1;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    m
}

#[test]
fn osr_pending_requires_the_exact_bound_body_and_arity() {
    use std::sync::Arc;
    let m = module(Update::Increment);
    let head = verify_osr_loop_regions(&m, ENTRY, &m.typed_facts)[0].entry_pc;
    let original = Arc::new(m);
    let mut cache = JitCache::new(&original, 1);
    // Impure entry declined before the end of the body. A suffix may
    // still contain a real loop, but only in the original image.
    assert!(cache.get_or_compile(&original, ENTRY).is_none());
    assert!(cache.may_have_osr_at(&original, ENTRY, head));
    let copy = Arc::new((*original).clone());
    assert!(cache.get_or_compile_osr_loop(&copy, ENTRY, head).is_none());
    assert!(cache.may_have_osr_at(&original, ENTRY, head));
    if verum_vbc::jit::host_supports_native_jit() {
        assert!(
            cache
                .get_or_compile_osr_loop(&original, ENTRY, head)
                .is_some()
        );
    }

    for stale_digest in [false, true] {
        let mut stale = (*original).clone();
        if stale_digest {
            let mut fact = stale.typed_facts.get(ENTRY).unwrap().clone();
            fact.bytecode_digest[0] ^= 1;
            stale.typed_facts = TypedExecutionFacts::new();
            stale.typed_facts.insert(fact).unwrap();
        } else {
            // Same bytes and live-ins. Change only the declaration arity.
            stale.functions[0].params.pop().unwrap();
        }
        assert!(verify_osr_loop_regions(&stale, ENTRY, &stale.typed_facts).is_empty());
        let stale = Arc::new(stale);
        let mut cache = JitCache::new(&stale, 1);
        assert!(cache.get_or_compile(&stale, ENTRY).is_none());
        assert!(!cache.may_have_osr_at(&stale, ENTRY, head));
        assert!(cache.get_or_compile_osr_loop(&stale, ENTRY, head).is_none());
        assert_eq!(cache.arena_code_bytes(), 0);
    }
}

#[test]
fn a_completed_acyclic_scan_rules_out_a_second_decode_after_dataflow_refusal() {
    let mut m = module(Update::Increment);
    m.bytecode.clear();
    let body = [
        I::JmpCmp {
            op: CompareOp::Ge,
            a: LIMIT,
            b: OUTPUT,
            offset: 2,
        },
        I::Nop,
        I::Ret { value: INDEX }, // uninitialized on both incoming edges
    ];
    m.functions[0].bytecode_length = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    assert!(m.typed_facts.get(ENTRY).unwrap().pure_no_alloc);
    assert!(verum_vbc::jit::verify::verify_scalar_region(&m, ENTRY, &m.typed_facts).is_err());
    let m = std::sync::Arc::new(m);
    let mut cache = JitCache::new(&m, 1);
    assert!(cache.get_or_compile(&m, ENTRY).is_none());
    assert!(!cache.may_have_osr_at(&m, ENTRY, 0));
    assert_eq!(cache.arena_code_bytes(), 0);
}

#[test]
fn a_backedge_does_not_initialize_the_first_exit() {
    for update in [
        Update::Replace,
        Update::Conditional,
        Update::Divide,
        Update::Increment,
    ] {
        let m = module(update);
        let loops = verify_osr_loop_regions(&m, ENTRY, &m.typed_facts);
        // A conservative refusal is safe for a write-only output. The
        // increment control explicitly reads its seed on the loop path.
        if loops.is_empty() && update != Update::Increment {
            continue;
        }
        assert_eq!(loops.len(), 1, "{update:?}");
        let plan = &loops[0];
        assert_eq!(plan.exit_pcs.len(), 1);
        let exit = plan.region.slot_kinds_at_pc(plan.exit_pcs[0]);
        assert!(plan.written_regs.contains(&OUTPUT.0));
        assert_eq!(exit[usize::from(OUTPUT.0)], ScalarSlotKind::Int);
        // The same exit publishes r1 on zero and nonzero trips. Its
        // initial word must come from the VM even if only Ret reads it.
        assert!(
            plan.live_in_scalars
                .contains(&(OUTPUT.0, ScalarSlotKind::Int)),
            "{update:?}"
        );
    }
}

fn machine(update: Update, policy: JitPolicy) -> Interpreter {
    machine_for(module(update), policy)
}

fn machine_for(module: VbcModule, policy: JitPolicy) -> Interpreter {
    InterpreterImage::from_linked(module.into())
        .unwrap()
        .instantiate(InterpreterConfig {
            jit_policy: policy,
            timeout_ms: 0,
            max_instructions: 0,
            count_instructions: false,
            ..Default::default()
        })
        .unwrap()
}

fn check(update: Update, cases: &[(i64, i64, i64, i64)]) {
    for policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
        let mut vm = machine(update, policy);
        let require_native = update == Update::Increment
            && policy == JitPolicy::AllowNative
            && cfg!(all(
                any(target_arch = "aarch64", target_arch = "x86_64"),
                any(target_os = "linux", target_os = "macos", target_os = "freebsd", target_os = "windows")
            ));
        // Reuse the same VM and compiled loop, including across different seeds.
        for &(limit, seed, write_at, expected) in cases {
            let args = [limit, seed, write_at].map(Value::from_i64);
            let before = vm.state.baseline_jit().map(JitCache::live_frame_exits);
            let result = vm.execute_function_with_args(ENTRY, &args).unwrap();
            assert_eq!(
                result.try_as_i64(),
                Some(expected),
                "{update:?} {policy:?} {args:?}"
            );
            if require_native && limit > 1 {
                let after = vm.state.baseline_jit().unwrap().live_frame_exits();
                assert_eq!(after.returned, before.unwrap().returned + 1);
            }
        }
    }
}

#[test]
fn standalone_osr_requires_an_ordinary_entry() {
    let mut m = module(Update::Increment);
    assert_eq!(verify_osr_loop_regions(&m, ENTRY, &m.typed_facts).len(), 1);
    m.functions[0].name = m.intern_string("Heap.into_raw");
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    assert!(m.typed_facts.get(ENTRY).is_some());
    assert!(verify_osr_loop_regions(&m, ENTRY, &m.typed_facts).is_empty());
}

#[test]
fn skipped_loop_preserves_the_seed_before_and_after_a_write() {
    check(
        Update::Replace,
        &[
            (0, 73, 0, 73),
            (1, 73, 0, 41),
            (5, 73, 0, 41),
            (0, -9, 0, -9),
        ],
    );
}

#[test]
fn skipped_store_reuses_the_original_wide_word_without_boxing() {
    use verum_vbc::value::{BoxedIntegerCapacityGuard, ValueTableUsage};

    for policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
        for (update, limit) in [(Update::Replace, 0), (Update::Conditional, 3)] {
            let mut vm = machine(update, policy);
            let seed = Value::from_i64(i64::MAX);
            let before = ValueTableUsage::current_thread();
            // The input already has a valid handle. Even a transient second
            // box would turn a skipped store into an allocation failure.
            let _guard = BoxedIntegerCapacityGuard::with_max_entries(
                before.boxed_i64.entries as u64,
                before.boxed_i128.entries as u64,
            );
            for (turns, write_at, expected) in [
                (limit, limit, seed),
                (1, 0, Value::from_i64(41)),
                (limit, limit, seed),
            ] {
                let args = [Value::from_i64(turns), seed, Value::from_i64(write_at)];
                let value = vm.execute_function_with_args(ENTRY, &args).unwrap();
                assert_eq!(value.to_bits(), expected.to_bits(), "{update:?} {policy:?}");
            }
            assert_eq!(
                ValueTableUsage::current_thread().boxed_i64,
                before.boxed_i64
            );
        }
    }
}

#[test]
fn skipped_store_preserves_the_seed_or_a_previous_turns_write() {
    check(
        Update::Conditional,
        &[(1, 73, 1, 73), (5, 73, 2, 41), (5, -9, 5, -9)],
    );
}

#[test]
fn failing_conditional_division_keeps_the_old_destination() {
    for policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
        let mut vm = machine(Update::Divide, policy);
        // First run the same instruction successfully on turn two.
        let args = [6, 13, 2].map(Value::from_i64);
        let result = vm.execute_function_with_args(ENTRY, &args).unwrap();
        assert_eq!(result.try_as_i64(), Some(3));

        // Turn zero reaches the division but exits before its store.
        // The failing VM frame must still contain this invocation's seed.
        let args = [6, 73, 0].map(Value::from_i64);
        assert!(matches!(
            vm.execute_function_with_args(ENTRY, &args),
            Err(InterpreterError::DivisionByZero)
        ));
        assert_eq!(vm.state.get_reg(OUTPUT).try_as_i64(), Some(73));
        assert_eq!(vm.state.get_reg(INDEX).try_as_i64(), Some(0));
    }
}

#[test]
fn a_throwing_call_on_the_exit_edge_preserves_the_loops_last_write() {
    use verum_vbc::instruction::RegRange;

    // TryBegin targets GetException. The first instruction outside the
    // loop writes OUTPUT only if the callee actually returns.
    let caller = [
        I::LoadI { dst: LIMIT, value: 4 },
        I::LoadI { dst: OUTPUT, value: 13 },
        I::LoadI { dst: INDEX, value: 0 },
        I::TryBegin { handler_offset: 8 },
        I::JmpCmp {
            op: CompareOp::Ge,
            a: INDEX,
            b: LIMIT,
            offset: 4,
        },
        I::UnaryI {
            op: UnaryIntOp::Inc,
            dst: OUTPUT,
            src: OUTPUT,
        },
        I::UnaryI {
            op: UnaryIntOp::Inc,
            dst: INDEX,
            src: INDEX,
        },
        I::Jmp { offset: -3 },
        I::Call {
            dst: OUTPUT,
            func_id: 1,
            args: RegRange::default(),
        },
        I::TryEnd,
        I::Ret { value: OUTPUT },
        I::GetException { dst: Reg(2) },
        I::Ret { value: OUTPUT },
    ];
    let thrower = [
        I::LoadI { dst: Reg(0), value: 73 },
        I::Throw { error: Reg(0) },
    ];
    let mut m = VbcModule::new("osr_unwind".into());
    for (name, body) in [("outer", caller.as_slice()), ("thrower", thrower.as_slice())] {
        let mut f = FunctionDescriptor::new(m.intern_string(name));
        f.id = FunctionId(m.functions.len() as u32);
        f.register_count = 4;
        f.return_type = TypeRef::Concrete(TypeId::INT);
        f.bytecode_offset = m.bytecode.len() as u32;
        f.bytecode_length = encode_instructions_with_fixup(body, &mut m.bytecode) as u32;
        m.add_function(f);
    }
    m.header.function_table_count = 2;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let loops = verify_osr_loop_regions(&m, ENTRY, &m.typed_facts);
    assert_eq!(loops.len(), 1);
    let plan = &loops[0];
    assert_eq!(plan.exit_pcs.len(), 1);
    let exit = plan.region.slot_kinds_at_pc(plan.exit_pcs[0]);
    assert_eq!(exit[usize::from(OUTPUT.0)], ScalarSlotKind::Int);

    let module = std::sync::Arc::new(m);
    for jit_policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
        let mut vm = InterpreterImage::from_linked(module.clone()).unwrap()
            .instantiate(InterpreterConfig {
                jit_policy,
                timeout_ms: 0,
                max_instructions: 0,
                count_instructions: false,
                ..Default::default()
            })
            .unwrap();
        let value = vm.execute_function(ENTRY).unwrap();
        assert_eq!(value.try_as_i64(), Some(17));
        if cfg!(all(
            any(target_arch = "aarch64", target_arch = "x86_64"),
            any(target_os = "linux", target_os = "macos", target_os = "freebsd", target_os = "windows")
        ))
            && jit_policy == JitPolicy::AllowNative
        {
            assert_eq!(vm.state.baseline_jit().unwrap().live_frame_exits().returned, 1);
        }
    }
}

#[test]
fn explicit_loop_carried_input_remains_native() {
    check(
        Update::Increment,
        &[(0, 73, 0, 73), (1, 73, 0, 74), (5, -9, 0, -4)],
    );
}

#[test]
fn an_indirect_live_out_survives_the_native_exit() {
    let m = module_with_exit(Update::Increment, true);
    let plans = verify_osr_loop_regions(&m, ENTRY, &m.typed_facts);
    // Only the alias occurs after the loop.
    // A conservative refusal is safe. If accepted, the OSR transition must
    // publish the incremented slot before the dereference.
    for plan in plans {
        assert!(plan.written_regs.contains(&OUTPUT.0));
        for &exit in &plan.exit_pcs {
            assert_eq!(
                plan.region.slot_kinds_at_pc(exit)[usize::from(OUTPUT.0)],
                ScalarSlotKind::Int
            );
        }
    }
    for policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
        let mut vm = machine_for(m.clone(), policy);
        for turns in [3, 0, 1, 5] {
            let args = [turns, 100, 0].map(Value::from_i64);
            let result = vm.execute_function_with_args(ENTRY, &args).unwrap();
            assert_eq!(result.try_as_i64(), Some(100 + turns), "{policy:?}");
        }
    }
}

#[test]
fn metering_rebuilds_distinct_osr_groups_after_deopt_and_policy_changes() {
    if !verum_vbc::jit::host_supports_native_jit() {
        return;
    }
    let mut m = module(Update::Increment);
    // Prefix the second function with one extra increment. Its loop has
    // the same relative branches but a different entry PC and result.
    let mut f = m.functions[0].clone();
    f.id = FunctionId(1);
    f.name = m.intern_string("other_loop");
    f.bytecode_offset = m.bytecode.len() as u32;
    verum_vbc::bytecode::encode_instruction(
        &I::UnaryI {
            op: UnaryIntOp::Inc,
            dst: OUTPUT,
            src: OUTPUT,
        },
        &mut m.bytecode,
    );
    m.bytecode.extend_from_within(..f.bytecode_offset as usize);
    f.bytecode_length = m.bytecode.len() as u32 - f.bytecode_offset;
    let other = m.add_function(f);
    m.header.function_table_count = 2;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let ids = [ENTRY, other];
    let heads = ids.map(|id| verify_osr_loop_regions(&m, id, &m.typed_facts)[0].entry_pc);
    assert_ne!(heads[0], heads[1]);

    let mut vm = machine_for(m, JitPolicy::AllowNative);
    let exits = |vm: &Interpreter| vm.state.baseline_jit().unwrap().live_frame_exits();
    let run = |vm: &mut Interpreter, i: usize| {
        let args = [8, 73, 0].map(Value::from_i64);
        let result = vm.execute_function_with_args(ids[i], &args).unwrap();
        assert_eq!(result.try_as_i64(), Some(81 + i as i64));
    };
    // A stale group index could alias the other function after an arena
    // replacement. Check both PCs for each slot before repopulating it.
    let check = |vm: &Interpreter, live: [bool; 2]| {
        let cache = vm.state.baseline_jit().unwrap();
        for (i, id) in ids.into_iter().enumerate() {
            for (j, pc) in heads.into_iter().enumerate() {
                assert_eq!(
                    cache.may_have_osr_at(&vm.state.module, id, pc),
                    live[i] && i == j
                );
            }
        }
    };
    for (metered, order) in [(false, [0, 1]), (true, [1, 0]), (false, [0, 1])] {
        let mut live = [false; 2];
        for i in order {
            let before = exits(&vm);
            // Exact budget forces at least one native backedge fuel exit
            // before Tier 0 completes the final comparison and return.
            let end = vm.state.global_instruction_count + 2 + i as u64 + 8 * 5 + 2;
            vm.state.config.max_instructions = if metered { end } else { 0 };
            run(&mut vm, i);
            if metered {
                assert_eq!(vm.state.global_instruction_count, end);
                assert!(exits(&vm).deoptimized > before.deoptimized);
            } else {
                assert_eq!(exits(&vm).returned, before.returned + 1);
            }
            live[i] = true;
            check(&vm, live);
        }
        if metered {
            let before = exits(&vm);
            vm.state.config.jit_policy = JitPolicy::Disabled;
            vm.state.config.max_instructions = 0;
            run(&mut vm, 0);
            assert_eq!(exits(&vm), before);
            check(&vm, live);
            vm.state.config.jit_policy = JitPolicy::AllowNative;
        }
    }
}

// T6929. LoadI, NewList and the OSR header exhaust the counter.
// The body cannot publish an increment or jump to the exit.
#[test]
fn counter_ceiling_stops_osr_before_the_first_loop_write() {
    for policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
        for limit in [u64::MAX, 0] {
            let mut vm = machine(Update::Increment, policy);
            vm.state.config.max_instructions = limit;
            vm.state.global_instruction_count = u64::MAX - 3;
            let args = [4, 73, 0].map(Value::from_i64);
            let result = vm.execute_function_with_args(ENTRY, &args);
            assert!(
                matches!(
                    result,
                    Err(InterpreterError::InstructionLimitExceeded {
                        count: u64::MAX,
                        limit: u64::MAX
                    })
                ),
                "{policy:?} {limit}: {result:?}"
            );
            assert_eq!(vm.state.global_instruction_count, u64::MAX);
            assert_eq!(vm.state.get_reg(OUTPUT).try_as_i64(), Some(73));
            assert_eq!(vm.state.get_reg(INDEX).try_as_i64(), Some(0));
            let mut pc = vm.state.call_stack.current().unwrap().pc as usize;
            let op = verum_vbc::bytecode::decode_instruction(&vm.state.module.bytecode, &mut pc)
                .unwrap();
            assert!(matches!(op, I::Nop), "{op:?}");
        }
    }
}
