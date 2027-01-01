//! Execute a cached image through ordinary dispatch. A successfully compiled
//! child alone cannot satisfy the sequence counters.
use crate::{
    Value,
    bytecode::encode_instructions_with_fixup,
    instruction::{BinaryFloatOp, Instruction as I, Reg, RegRange, UnaryFloatOp},
    interpreter::{Interpreter, InterpreterConfig, InterpreterError, InterpreterImage},
    jit::{JitPolicy, host_supports_native_jit},
    module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule},
    typed_facts::TypedExecutionFacts,
    types::{CbgrTier, FieldDescriptor, Mutability, TypeDescriptor, TypeId, TypeKind, TypeRef},
};
use verum_common::List;

const ROOT: FunctionId = FunctionId(0);
const READ: FunctionId = FunctionId(1);
const NEGATE: FunctionId = FunctionId(2);
const ROW: TypeId = TypeId(TypeId::FIRST_USER);
const TEMP: Reg = Reg(128);
const ARG: Reg = Reg(129);

fn image(second_owner: Reg) -> List<u8> {
    image_with(second_owner, false, |_| {})
}

fn image_with(second_owner: Reg, rebind: bool, extend: impl FnOnce(&mut VbcModule)) -> List<u8> {
    let mut m = VbcModule::new("borrowed_execution".into());
    let mut row = TypeDescriptor {
        id: ROW,
        kind: TypeKind::Record,
        name: m.intern_string("Row"),
        ..Default::default()
    };
    row.fields.push(FieldDescriptor {
        name: m.intern_string("value"),
        type_ref: TypeRef::Concrete(TypeId::FLOAT),
        declaration_type: Some(TypeRef::Concrete(TypeId::FLOAT)),
        ..Default::default()
    });
    m.types.push(row);
    let mut root = List::from_iter([I::Nop]);
    for (src, child, dst) in [(Reg(0), READ, Reg(4)), (second_owner, NEGATE, Reg(5))] {
        if rebind && child == NEGATE {
            root.push(I::Mov {
                dst: Reg(0),
                src: Reg(1),
            });
        }
        root.extend([
            I::Ref { dst: TEMP, src },
            I::Mov {
                dst: ARG,
                src: TEMP,
            },
            I::Call {
                dst: TEMP,
                func_id: child.0,
                args: RegRange::new(ARG, 1),
            },
            I::Mov { dst, src: TEMP },
        ]);
    }
    // Both results and the last surviving reference must be materialized.
    root.extend([
        I::GetF {
            dst: Reg(7),
            obj: ARG,
            field_idx: 0,
        },
        I::BinaryF {
            op: BinaryFloatOp::Sub,
            dst: Reg(6),
            a: Reg(4),
            b: Reg(5),
        },
        I::BinaryF {
            op: BinaryFloatOp::Add,
            dst: Reg(6),
            a: Reg(6),
            b: Reg(7),
        },
        I::Ret { value: Reg(6) },
    ]);
    let read = [
        I::GetF {
            dst: Reg(1),
            obj: Reg(0),
            field_idx: 0,
        },
        I::Ret { value: Reg(1) },
    ];
    let negate = [
        I::Call {
            dst: Reg(1),
            func_id: READ.0,
            args: RegRange::new(Reg(0), 1),
        },
        I::UnaryF {
            op: UnaryFloatOp::Neg,
            dst: Reg(1),
            src: Reg(1),
        },
        I::Ret { value: Reg(1) },
    ];
    for (id, name, code) in [
        (ROOT, "combine", root.as_slice()),
        (READ, "read_row", read.as_slice()),
        (NEGATE, "negate_row", negate.as_slice()),
    ] {
        let mut f = FunctionDescriptor::new(m.intern_string(name));
        f.id = id;
        f.register_count = if id == ROOT { ARG.0 + 1 } else { 2 };
        f.return_type = TypeRef::Concrete(TypeId::FLOAT);
        for name in ["first", "second"]
            .into_iter()
            .take(if id == ROOT { 2 } else { 1 })
        {
            f.params.push(ParamDescriptor {
                name: m.intern_string(name),
                type_ref: TypeRef::Concrete(ROW),
                ..Default::default()
            });
        }
        if id != ROOT {
            f.semantic_params = Some(List::from_iter([Some(TypeRef::reference(
                TypeRef::Concrete(ROW),
                Mutability::Immutable,
                CbgrTier::Tier0,
            ))]));
        }
        f.bytecode_offset = m.bytecode.len() as u32;
        f.bytecode_length = encode_instructions_with_fixup(code, &mut m.bytecode) as u32;
        m.add_function(f);
    }
    extend(&mut m);
    m.finalize_header();
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    crate::serialize::serialize_interpreter_cache(&mut m).unwrap()
}

fn machine(bytes: &[u8], jit_policy: JitPolicy) -> (Interpreter, [Value; 2]) {
    let mut image = InterpreterImage::decode_cache(bytes).unwrap();
    image.prepare_dispatch();
    let mut vm = image
        .instantiate(InterpreterConfig {
            jit_policy,
            max_instructions: 0,
            timeout_ms: 0,
            count_instructions: false,
            ..Default::default()
        })
        .unwrap();
    let rows = [2.25, -5.5].map(|x| {
        let field = Value::from_f64(x).to_bits().to_ne_bytes();
        let object = vm
            .state
            .heap
            .alloc_with_init(ROW, field.len(), |data| {
                data.copy_from_slice(&field);
            })
            .unwrap();
        Value::from_ptr(object.as_ptr())
    });
    (vm, rows)
}

fn hits(vm: &Interpreter) -> (u64, u64) {
    let cache = vm.state.baseline_jit().unwrap();
    (
        cache.borrowed_sequence_exits(),
        cache.borrowed_sequence_calls(),
    )
}

#[test]
fn warm_shared_reads_rebind_the_owner_and_keep_the_last_loan() {
    if !host_supports_native_jit() {
        return;
    }
    for shared in [true, false] {
        let bytes = image(if shared { Reg(0) } else { Reg(1) });
        let (mut native, mut inputs) = machine(&bytes, JitPolicy::AllowNative);
        let (mut tier0, mut reference) = machine(&bytes, JitPolicy::Disabled);
        for round in 0..4 {
            let before = hits(&native);
            let expected = tier0.execute_function_with_args(ROOT, &reference).unwrap();
            let actual = native.execute_function_with_args(ROOT, &inputs).unwrap();
            assert_eq!(actual.bits(), expected.bits());
            let [x, y] = if round % 2 == 0 {
                [2.25, -5.5]
            } else {
                [-5.5, 2.25]
            };
            assert_eq!(actual.as_f64(), x + 2.0 * if shared { x } else { y });
            let refs = native.state.stats.cbgr_stats.tier0_refs;
            assert_eq!(refs, tier0.state.stats.cbgr_stats.tier0_refs);
            assert_eq!(refs, 2 * (round + 1));
            let after = hits(&native);
            if shared && round > 0 {
                assert_eq!(after, (before.0 + 1, before.1 + 2));
            } else if !shared {
                assert_eq!(after, (0, 0));
            }
            inputs.swap(0, 1);
            reference.swap(0, 1);
        }
    }
}

#[cfg(all(feature = "heap_census", feature = "dispatch_samples"))]
#[test]
fn direct_and_shared_reader_sites_partition_the_native_exits() {
    use crate::{bytecode::decode_instruction, jit::LiveFrameExits};

    if !host_supports_native_jit() {
        return;
    }
    let (mut vm, rows) = machine(&image(Reg(0)), JitPolicy::AllowNative);
    // Recover opcode PCs from the loaded image independently of both the
    // scheduling ledger and the group planner. TEMP and ARG are multi-byte.
    let module = &vm.state.module;
    let root = module.get_function(ROOT).unwrap();
    let start = root.bytecode_offset as usize;
    let code = &module.bytecode[start..start + root.bytecode_length as usize];
    let mut offset = 0;
    let mut first_ref = None;
    let mut calls = List::new();
    while offset < code.len() {
        let pc = offset as u32;
        match decode_instruction(code, &mut offset).unwrap() {
            I::Ref { .. } if first_ref.is_none() => first_ref = Some(pc),
            I::Call { func_id, .. } => calls.push((pc, FunctionId(func_id))),
            _ => {}
        }
    }
    let first_ref = first_ref.unwrap();
    assert_eq!(calls.len(), 2);
    assert_eq!((calls[0].1, calls[1].1), (READ, NEGATE));

    // Two cold direct calls. Later executions return once per group, with
    // both readers and the nested READ confined to that single native exit.
    for (direct, groups) in [(0, 0), (2, 0), (2, 1), (2, 2)] {
        if direct != 0 {
            let value = vm.execute_function_with_args(ROOT, &rows).unwrap();
            assert_eq!(value.as_f64(), 6.75);
        }
        let cache = vm.state.baseline_jit().unwrap();
        assert_eq!(hits(&vm), (groups, 2 * groups));
        assert_eq!(cache.joined_osr_exits(), 0);
        assert_eq!(cache.osr_samples().totals(), Default::default());
        assert_eq!(cache.osr_samples().rows().count(), 0);
        assert_eq!(
            cache.whole_function_exits(),
            Some(LiveFrameExits {
                returned: direct,
                deoptimized: 0,
            })
        );
        assert_eq!(
            cache.live_frame_exits(),
            LiveFrameExits {
                returned: direct + groups,
                deoptimized: 0,
            }
        );
        let census = vm.state.heap.census();
        assert_eq!(census.iteration_losses, 0);
        let mut observed = List::new();
        for (site, count) in &census.iteration_probes {
            if site.reason.starts_with("jit_") {
                assert_eq!(site.caller, ROOT);
                observed.push((site.header, site.target, site.reason, *count));
            }
        }
        let mut expected = List::new();
        if groups > 0 {
            expected.push((first_ref, ROOT, "jit_shared_readers", groups));
        }
        if direct > 0 {
            for &(pc, target) in &calls {
                expected.push((pc, target, "jit_direct_return", 1));
            }
        }
        observed.sort_by_key(|row| row.0);
        assert_eq!(observed, expected);
    }
}

#[test]
fn separated_readers_rebind_without_emitting_or_counting_a_group() {
    if !host_supports_native_jit() {
        return;
    }
    let bytes = image_with(Reg(0), true, |_| {});
    let (mut vm, mut rows) = machine(&bytes, JitPolicy::AllowNative);
    let (mut slow, mut reference) = machine(&bytes, JitPolicy::Disabled);
    let mut refs = List::new();
    let mut calls = List::new();
    let module = &vm.state.module;
    let root = module.get_function(ROOT).unwrap();
    let start = root.bytecode_offset as usize;
    let code = &module.bytecode[start..start + root.bytecode_length as usize];
    let mut cursor = 0;
    while cursor < code.len() {
        let pc = cursor as u32;
        match crate::bytecode::decode_instruction(code, &mut cursor).unwrap() {
            I::Ref { .. } => refs.push(pc),
            I::Call { func_id, .. } => calls.push((pc, FunctionId(func_id))),
            _ => {}
        }
    }
    assert_eq!((refs.len(), calls.len()), (2, 2));
    let mut compiled = None;
    for round in 1..=3u64 {
        let want = slow.execute_function_with_args(ROOT, &reference).unwrap();
        let got = vm.execute_function_with_args(ROOT, &rows).unwrap();
        assert_eq!(got.bits(), want.bits());
        assert_eq!(got.as_f64(), if round == 2 { -1.0 } else { -8.75 });
        assert_eq!(vm.state.stats.cbgr_stats.tier0_refs, 2 * round);
        assert_eq!(hits(&vm), (0, 0));
        let cache = vm.state.baseline_jit().unwrap();
        assert_eq!(cache.live_frame_exits().returned, 2 * round);
        assert_eq!(
            *compiled.get_or_insert(cache.arena_code_bytes()),
            cache.arena_code_bytes()
        );
        for &pc in &refs {
            assert_eq!(cache.borrowed_group(ROOT, pc).is_some(), round > 1);
        }
        #[cfg(all(feature = "heap_census", feature = "dispatch_samples"))]
        {
            let census = vm.state.heap.census();
            assert_eq!(census.iteration_losses, 0);
            for (&entry, &(call, callee)) in refs.iter().zip(&calls) {
                for (pc, reason, expected) in [
                    (call, "jit_direct_return", 1),
                    (entry, "jit_reader_return", round - 1),
                ] {
                    let actual = census
                        .iteration_probes
                        .iter()
                        .filter(|(site, _)| {
                            site.caller == ROOT
                                && site.header == pc
                                && site.target == callee
                                && site.reason == reason
                        })
                        .map(|(_, n)| *n)
                        .sum::<u64>();
                    assert_eq!(actual, expected, "round {round} at {pc} for {reason}");
                }
            }
        }
        rows.swap(0, 1);
        reference.swap(0, 1);
    }

    // A prepared handle alone cannot distinguish a native commit from
    // a fallback. Exercise the actual Ref probe with changed live inputs.
    let state = &mut vm.state;
    let width = state.module.get_function(ROOT).unwrap().register_count;
    state.call_stack.push_frame(ROOT, width, 0, Reg(0)).unwrap();
    state.registers.push_frame(width);
    state
        .call_stack
        .current_mut()
        .unwrap()
        .parameter_convention_checked = true;
    for (i, &pc) in refs.iter().enumerate() {
        let dst = Reg(4 + i as u16);
        state.call_stack.set_pc(pc);
        state.set_reg(Reg(0), Value::unit());
        state.set_reg(dst, Value::unit());
        let charged = state.global_instruction_count;
        let loans = state.stats.cbgr_stats.tier0_refs;
        assert!(!crate::jit::borrowed_run::execute(state, ROOT, pc).unwrap());
        assert_eq!(state.global_instruction_count, charged);
        assert_eq!(state.stats.cbgr_stats.tier0_refs, loans);
        assert_eq!(state.call_stack.current().unwrap().pc, pc);
        assert_eq!(state.get_reg(dst).bits(), Value::unit().bits());
        state.set_reg(Reg(0), rows[i]);
        assert!(crate::jit::borrowed_run::execute(state, ROOT, pc).unwrap());
        assert_eq!(state.stats.cbgr_stats.tier0_refs, loans + 1);
        assert_eq!(state.get_reg(dst).as_f64(), [-5.5, -2.25][i]);
    }
    let frame = state.call_stack.pop_frame().unwrap();
    state.registers.pop_frame(frame.reg_base);
}

#[derive(Debug, PartialEq, Eq)]
enum Outcome {
    Stopped(FunctionId, u32, usize, u64),
    Returned(u64),
}

fn limited(bytes: &[u8], policy: JitPolicy, budget: u64) -> Outcome {
    let (mut vm, rows) = machine(bytes, policy);
    for _ in 0..2 {
        vm.execute_function_with_args(ROOT, &rows).unwrap();
    }
    let before = vm.state.baseline_jit().map(|_| hits(&vm));
    if let Some((groups, calls)) = before {
        assert!(groups > 0 && calls >= 2);
    }
    // Each policy has its own unmetered warm-up charges.
    let limit = vm.state.global_instruction_count + budget;
    vm.state.config.max_instructions = limit;
    let refs = vm.state.stats.cbgr_stats.tier0_refs;
    let result = vm.execute_function_with_args(ROOT, &rows);
    assert_eq!(vm.state.baseline_jit().map(|_| hits(&vm)), before);
    match result {
        Err(InterpreterError::InstructionLimitExceeded {
            count,
            limit: reported,
        }) => {
            assert_eq!((reported, count), (limit, limit + 1));
            assert_eq!(vm.state.global_instruction_count, count);
            let stack = &vm.state.call_stack;
            let top = stack.current().unwrap();
            Outcome::Stopped(
                top.function,
                top.pc,
                stack.depth(),
                vm.state.stats.cbgr_stats.tier0_refs - refs,
            )
        }
        Ok(value) => {
            assert_eq!(vm.state.global_instruction_count, limit);
            Outcome::Returned(value.bits())
        }
        Err(error) => panic!("unexpected stop at budget {budget}: {error:?}"),
    }
}

#[test]
fn a_group_cannot_cross_into_exact_step_accounting() {
    if !host_supports_native_jit() {
        return;
    }
    let bytes = image(Reg(0));
    let (mut vm, rows) = machine(&bytes, JitPolicy::AllowNative);
    for _ in 0..2 {
        vm.execute_function_with_args(ROOT, &rows).unwrap();
    }
    let before = hits(&vm);
    assert!(before.0 > 0);
    // Nop, Ref, Mov enter the exact-count window just before the first Call.
    let start = u64::MAX - crate::jit::NATIVE_FUEL - 3;
    vm.state.global_instruction_count = start;
    let result = vm.execute_function_with_args(ROOT, &rows).unwrap();
    assert_eq!(result.as_f64(), 6.75);
    assert_eq!(hits(&vm), before);
    assert_eq!(vm.state.global_instruction_count - start, 20);
}

#[test]
fn a_live_instruction_limit_disables_the_warm_group_at_every_boundary() {
    if !host_supports_native_jit() {
        return;
    }
    // Thirteen caller operations, two visits to READ and three operations in NEGATE.
    let bytes = image(Reg(0));
    for budget in 1..=20 {
        let expected = limited(&bytes, JitPolicy::Disabled, budget);
        assert_eq!(matches!(expected, Outcome::Returned(_)), budget == 20);
        assert_eq!(
            limited(&bytes, JitPolicy::AllowNative, budget),
            expected,
            "budget {budget}"
        );
    }
}

#[test]
fn hot_readers_rebase_the_loan_and_recheck_nested_frame_room() {
    use crate::interpreter::CallStack;

    if !host_supports_native_jit() {
        return;
    }
    const SWAP: FunctionId = FunctionId(3);
    const OUTER: FunctionId = FunctionId(4);
    let bytes = image_with(Reg(0), false, |m| {
        // SWAP keeps the old owner in the caller's r0. The reader will
        // receive the other record of the same type in its own r0.
        for (id, name, target, first) in [
            (SWAP, "swap_rows", ROOT, Reg(1)),
            (OUTER, "forward_rows", SWAP, Reg(0)),
        ] {
            let mut f = FunctionDescriptor::new(m.intern_string(name));
            f.id = id;
            f.params = m.get_function(ROOT).unwrap().params.clone();
            f.register_count = 4;
            f.return_type = TypeRef::Concrete(TypeId::FLOAT);
            let body = [
                I::Mov {
                    dst: Reg(2),
                    src: Reg(0),
                },
                I::Call {
                    dst: Reg(3),
                    func_id: target.0,
                    args: RegRange::new(first, 2),
                },
                I::Ret { value: Reg(3) },
            ];
            f.bytecode_offset = m.bytecode.len() as u32;
            f.bytecode_length = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
            m.add_function(f);
        }
    });
    let mut traces = List::new();
    for policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
        let (mut vm, rows) = machine(&bytes, policy);
        for _ in 0..2 {
            assert_eq!(
                vm.execute_function_with_args(ROOT, &rows).unwrap().as_f64(),
                6.75
            );
        }
        let compiled = vm.state.baseline_jit().map(|_| hits(&vm));
        assert_eq!(compiled.is_some(), policy == JitPolicy::AllowNative);
        if let Some((groups, calls)) = compiled {
            assert!(groups > 0 && calls == 2 * groups);
        }
        // Narrow the empty guest stack without resetting the image or VM.
        assert_eq!(vm.state.call_stack.depth(), 0);
        vm.state.config.max_stack_depth = 4;
        vm.state.call_stack = CallStack::with_max_depth(4);
        for (id, expected) in [(SWAP, -16.5), (ROOT, 6.75)] {
            let refs = vm.state.stats.cbgr_stats.tier0_refs;
            assert_eq!(
                vm.execute_function_with_args(id, &rows).unwrap().as_f64(),
                expected
            );
            assert_eq!(vm.state.stats.cbgr_stats.tier0_refs - refs, 2);
        }
        let before = vm.state.baseline_jit().map(|_| hits(&vm));
        assert_eq!(
            before,
            compiled.map(|(groups, calls)| (groups + 2, calls + 4))
        );

        // Only one frame remains below ROOT. Its first READ can return,
        // but NEGATE must not hide its own nested READ behind the group.
        let refs = vm.state.stats.cbgr_stats.tier0_refs;
        let error = vm.execute_function_with_args(OUTER, &rows).unwrap_err();
        assert!(matches!(
            error,
            InterpreterError::StackOverflow {
                depth: 4,
                max_depth: 4
            }
        ));
        assert_eq!(vm.state.baseline_jit().map(|_| hits(&vm)), before);
        assert_eq!(vm.state.stats.cbgr_stats.tier0_refs - refs, 2);
        assert_eq!(vm.state.call_stack.current().unwrap().function, NEGATE);
        traces.push(vm.state.call_stack.stack_trace());
    }
    assert_eq!(traces[0], traces[1]);
}
