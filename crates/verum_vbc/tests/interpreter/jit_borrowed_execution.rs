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
    image_with_tail(
        second_owner,
        rebind,
        &[I::GetF {
            dst: Reg(7),
            obj: ARG,
            field_idx: 0,
        }],
        extend,
    )
}

fn image_with_tail(
    second_owner: Reg,
    rebind: bool,
    tail: &[I],
    extend: impl FnOnce(&mut VbcModule),
) -> List<u8> {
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
    root.extend(tail.iter().cloned());
    root.extend([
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
                // Two reads in the same native window do not cross an edge.
                #[cfg(feature = "dispatch_samples")]
                assert_eq!(
                    native.state.baseline_jit().unwrap().borrowed_window_transfers(),
                    0
                );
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
        let split = cache.function_exit_breakdown().unwrap();
        assert_eq!(split.ordinary.returned, direct);
        assert_eq!((split.readers, split.pair_first, split.pair_second), (0, 0, 0));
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
        #[cfg(feature = "dispatch_samples")]
        {
            // The first two calls dispatch directly. Only later entries
            // use the installed readers, with the same combined total.
            let split = cache.function_exit_breakdown().unwrap();
            assert_eq!(cache.whole_function_exits().unwrap().returned, 2 * round);
            assert_eq!(split.ordinary.returned, 2);
            assert_eq!(split.readers, 2 * (round - 1));
            assert_eq!((split.pair_first, split.pair_second), (0, 0));
        }
        assert_eq!(
            *compiled.get_or_insert(cache.arena_code_bytes()),
            cache.arena_code_bytes()
        );
        for (i, &pc) in refs.iter().enumerate() {
            use crate::jit::borrowed_calls::BorrowedRoute;

            let installed = cache.borrowed_group(ROOT, pc);
            assert_eq!(installed.is_some(), round > 1);
            if let Some(expected) = installed {
                let route = cache.borrowed_route(&vm.state.module, ROOT, pc, |_| unreachable!());
                let Some(BorrowedRoute::Native(index)) = route else {
                    panic!("expected an installed reader at {pc}");
                };
                let indexed = cache.borrowed_group_at(ROOT, pc, index).unwrap();
                assert!(std::ptr::eq(indexed, expected));
                assert!(cache.borrowed_group_at(ROOT, refs[1 - i], index).is_none());
                assert!(cache.borrowed_group_at(ROOT, pc, u16::MAX).is_none());
            }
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

#[test]
fn ordinary_return_then_conditional_readers_preserve_both_loans_and_unwind() {
    use crate::{
        bytecode::decode_instruction,
        encoding::encode_reg,
        instruction::{CompareOp, TextSubOpcode},
        module::Constant,
    };
    if !host_supports_native_jit() {
        return;
    }
    const PRODUCE: FunctionId = FunctionId(3);
    const CHECK: FunctionId = FunctionId(4);
    const ENTRY: FunctionId = FunctionId(5);
    let bytes = image_with(Reg(0), false, |m| {
        let sid = m.intern_string("received");
        let text = m.add_constant(Constant::String(sid)).0;
        let zero = m.add_constant(Constant::Float(0.0)).0;
        let threshold = m.add_constant(Constant::Float(4.0)).0;
        let produce = [
            I::LoadK { dst: Reg(1), const_id: text },
            I::Ret { value: Reg(1) },
        ];
        let check = [
            I::GetF { dst: Reg(1), obj: Reg(0), field_idx: 0 },
            I::LoadK { dst: Reg(2), const_id: zero },
            I::CmpF { op: CompareOp::Gt, dst: Reg(1), a: Reg(1), b: Reg(2) },
            I::Ret { value: Reg(1) },
        ];
        let mut operands = Default::default();
        encode_reg(Reg(12), &mut operands);
        encode_reg(Reg(13), &mut operands);
        let entry = [
            I::LoadUnit { dst: Reg(5) },
            I::TryBegin { handler_offset: 32 }, // 1 -> 33
            I::Ref { dst: Reg(3), src: Reg(0) },
            I::Mov { dst: Reg(4), src: Reg(3) },
            I::Call { dst: Reg(3), func_id: PRODUCE.0, args: RegRange::new(Reg(4), 1) },
            I::Mov { dst: Reg(5), src: Reg(3) }, // publish the ordinary return
            I::Ref { dst: Reg(6), src: Reg(0) }, // 6
            I::Mov { dst: Reg(7), src: Reg(6) },
            I::Call { dst: Reg(6), func_id: READ.0, args: RegRange::new(Reg(7), 1) },
            I::LoadK { dst: Reg(9), const_id: zero },
            I::BinaryF { op: BinaryFloatOp::Sub, dst: Reg(10), a: Reg(6), b: Reg(9) },
            I::UnaryF { op: UnaryFloatOp::Abs, dst: Reg(9), src: Reg(10) },
            I::LoadK { dst: Reg(10), const_id: threshold },
            I::CmpF { op: CompareOp::Gt, dst: Reg(6), a: Reg(9), b: Reg(10) },
            I::DropTyped { src: Reg(9), type_ref: TypeRef::Concrete(TypeId::FLOAT) },
            I::DropTyped { src: Reg(10), type_ref: TypeRef::Concrete(TypeId::FLOAT) },
            I::JmpNot { cond: Reg(6), offset: 4 }, // 16 -> 20
            I::JmpNot { cond: Reg(2), offset: 2 }, // 17 -> 19
            I::Throw { error: Reg(5) }, // no second loan
            I::Mov { dst: Reg(0), src: Reg(1) }, // same slot and generation, new object
            I::LoadUnit { dst: Reg(11) },
            I::Ref { dst: Reg(6), src: Reg(0) }, // 21
            I::Mov { dst: Reg(8), src: Reg(6) },
            I::Call { dst: Reg(6), func_id: CHECK.0, args: RegRange::new(Reg(8), 1) },
            I::Not { dst: Reg(10), src: Reg(6) },
            I::JmpNot { cond: Reg(10), offset: 2 }, // 25 -> 27
            I::Throw { error: Reg(5) }, // both loans have been created
            I::GetF { dst: Reg(9), obj: Reg(7), field_idx: 0 },
            I::GetF { dst: Reg(10), obj: Reg(8), field_idx: 0 },
            I::BinaryF { op: BinaryFloatOp::Add, dst: Reg(12), a: Reg(9), b: Reg(10) },
            I::DropTyped { src: Reg(5), type_ref: TypeRef::Concrete(TypeId::TEXT) },
            I::TryEnd,
            I::Ret { value: Reg(12) },
            I::GetException { dst: Reg(13) }, // 33
            I::TextExtended { sub_op: TextSubOpcode::ByteLen as u8, operands },
            I::CvtIF { dst: Reg(9), src: Reg(12) },
            I::DropTyped { src: Reg(5), type_ref: TypeRef::Concrete(TypeId::TEXT) },
            I::Ret { value: Reg(9) },
        ];
        for (id, name, code, count, result) in [
            (PRODUCE, "produce", produce.as_slice(), 2, TypeId::TEXT),
            (CHECK, "check", check.as_slice(), 3, TypeId::BOOL),
            (ENTRY, "after_return", entry.as_slice(), 14, TypeId::FLOAT),
        ] {
            let mut f = FunctionDescriptor::new(m.intern_string(name));
            f.id = id;
            f.register_count = count;
            f.return_type = TypeRef::Concrete(result);
            if id == ENTRY {
                f.params = m.get_function(ROOT).unwrap().params.clone();
                f.params.push(ParamDescriptor {
                    name: m.intern_string("interrupt"),
                    type_ref: TypeRef::Concrete(TypeId::BOOL),
                    ..Default::default()
                });
            } else {
                let reader = m.get_function(READ).unwrap();
                f.params = reader.params.clone();
                f.semantic_params = reader.semantic_params.clone();
            }
            f.bytecode_offset = m.bytecode.len() as u32;
            f.bytecode_length = encode_instructions_with_fixup(code, &mut m.bytecode) as u32;
            assert_eq!(m.add_function(f), id);
        }
    });
    let (mut jit, rows) = machine(&bytes, JitPolicy::AllowNative);
    let (mut slow, controls) = machine(&bytes, JitPolicy::Disabled);
    let m = &jit.state.module;
    let f = m.get_function(ENTRY).unwrap();
    let start = f.bytecode_offset as usize;
    let body = &m.bytecode[start..start + f.bytecode_length as usize];
    let mut cursor = 0;
    let mut refs = List::new();
    while cursor < body.len() {
        let pc = cursor as u32;
        if matches!(decode_instruction(body, &mut cursor).unwrap(), I::Ref { .. }) {
            refs.push(pc);
        }
    }
    assert_eq!(refs.len(), 3);
    // Warm both sites, then throw before the second, rebind, throw after
    // the second and re-enter the original path on the same image.
    for (round, (a, b, stop, answer, loans)) in [
        (0, 1, false, 4.5, 3),
        (0, 1, false, 4.5, 3),
        (0, 1, false, 4.5, 3),
        (1, 0, true, 8.0, 2),
        (1, 0, false, 4.5, 3),
        (1, 1, false, 8.0, 3),
        (0, 1, true, 4.5, 3),
    ].into_iter().enumerate() {
        let before = jit.state.stats.cbgr_stats.tier0_refs;
        let stop = Value::from_bool(stop);
        let got = jit.execute_function_with_args(ENTRY, &[rows[a], rows[b], stop]).unwrap();
        let want = slow.execute_function_with_args(ENTRY, &[controls[a], controls[b], stop]).unwrap();
        assert_eq!(want.bits(), Value::from_f64(answer).bits());
        assert_eq!(got.bits(), want.bits());
        assert_eq!(jit.state.stats.cbgr_stats.tier0_refs - before, loans);
        assert_eq!(jit.state.stats.cbgr_stats.tier0_refs, slow.state.stats.cbgr_stats.tier0_refs);
        assert!(jit.state.exception_handlers.is_empty() && jit.state.call_stack.is_empty());
        let cache = jit.state.baseline_jit().unwrap();
        assert!(cache.borrowed_group(ENTRY, refs[0]).is_none());
        if round > 0 {
            for &pc in &refs.as_slice()[1..] {
                assert!(cache.borrowed_group(ENTRY, pc).is_some());
            }
            let first = cache.borrowed_group(ENTRY, refs[1]).unwrap();
            assert_eq!(
                first.transfer_attempts.load(std::sync::atomic::Ordering::Relaxed),
                [0, 0, 1, 1, 1, 1, 2][round],
                "attempts from committed branch only, round {round}"
            );
            assert_eq!(hits(&jit), (0, 0));
        }
    }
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

// A non-scalar successor owns its ordinary frame, including every fault.
// Only the already verified loan moves can join the preceding reader group.
const MAKE: FunctionId = FunctionId(3);
const ARRAY: Reg = Reg(8);

fn array_image(source: Reg, gap: bool, before: &[I], after: &[I]) -> List<u8> {
    use crate::instruction::CompareOp;
    use verum_common::Heap;
    let ty = TypeRef::Array {
        element: Heap::new(TypeRef::Concrete(TypeId::FLOAT)),
        length: 1,
    };
    let mut tail = List::from_iter(before.iter().cloned());
    if gap {
        tail.push(I::Nop);
    }
    tail.extend([
        I::Ref {
            dst: TEMP,
            src: source,
        },
        I::Mov {
            dst: ARG,
            src: TEMP,
        },
        I::Call {
            dst: TEMP,
            func_id: MAKE.0,
            args: RegRange::new(ARG, 1),
        },
        I::Mov {
            dst: ARRAY,
            src: TEMP,
        },
        I::LoadI {
            dst: Reg(9),
            value: 0,
        },
        I::GetE {
            dst: Reg(7),
            arr: ARRAY,
            idx: Reg(9),
        },
        I::DropTyped {
            src: ARRAY,
            type_ref: ty.clone(),
        },
    ]);
    tail.extend(after.iter().cloned());
    image_with_tail(Reg(0), false, tail.as_slice(), |m| {
        let mut make = m.get_function(READ).unwrap().clone();
        make.name = m.intern_string("make");
        make.id = MAKE;
        make.register_count = 7;
        make.return_type = ty;
        make.bytecode_offset = m.bytecode.len() as u32;
        make.bytecode_length = encode_instructions_with_fixup(
            &[
                I::NewList {
                    dst: Reg(1),
                    capacity_hint: 1,
                },
                I::GetF {
                    dst: Reg(2),
                    obj: Reg(0),
                    field_idx: 0,
                },
                I::ListPush {
                    list: Reg(1),
                    val: Reg(2),
                },
                I::Mov {
                    dst: Reg(3),
                    src: Reg(1),
                },
                I::LoadI {
                    dst: Reg(4),
                    value: 0,
                },
                I::LoadF {
                    dst: Reg(5),
                    value: 0.0,
                },
                I::CmpF {
                    op: CompareOp::Lt,
                    dst: Reg(6),
                    a: Reg(2),
                    b: Reg(5),
                },
                I::JmpNot {
                    cond: Reg(6),
                    offset: 2,
                },
                I::LoadI {
                    dst: Reg(4),
                    value: 1,
                },
                I::SetE {
                    arr: Reg(3),
                    idx: Reg(4),
                    value: Reg(2),
                },
                I::Mov {
                    dst: Reg(5),
                    src: Reg(3),
                },
                I::Ret { value: Reg(5) },
            ],
            &mut m.bytecode,
        ) as u32;
        m.add_function(make);
    })
}

#[test]
fn array_call_starts_once_after_a_complete_matching_loan() {
    if !host_supports_native_jit() {
        return;
    }
    for (source, gap, forward) in [
        (Reg(0), false, true),
        (Reg(0), true, false),
        (Reg(1), false, false),
    ] {
        let bytes = array_image(source, gap, &[], &[]);
        let (mut vm, mut rows) = machine(&bytes, JitPolicy::AllowNative);
        if source == Reg(1) {
            rows.swap(0, 1);
        }
        for round in 0..3 {
            let hits_before = hits(&vm);
            let refs = vm.state.stats.cbgr_stats.tier0_refs;
            let alloc = vm.state.heap.stats().total_allocs;
            let frees = vm.state.heap.stats().total_frees;
            let got = vm.execute_function_with_args(ROOT, &rows).unwrap();
            assert_eq!(
                got.try_as_f64(),
                Some(if source == Reg(0) { 6.75 } else { -8.75 })
            );
            assert_eq!(vm.state.stats.cbgr_stats.tier0_refs - refs, 3);
            assert_eq!(vm.state.heap.stats().total_allocs - alloc, 2);
            if round > 0 {
                assert_eq!(hits(&vm), (hits_before.0 + 1, hits_before.1 + 2));
                assert_eq!(vm.state.heap.stats().total_frees - frees, 2);
            }
        }
        let s = &mut vm.state;
        let f = s.module.get_function(ROOT).unwrap();
        let width = f.register_count;
        let mut p = 0;
        let mut pcs = List::new();
        let wire = &s.module.bytecode[f.bytecode_offset as usize..];
        for _ in 0..12 {
            pcs.push(p as u32);
            crate::bytecode::decode_instruction(wire, &mut p).unwrap();
        }
        // One Nop, two four-op readers, then either another Nop or a loan.
        let entry = pcs[1];
        let stop = if forward { pcs[11] } else { pcs[9] };
        s.call_stack.push_frame(ROOT, width, 0, Reg(0)).unwrap();
        s.registers.push_frame(width);
        s.call_stack
            .current_mut()
            .unwrap()
            .parameter_convention_checked = true;
        s.set_reg(Reg(0), rows[0]);
        s.set_reg(Reg(1), rows[1]);
        s.set_reg(ARRAY, Value::from_i64(31));
        s.set_pc(entry);
        let refs = s.stats.cbgr_stats.tier0_refs;
        let allocated = s.heap.stats().total_allocs;
        let charged = s.global_instruction_count;
        s.config.max_instructions = charged + 1;
        assert!(!crate::jit::borrowed_run::execute(s, ROOT, entry).unwrap());
        assert_eq!(
            (
                s.pc(),
                s.global_instruction_count,
                s.stats.cbgr_stats.tier0_refs
            ),
            (entry, charged, refs)
        );
        s.config.max_instructions = 0;
        // The opening Ref is already charged. Include the outgoing loan
        // at the exact-metering boundary, but never charge its Call.
        let rest = if forward { 9 } else { 7 };
        let edge = u64::MAX - crate::jit::NATIVE_FUEL - rest;
        s.global_instruction_count = edge;
        assert!(!crate::jit::borrowed_run::execute(s, ROOT, entry).unwrap());
        assert_eq!(
            (
                s.pc(),
                s.global_instruction_count,
                s.stats.cbgr_stats.tier0_refs
            ),
            (entry, edge, refs)
        );
        s.global_instruction_count = charged;
        assert!(crate::jit::borrowed_run::execute(s, ROOT, entry).unwrap());
        assert_eq!(s.global_instruction_count, charged + rest);
        assert_eq!(s.pc(), stop);
        assert_eq!(s.call_stack.depth(), 1);
        assert_eq!(s.get_reg(Reg(0)), rows[0]);
        assert_eq!(s.get_reg(Reg(1)), rows[1]);
        assert_eq!(s.get_reg(ARRAY), Value::from_i64(31));
        assert_eq!(s.heap.stats().total_allocs, allocated);
        assert_eq!(
            s.stats.cbgr_stats.tier0_refs - refs,
            if forward { 3 } else { 2 }
        );
        let arg = s.get_reg(ARG);
        assert!(arg.is_cbgr_regref());
        if forward {
            assert_eq!(s.get_reg(TEMP), arg);
            assert_eq!(arg.cbgr_regref_abs(), s.reg_base());
            assert_eq!(
                arg.cbgr_regref_generation(),
                s.registers.get_generation(s.reg_base())
            );
        } else {
            assert!(s.get_reg(TEMP).is_float());
        }
        let frame = s.call_stack.pop_frame().unwrap();
        s.registers.pop_frame(frame.reg_base);
    }
}

#[test]
fn physical_array_store_fault_preserves_the_loan_and_parent_pc() {
    if !host_supports_native_jit() {
        return;
    }
    let bytes = array_image(Reg(0), false, &[], &[]);
    let mut trace = None;
    for mode in [JitPolicy::Disabled, JitPolicy::AllowNative] {
        let (mut vm, mut rows) = machine(&bytes, mode);
        for _ in 0..2 {
            vm.execute_function_with_args(ROOT, &rows).unwrap();
        }
        rows.swap(0, 1);
        let refs = vm.state.stats.cbgr_stats.tier0_refs;
        let alloc = vm.state.heap.stats().total_allocs;
        assert!(matches!(
            vm.execute_function_with_args(ROOT, &rows),
            Err(InterpreterError::IndexOutOfBounds {
                index: 1,
                length: 1
            })
        ));
        let s = &vm.state;
        assert_eq!(s.stats.cbgr_stats.tier0_refs - refs, 3);
        assert_eq!(s.heap.stats().total_allocs - alloc, 2);
        assert_eq!(s.call_stack.depth(), 2);
        assert_eq!(s.call_stack.current().unwrap().function, MAKE);
        let base = s.call_stack.parent().unwrap().reg_base;
        let arg = s.registers.get(base, ARG);
        assert!(arg.is_cbgr_regref());
        assert_eq!(arg, s.registers.get(base, TEMP));
        assert_eq!(arg, s.get_reg(Reg(0)));
        assert_eq!(s.registers.get(base, Reg(0)), rows[0]);
        assert_eq!(s.registers.get(base, Reg(1)), rows[1]);
        assert!(s.registers.get(base, ARRAY).is_unit());
        let active = s.call_stack.stack_trace();
        if let Some(expected) = &trace {
            assert_eq!(&active, expected);
        }
        trace = Some(active);
    }
}

#[test]
fn prepared_array_call_resumes_once_then_reborrows_the_rebound_receiver() {
    use crate::{
        bytecode::decode_instruction, interpreter::dispatch_loop_table, jit::borrowed_run::execute,
    };
    if !host_supports_native_jit() {
        return;
    }
    // Extend the two-reader group. The ordinary array method observes
    // the first row, then the last reader must observe the second row.
    let read = |dst| {
        [
            I::Ref {
                dst: TEMP,
                src: Reg(0),
            },
            I::Mov {
                dst: ARG,
                src: TEMP,
            },
            I::Call {
                dst: TEMP,
                func_id: READ.0,
                args: RegRange::new(ARG, 1),
            },
            I::Mov { dst, src: TEMP },
        ]
    };
    let mut before = List::new();
    for reg in 10..14 {
        before.extend(read(Reg(reg)));
    }
    let mut after = List::from_iter([I::Mov {
        dst: Reg(0),
        src: Reg(1),
    }]);
    after.extend(read(Reg(14)));
    after.push(I::BinaryF {
        op: BinaryFloatOp::Add,
        dst: Reg(7),
        a: Reg(7),
        b: Reg(14),
    });
    let bytes = array_image(Reg(0), false, &before, &after);
    let (mut vm, rows) = machine(&bytes, JitPolicy::AllowNative);
    for _ in 0..3 {
        let result = vm.execute_function_with_args(ROOT, &rows).unwrap();
        assert_eq!(result.try_as_f64(), Some(1.25)); // 3 * 2.25 - 5.5
    }
    let f = vm.state.module.get_function(ROOT).unwrap();
    let width = f.register_count;
    let start = f.bytecode_offset as usize;
    let wire = &vm.state.module.bytecode[start..start + f.bytecode_length as usize];
    let mut cursor = 0;
    let pcs: [u32; 41] = std::array::from_fn(|_| {
        let pc = cursor as u32;
        decode_instruction(wire, &mut cursor).unwrap();
        pc
    });
    assert_eq!(cursor, wire.len());
    let cache = vm.state.baseline_jit().unwrap();
    let plan = cache
        .borrowed_sequence(&vm.state.module, ROOT, pcs[1])
        .unwrap();
    assert!(plan.prepares_call);
    assert_eq!(plan.len(), 26); // six calls and only the next Ref + Mov
    assert_eq!(plan.resume_pc(plan.len()), Some(pcs[27]));
    assert!(cache.borrowed_group(ROOT, pcs[33]).is_some());

    for (second, expected) in [(rows[1], 1.25), (rows[0], 9.0), (rows[1], 1.25)] {
        let groups = hits(&vm);
        let s = &mut vm.state;
        let base = s.call_stack.push_frame(ROOT, width, 0, Reg(0)).unwrap();
        s.registers.push_frame(width);
        s.call_stack
            .current_mut()
            .unwrap()
            .parameter_convention_checked = true;
        s.set_reg(Reg(0), rows[0]);
        s.set_reg(Reg(1), second);
        s.set_reg(ARRAY, Value::unit());
        s.set_pc(pcs[1]);
        let count = s.global_instruction_count;
        let refs = s.stats.cbgr_stats.tier0_refs;
        let allocated = s.heap.stats().total_allocs;
        assert!(s.in_test_dispatch(|s| execute(s, ROOT, pcs[1]).unwrap()));
        assert_eq!((s.pc(), s.global_instruction_count), (pcs[27], count + 25));
        assert_eq!(s.stats.cbgr_stats.tier0_refs, refs + 7);
        let loan = s.get_reg(ARG);
        assert!(loan.is_cbgr_regref() && !loan.cbgr_regref_is_mut());
        assert_eq!(loan.cbgr_regref_abs(), base);
        assert_eq!(
            loan.cbgr_regref_generation(),
            s.registers.get_generation(base)
        );
        assert_eq!(s.get_reg(TEMP), loan);
        assert_eq!(s.get_reg(Reg(4)).try_as_f64(), Some(2.25));
        assert_eq!(s.get_reg(Reg(5)).try_as_f64(), Some(-2.25));

        // Charge exactly the ordinary Call. The next attempted step
        // must be the first instruction of MAKE, before any allocation.
        let limit = s.global_instruction_count + 1;
        s.config.max_instructions = limit;
        s.config.count_instructions = true;
        assert!(matches!(dispatch_loop_table(s),
            Err(InterpreterError::InstructionLimitExceeded { count, limit: cap })
            if cap == limit && count == limit + 1
        ));
        let frame = s.call_stack.current().unwrap();
        assert_eq!((frame.function, frame.pc), (MAKE, 0));
        assert_eq!(s.call_stack.parent().unwrap().pc, pcs[28]);
        assert_eq!(s.get_reg(Reg(0)), loan);
        assert_eq!(s.stats.cbgr_stats.tier0_refs, refs + 7);
        assert_eq!(s.heap.stats().total_allocs, allocated);
        let exits = s.baseline_jit().unwrap().live_frame_exits().returned;
        s.config.count_instructions = false;
        s.config.max_instructions = 0;
        assert_eq!(dispatch_loop_table(s).unwrap().try_as_f64(), Some(expected));
        assert_eq!(s.stats.cbgr_stats.tier0_refs, refs + 8);
        assert_eq!(s.heap.stats().total_allocs, allocated + 2);
        // Both the local-array producer `MAKE` (whole-function native JIT) and
        // the trailing reader group now complete natively (+2 exits total).
        assert_eq!(
            s.baseline_jit().unwrap().live_frame_exits().returned,
            exits + 2
        );
        assert!(s.call_stack.is_empty());
        assert_eq!(hits(&vm), (groups.0 + 1, groups.1 + 6));
    }
}
