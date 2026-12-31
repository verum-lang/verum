//! T6894. The host entry consumes one VM frame. Direct native edges must
//! respect the remaining frame budget even when all callees are cached.
use std::sync::Arc;
use verum_vbc::{
    bytecode::encode_instruction,
    instruction::{Instruction as I, Reg, RegRange, UnaryIntOp},
    interpreter::{Interpreter, InterpreterConfig, InterpreterError, InterpreterImage},
    jit::{JitCache, JitPolicy, LiveFrameExits},
    module::{FunctionDescriptor, FunctionId, VbcModule},
    typed_facts::TypedExecutionFacts,
    types::{TypeId, TypeRef},
};

const LEAF: u32 = 5;

// f5 returns 100. Each caller increments the result after its Call, so
// none of the edges can be replaced by a tail call.
fn chain() -> Arc<VbcModule> {
    call_chain(false)
}

fn call_chain(repeat_getter: bool) -> Arc<VbcModule> {
    let mut module = VbcModule::new("stack_depth".into());
    for i in 0..=LEAF {
        let mut f = FunctionDescriptor::new(module.intern_string(&format!("f{i}")));
        f.id = FunctionId(i);
        f.register_count = 1;
        f.return_type = TypeRef::Concrete(TypeId::INT);
        f.bytecode_offset = module.bytecode.len() as u32;
        let mut emit = |op| encode_instruction(&op, &mut module.bytecode);
        if i == LEAF {
            emit(I::LoadI {
                dst: Reg(0),
                value: 100,
            });
        } else {
            emit(I::Call {
                dst: Reg(0),
                func_id: i + 1,
                args: RegRange::new(Reg(0), 0),
            });
            if repeat_getter && i + 1 == LEAF {
                emit(I::Call {
                    dst: Reg(0),
                    func_id: LEAF,
                    args: RegRange::default(),
                });
            } else {
                emit(I::UnaryI {
                    op: UnaryIntOp::Inc,
                    dst: Reg(0),
                    src: Reg(0),
                });
            }
        }
        emit(I::Ret { value: Reg(0) });
        f.bytecode_length = module.bytecode.len() as u32 - f.bytecode_offset;
        module.add_function(f);
    }
    module.header.function_table_count = LEAF + 1;
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
    Arc::new(module)
}

fn machine(policy: JitPolicy, limit: usize) -> Interpreter {
    InterpreterImage::from_linked(chain())
        .unwrap()
        .instantiate(InterpreterConfig {
            jit_policy: policy,
            max_stack_depth: limit,
            // Metering already separates child frames, masking the direct edge.
            max_instructions: 0,
            timeout_ms: 0,
            cancel_flag: None,
            count_instructions: false,
            ..Default::default()
        })
        .unwrap()
}

fn exits(vm: &Interpreter) -> LiveFrameExits {
    vm.state
        .baseline_jit()
        .map(JitCache::live_frame_exits)
        .unwrap_or_default()
}

fn overflow(vm: &mut Interpreter, root: u32, limit: usize) {
    let before = exits(vm);
    let error = vm.execute_function(FunctionId(root)).unwrap_err();
    match error {
        InterpreterError::StackOverflow { depth, max_depth } => {
            assert_eq!((depth, max_depth), (limit, limit), "f{root}");
        }
        other => panic!("f{root}, limit {limit}: {other:?}"),
    }
    assert_eq!(exits(vm).returned, before.returned);
}

fn exact_fit(vm: &mut Interpreter, root: u32, policy: JitPolicy) {
    let before = exits(vm);
    let value = vm.execute_function(FunctionId(root)).unwrap();
    assert_eq!(value.try_as_i64(), Some(100 + i64::from(LEAF - root)));
    let native = cfg!(all(
        any(target_arch = "aarch64", target_arch = "x86_64"),
        any(target_os = "linux", target_os = "macos", target_os = "freebsd", target_os = "windows")
    )) && policy == JitPolicy::AllowNative;
    let after = exits(vm);
    assert_eq!(
        after.returned,
        before.returned + u64::from(native),
        "f{root}"
    );
    assert_eq!(after.deoptimized, before.deoptimized);
}

#[test]
fn live_calls_preserve_stack_overflow_on_cold_and_warm_frames() {
    for policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
        for limit in [1, 2, 4] {
            let root = LEAF - limit as u32;
            let mut vm = machine(policy, limit);
            overflow(&mut vm, root, limit);
            vm.reset();
            // The same suffix fits as a host entry, but not below its caller.
            exact_fit(&mut vm, root + 1, policy);
            overflow(&mut vm, root, limit);
        }
    }
}

#[test]
fn two_folded_getters_fit_two_frames_and_retire_exactly_seven_ops() {
    // Call + LoadI + Ret, twice, then the caller's own Ret.
    let module = call_chain(true);
    let caller = FunctionId(LEAF - 1);
    let region = verum_vbc::jit::verify::verify_scalar_region(&module, caller, &module.typed_facts)
        .expect("two ordinary constant getters");
    assert!(!region.has_calls);
    assert_eq!(region.instructions.len(), 3);
    for op in region.instructions.iter().take(2) {
        assert!(matches!(op.instr, I::Call { .. }));
        assert_eq!(op.const_bits, Some(100));
    }
    for jit_policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
        for limit in 1..=7 {
            let mut vm = InterpreterImage::from_linked(module.clone())
                .unwrap()
                .instantiate(InterpreterConfig {
                    jit_policy,
                    max_stack_depth: 2,
                    max_instructions: limit,
                    timeout_ms: 0,
                    cancel_flag: None,
                    count_instructions: false,
                    ..Default::default()
                })
                .unwrap();
            let result = vm.execute_function(caller);
            assert_eq!(vm.state.global_instruction_count, (limit + 1).min(7));
            if limit < 7 {
                assert!(matches!(
                    result,
                    Err(InterpreterError::InstructionLimitExceeded { count, limit: bound })
                        if count == limit + 1 && bound == limit
                ));
            } else {
                assert_eq!(result.unwrap().try_as_i64(), Some(100));
                // Interpreting the caller and compiling each getter instead
                // would return twice, not once.
                let native = cfg!(all(
                    any(target_arch = "aarch64", target_arch = "x86_64"),
                    any(target_os = "linux", target_os = "macos", target_os = "freebsd", target_os = "windows")
                )) && jit_policy == JitPolicy::AllowNative;
                assert_eq!(exits(&vm).returned, u64::from(native));
                assert_eq!(exits(&vm).deoptimized, 0);
            }
        }
    }
}

#[test]
fn four_direct_edges_fit_five_live_frames() {
    for policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
        let mut vm = machine(policy, 5);
        exact_fit(&mut vm, 1, policy);
        exact_fit(&mut vm, 1, policy);
    }
}

#[cfg(all(
    any(target_arch = "aarch64", target_arch = "x86_64"),
    any(target_os = "linux", target_os = "macos", target_os = "freebsd", target_os = "windows")
))]
#[test]
fn bottom_up_compilation_cannot_hide_a_fifth_native_edge() {
    let module = chain();
    let mut cache = JitCache::new(&module, module.functions.len());
    for id in (1..=LEAF).rev() {
        let entry = cache.get_or_compile(&module, FunctionId(id)).unwrap();
        assert!(!entry.has_deopt_ops(), "f{id}");
    }
    assert!(cache.get_or_compile(&module, FunctionId(0)).is_none());
    assert!(cache.get_or_compile(&module, FunctionId(1)).is_some());
}

#[test]
fn standalone_getter_evidence_must_match_the_module_and_root_route() {
    use verum_vbc::jit::verify::{
        CalleeResolution, ScalarSlotKind, verify_scalar_region, verify_scalar_region_with_callees,
    };

    let m = chain();
    let caller = FunctionId(LEAF - 1);
    let resolve = |bits, kind| {
        verify_scalar_region_with_callees(&m, caller, &m.typed_facts, false, &mut |callee| {
            assert_eq!(callee, FunctionId(LEAF));
            CalleeResolution::ConstGetter { bits, kind }
        })
    };
    assert!(resolve(100, ScalarSlotKind::Int).is_ok());
    assert!(resolve(101, ScalarSlotKind::Int).is_err());
    assert!(resolve(100, ScalarSlotKind::Bool).is_err());

    let mut intercepted = (*m).clone();
    let name = intercepted.intern_string("foreign.Text.new");
    intercepted.functions[LEAF as usize].name = name;
    intercepted.typed_facts = TypedExecutionFacts::derive_for_module(&intercepted);
    assert!(verify_scalar_region(&intercepted, FunctionId(LEAF), &intercepted.typed_facts).is_err());
    let result = verify_scalar_region_with_callees(
        &intercepted,
        caller,
        &intercepted.typed_facts,
        false,
        &mut |_| CalleeResolution::ConstGetter { bits: 100, kind: ScalarSlotKind::Int },
    );
    assert!(result.is_err());
}

#[test]
fn a_folded_getter_keeps_the_guest_frame_under_metering() {
    for policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
        let mut vm = machine(policy, 1);
        vm.state.config.max_instructions = 1024;
        overflow(&mut vm, LEAF - 1, 1);
    }
}

#[test]
fn a_folded_getter_needs_the_same_direct_route_and_verified_prefix() {
    use verum_vbc::jit::verify::verify_scalar_region;

    let ordinary = chain();
    let caller = FunctionId(LEAF - 1);
    assert!(verify_scalar_region(&ordinary, caller, &ordinary.typed_facts).is_ok());
    let mut short = JitCache::new(&ordinary, LEAF as usize);
    assert!(short.get_or_compile(&ordinary, caller).is_none());
    for name in [
        "verum_get_runtime_async_worker_threads",
        "Heap.into_raw",
        "core.io.stdio.println_empty",
    ] {
        let mut m = (*ordinary).clone();
        let name = m.intern_string(name);
        m.functions[LEAF as usize].name = name;
        m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
        assert!(verify_scalar_region(&m, caller, &m.typed_facts).is_err());
        let m = Arc::new(m);
        let mut cache = JitCache::new(&m, m.functions.len());
        assert!(cache.get_or_compile(&m, caller).is_none());
    }
}

#[test]
fn a_folded_osr_getter_needs_one_guest_frame_and_the_verified_prefix() {
    use verum_vbc::bytecode::encode_instructions_with_fixup;
    use verum_vbc::instruction::CompareOp;
    use verum_vbc::jit::verify::{
        CalleeResolution, ScalarSlotKind, verify_osr_loop_regions_with_callees,
    };

    // NewList excludes the whole caller. There is one path to its backedge,
    // through the getter, so no other native edge can hide a refused Call.
    let body = [
        I::NewList {
            dst: Reg(2),
            capacity_hint: 0,
        },
        I::LoadI {
            dst: Reg(0),
            value: 0,
        },
        I::LoadI {
            dst: Reg(1),
            value: 4,
        },
        I::JmpCmp {
            op: CompareOp::Ge,
            a: Reg(0),
            b: Reg(1),
            offset: 3,
        },
        I::Call {
            dst: Reg(0),
            func_id: 1,
            args: RegRange::default(),
        },
        I::Jmp { offset: -2 },
        I::Ret { value: Reg(0) },
    ];
    let getter = [
        I::LoadI {
            dst: Reg(0),
            value: 100,
        },
        I::Ret { value: Reg(0) },
    ];
    let mut m = VbcModule::new("loop_stack".into());
    for (name, code) in [("outer", body.as_slice()), ("inner", getter.as_slice())] {
        let mut f = FunctionDescriptor::new(m.intern_string(name));
        f.id = FunctionId(m.functions.len() as u32);
        f.return_type = TypeRef::Concrete(TypeId::INT);
        f.register_count = 3;
        f.bytecode_offset = m.bytecode.len() as u32;
        f.bytecode_length = encode_instructions_with_fixup(code, &mut m.bytecode) as u32;
        m.add_function(f);
    }
    m.header.function_table_count = 2;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let m = Arc::new(m);
    let root = FunctionId(0);
    let resolve = |bits| {
        verify_osr_loop_regions_with_callees(&m, root, &m.typed_facts, &mut |callee| {
            assert_eq!(callee, FunctionId(1));
            CalleeResolution::ConstGetter {
                bits,
                kind: ScalarSlotKind::Int,
            }
        })
    };
    let loops = resolve(100);
    assert_eq!(loops.len(), 1);
    assert!(!loops[0].region.has_calls);
    assert!(resolve(101).is_empty());
    let head = loops[0].entry_pc;
    let mut short = JitCache::new(&m, 1);
    assert!(short.get_or_compile(&m, root).is_none());
    assert!(short.get_or_compile_osr_loop(&m, root, head).is_none());
    for jit_policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
        for max_instructions in [0, 128] {
            for limit in [1, 2] {
                let mut vm = InterpreterImage::from_linked(m.clone())
                    .unwrap()
                    .instantiate(InterpreterConfig {
                        jit_policy,
                        max_instructions,
                        max_stack_depth: limit,
                        timeout_ms: 0,
                        count_instructions: false,
                        ..Default::default()
                    })
                    .unwrap();
                if limit == 1 {
                    overflow(&mut vm, 0, limit);
                } else {
                    let result = vm.execute_function(root).unwrap();
                    assert_eq!(result.try_as_i64(), Some(100));
                    if jit_policy == JitPolicy::AllowNative
                        && verum_vbc::jit::host_supports_native_jit()
                    {
                        assert_eq!(exits(&vm).returned, 1);
                    }
                }
            }
        }
    }
}

#[test]
fn discarded_getter_cannot_hide_an_unrepresentable_float_literal() {
    use verum_vbc::bytecode::encode_instructions_with_fixup;
    use verum_vbc::instruction::CompareOp;
    use verum_vbc::jit::verify::{verify_osr_loop_regions, verify_scalar_region};
    use verum_vbc::module::Constant;

    for operation in ["LoadF", "LoadConst"] {
        for (bits, exact) in [
            (0x7ff8_0000_0000_0042, true),
            (0x7ff9_0000_0000_0042, false),
        ] {
            let mut m = VbcModule::new("literal".into());
            let value = f64::from_bits(bits);
            let dst = Reg(0);
            let load = if operation == "LoadF" {
                I::LoadF { dst, value }
            } else {
                let const_id = m.add_constant(Constant::Float(value)).0;
                m.header.constant_pool_count = 1;
                I::LoadK { dst, const_id }
            };
            let getter = [load.clone(), I::Ret { value: dst }];
            let caller = [
                I::Call {
                    dst,
                    func_id: 0,
                    args: RegRange::default(),
                },
                I::LoadF { dst, value: 1.0 },
                I::Ret { value: dst },
            ];
            let loop_body = [
                I::LoadI {
                    dst: Reg(1),
                    value: 0,
                },
                I::LoadI {
                    dst: Reg(2),
                    value: 1,
                },
                I::JmpCmp {
                    op: CompareOp::Ge,
                    a: Reg(1),
                    b: Reg(2),
                    offset: 4,
                },
                load,
                I::UnaryI {
                    op: UnaryIntOp::Inc,
                    dst: Reg(1),
                    src: Reg(1),
                },
                I::Jmp { offset: -3 },
                I::LoadF { dst, value: 1.0 },
                I::Ret { value: dst },
            ];
            for (name, code) in [
                ("getter", getter.as_slice()),
                ("caller", caller.as_slice()),
                ("loop_body", loop_body.as_slice()),
            ] {
                let mut f = FunctionDescriptor::new(m.intern_string(name));
                f.id = FunctionId(m.functions.len() as u32);
                f.return_type = TypeRef::Concrete(TypeId::FLOAT);
                f.register_count = 3;
                f.bytecode_offset = m.bytecode.len() as u32;
                f.bytecode_length = encode_instructions_with_fixup(code, &mut m.bytecode) as u32;
                m.add_function(f);
            }
            m.header.function_table_count = 3;
            m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
            for id in [FunctionId(0), FunctionId(1)] {
                assert_eq!(verify_scalar_region(&m, id, &m.typed_facts).is_ok(), exact);
            }
            assert_eq!(
                verify_osr_loop_regions(&m, FunctionId(2), &m.typed_facts).len(),
                usize::from(exact)
            );
            let module = Arc::new(m);
            for jit_policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
                for id in [FunctionId(1), FunctionId(2)] {
                    let mut vm = InterpreterImage::from_linked(module.clone())
                        .unwrap()
                        .instantiate(InterpreterConfig {
                            jit_policy,
                            timeout_ms: 0,
                            max_instructions: 64,
                            count_instructions: false,
                            ..Default::default()
                        })
                        .unwrap();
                    let result = vm.execute_function(id);
                    if exact {
                        assert_eq!(result.unwrap().try_as_f64(), Some(1.0));
                    } else {
                        assert_eq!(vm.state.global_instruction_count, if id.0 == 1 { 2 } else { 4 });
                        assert!(
                            matches!(result, Err(InterpreterError::UnsupportedRuntimeOperation { operation: actual, .. }) if actual.as_str() == operation)
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn metered_decline_must_not_hide_an_unmetered_native_caller() {
    if !verum_vbc::jit::host_supports_native_jit() {
        return;
    }
    let policy = JitPolicy::AllowNative;
    // f3 calls f4, which folds f5. Metering must keep f3's call in Tier 0.
    // Merely seeing one native return cannot distinguish f4 alone from
    // the complete linked caller, so compare with the child-only arena.
    let bytes = |vm: &Interpreter| vm.state.baseline_jit().unwrap().arena_code_bytes();
    let mut child = machine(policy, 3);
    exact_fit(&mut child, LEAF - 1, policy);
    let mut vm = machine(policy, 3);
    for _ in 0..2 {
        vm.state.config.max_instructions = 1024;
        for _ in 0..2 {
            let answer = vm.execute_function(FunctionId(LEAF - 2)).unwrap();
            assert_eq!(answer.try_as_i64(), Some(102));
            assert!(vm.state.baseline_jit().unwrap().may_have_osr_at(
                &vm.state.module,
                FunctionId(LEAF - 2),
                0
            ));
        }
        vm.state.config.max_instructions = 0;
        exact_fit(&mut vm, LEAF - 2, policy);
        assert!(bytes(&vm) > bytes(&child));
    }
}
