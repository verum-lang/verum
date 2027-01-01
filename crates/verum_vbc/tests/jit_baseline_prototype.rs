//! Verification, deopt-continuity, fail-closed negative controls, and
//! Tier-0 vs Verum-owned AArch64 baseline JIT prototype measurements (T6607).
//!
//! Zero external compiler/JIT dependencies (no Cranelift, no LLVM).

use std::sync::Arc;
use std::time::Instant;
use verum_common::List;
use verum_vbc::bytecode::encode_instruction;
use verum_vbc::instruction::{BinaryIntOp, BitwiseOp, CompareOp, Instruction as I, Reg, UnaryIntOp};
use verum_vbc::interpreter::InterpreterError;
use verum_vbc::jit::verify::JitRejectReason;
use verum_vbc::jit::{
    CompiledScalarRegion, JitCompileError, JitExecutionOutcome, JitPolicy, NativeExit,
    execute_or_fallback, execute_tier0_with_args, resume_in_tier0,
};
use verum_vbc::module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule};
use verum_vbc::typed_facts::{
    FunctionExecutionFact, OwnershipFact, TypedExecutionFacts, TypedFactsError, ValueRep,
};

fn patch_branch(bc: &mut [u8], pos: usize, end: usize, instr: &I) {
    let mut patched = Vec::new();
    encode_instruction(instr, &mut patched);
    assert_eq!(
        patched.len(),
        end - pos,
        "branch patch width changed from {} to {}",
        end - pos,
        patched.len()
    );
    bc[pos..end].copy_from_slice(&patched);
}

/// Build the exact `sum_divisors(limit)` nested scalar kernel:
/// ```verum
/// fn sum_divisors(limit: Int) -> Int {
///     let mut total = 0;
///     let mut n = 1;
///     while n <= limit {
///         let mut d = 1;
///         while d * d <= n {
///             if n % d == 0 {
///                 total += 1;
///                 if d * d != n { total += 1; }
///             }
///             d += 1;
///         }
///         n += 1;
///     }
///     total
/// }
/// ```
/// Uses r0=limit, r1=total, r2=n, r3=d, r4=d*d, r5=rem, r6=zero.
fn build_sum_divisors_module() -> (Arc<VbcModule>, FunctionId, TypedExecutionFacts) {
    let mut module = VbcModule::new("jit_divisors".to_string());
    let mut bc: Vec<u8> = Vec::new();

    encode_instruction(&I::LoadSmallI { dst: Reg(1), value: 0 }, &mut bc); // total = 0
    encode_instruction(&I::LoadSmallI { dst: Reg(2), value: 1 }, &mut bc); // n = 1
    encode_instruction(&I::LoadSmallI { dst: Reg(6), value: 0 }, &mut bc); // zero = 0

    // outer_loop: if n > limit -> outer_exit
    let outer_loop = bc.len();
    let outer_cmp_pos = bc.len();
    encode_instruction(
        &I::JmpCmp { op: CompareOp::Gt, a: Reg(2), b: Reg(0), offset: 30 },
        &mut bc,
    );
    let outer_cmp_end = bc.len();

    encode_instruction(&I::LoadSmallI { dst: Reg(3), value: 1 }, &mut bc); // d = 1

    // inner_loop: r4 = d * d; if r4 > n -> inner_exit
    let inner_loop = bc.len();
    encode_instruction(
        &I::BinaryI { op: BinaryIntOp::Mul, dst: Reg(4), a: Reg(3), b: Reg(3) },
        &mut bc,
    );
    let inner_cmp_pos = bc.len();
    encode_instruction(
        &I::JmpCmp { op: CompareOp::Gt, a: Reg(4), b: Reg(2), offset: 30 },
        &mut bc,
    );
    let inner_cmp_end = bc.len();

    // r5 = n % d; if r5 != 0 -> skip_add
    encode_instruction(
        &I::BinaryI { op: BinaryIntOp::Mod, dst: Reg(5), a: Reg(2), b: Reg(3) },
        &mut bc,
    );
    let skip_add_pos = bc.len();
    encode_instruction(
        &I::JmpCmp { op: CompareOp::Ne, a: Reg(5), b: Reg(6), offset: 30 },
        &mut bc,
    );
    let skip_add_end = bc.len();

    encode_instruction(&I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(1), src: Reg(1) }, &mut bc);
    // if r4 == n -> skip_second
    let skip_second_pos = bc.len();
    encode_instruction(
        &I::JmpCmp { op: CompareOp::Eq, a: Reg(4), b: Reg(2), offset: 30 },
        &mut bc,
    );
    let skip_second_end = bc.len();
    encode_instruction(&I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(1), src: Reg(1) }, &mut bc);

    let skip_second_target = bc.len();
    let skip_add_target = bc.len();
    encode_instruction(&I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(3), src: Reg(3) }, &mut bc);

    // jump back to inner_loop
    let inner_back_pos = bc.len();
    encode_instruction(&I::Jmp { offset: -30 }, &mut bc);
    let inner_back_end = bc.len();

    let inner_exit = bc.len();
    encode_instruction(&I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(2), src: Reg(2) }, &mut bc);

    // jump back to outer_loop
    let outer_back_pos = bc.len();
    encode_instruction(&I::Jmp { offset: -30 }, &mut bc);
    let outer_back_end = bc.len();

    let outer_exit = bc.len();
    encode_instruction(&I::Ret { value: Reg(1) }, &mut bc);

    // Patch all relative offsets (offsets are relative to instruction end PC).
    patch_branch(
        &mut bc,
        outer_cmp_pos,
        outer_cmp_end,
        &I::JmpCmp {
            op: CompareOp::Gt,
            a: Reg(2),
            b: Reg(0),
            offset: (outer_exit as i32) - (outer_cmp_end as i32),
        },
    );
    patch_branch(
        &mut bc,
        inner_cmp_pos,
        inner_cmp_end,
        &I::JmpCmp {
            op: CompareOp::Gt,
            a: Reg(4),
            b: Reg(2),
            offset: (inner_exit as i32) - (inner_cmp_end as i32),
        },
    );
    patch_branch(
        &mut bc,
        skip_add_pos,
        skip_add_end,
        &I::JmpCmp {
            op: CompareOp::Ne,
            a: Reg(5),
            b: Reg(6),
            offset: (skip_add_target as i32) - (skip_add_end as i32),
        },
    );
    patch_branch(
        &mut bc,
        skip_second_pos,
        skip_second_end,
        &I::JmpCmp {
            op: CompareOp::Eq,
            a: Reg(4),
            b: Reg(2),
            offset: (skip_second_target as i32) - (skip_second_end as i32),
        },
    );
    patch_branch(
        &mut bc,
        inner_back_pos,
        inner_back_end,
        &I::Jmp {
            offset: (inner_loop as i32) - (inner_back_end as i32),
        },
    );
    patch_branch(
        &mut bc,
        outer_back_pos,
        outer_back_end,
        &I::Jmp {
            offset: (outer_loop as i32) - (outer_back_end as i32),
        },
    );

    let bc_len = bc.len() as u32;
    module.bytecode = bc;
    let name = module.intern_string("sum_divisors");
    let fid = module.add_function(FunctionDescriptor {
        id: FunctionId(0),
        name,
        params: vec![ParamDescriptor::default()].into(),
        register_count: 7,
        bytecode_offset: 0,
        bytecode_length: bc_len,
        ..Default::default()
    });
    let digest = TypedExecutionFacts::function_bytecode_digest(&module, fid).unwrap();
    let mut facts = TypedExecutionFacts::new();
    facts
        .insert(FunctionExecutionFact {
            function_id: fid,
            param_reps: List::from(vec![ValueRep::UnboxedI64]),
            param_ownership: List::from(vec![OwnershipFact::UniqueOwned]),
            return_rep: ValueRep::UnboxedI64,
            return_ownership: OwnershipFact::UniqueOwned,
            pure_no_alloc: true,
            may_throw: false,
            bytecode_digest: digest,
        })
        .unwrap();
    (Arc::new(module), fid, facts)
}

fn ref_sum_divisors(limit: i64) -> i64 {
    let mut total = 0i64;
    for n in 1..=limit {
        let mut d = 1i64;
        while d * d <= n {
            if n % d == 0 {
                total += 1;
                if d * d != n {
                    total += 1;
                }
            }
            d += 1;
        }
    }
    total
}

#[test]
fn divisors_kernel_exact_parity_pc_map_and_timing_comparison() {
    let (module, fid, facts) = build_sum_divisors_module();
    let limit = 2000i64;
    let expected = ref_sum_divisors(limit);

    let t0_start = Instant::now();
    let tier0_val = execute_tier0_with_args(Arc::clone(&module), fid, &[limit])
        .unwrap()
        .try_as_i64()
        .unwrap();
    let tier0_ns = t0_start.elapsed().as_nanos();
    assert_eq!(tier0_val, expected);

    #[cfg(all(
    any(target_arch = "aarch64", target_arch = "x86_64"),
    any(target_os = "macos", target_os = "linux", target_os = "freebsd", target_os = "windows")
))]
    {
        let compiled =
            CompiledScalarRegion::compile(JitPolicy::AllowNative, &module, fid, &facts).unwrap();
        assert!(!compiled.pc_map().is_empty());
        // Verify strictly increasing VBC PCs and non-decreasing native offsets.
        for pair in compiled.pc_map().windows(2) {
            assert!(pair[0].vbc_pc < pair[1].vbc_pc);
            assert!(pair[0].native_offset <= pair[1].native_offset);
        }

        let jit_start = Instant::now();
        let exit = compiled.execute(&[limit], 10_000_000).unwrap();
        let jit_ns = jit_start.elapsed().as_nanos();
        match exit {
            NativeExit::Returned {
                value,
                remaining_fuel,
            } => {
                assert_eq!(value, expected);
                assert!(remaining_fuel < 10_000_000);
            }
            other => panic!("expected NormalReturn, got {other:?}"),
        }
        eprintln!(
            "[T6607 sum_divisors({limit})] expected={expected} compile={}us code={}B mapped={}B tier0={}us jit={}us speedup={:.2}x",
            compiled.compile_ns() / 1000,
            compiled.code_bytes(),
            compiled.mapped_bytes(),
            tier0_ns / 1000,
            jit_ns / 1000,
            tier0_ns as f64 / jit_ns.max(1) as f64,
        );
    }
}

#[test]
fn fuel_exhaustion_deopts_at_exact_pc_and_resumes_losslessly_in_tier0() {
    #[cfg(all(
    any(target_arch = "aarch64", target_arch = "x86_64"),
    any(target_os = "macos", target_os = "linux", target_os = "freebsd", target_os = "windows")
))]
    {
        let (module, fid, facts) = build_sum_divisors_module();
        let limit = 400i64;
        let expected = ref_sum_divisors(limit);
        let compiled =
            CompiledScalarRegion::compile(JitPolicy::AllowNative, &module, fid, &facts).unwrap();

        // Give intentionally tiny fuel so the loop must deopt mid-execution.
        let exit = compiled.execute(&[limit], 500).unwrap();
        let NativeExit::FuelExhausted { vbc_pc, regs } = exit else {
            panic!("expected FuelExhausted with fuel=500, got {exit:?}");
        };
        assert!(
            compiled.pc_map().iter().any(|entry| entry.vbc_pc == vbc_pc),
            "deopt vbc_pc={vbc_pc} must land on a verified PC-map boundary"
        );

        // Resume exact (vbc_pc, regs) in Tier-0 interpreter -> must compute exact full answer!
        let resumed = resume_in_tier0(Arc::clone(&module), fid, vbc_pc, regs.as_slice())
            .unwrap()
            .try_as_i64()
            .unwrap();
        assert_eq!(resumed, expected);
    }
}

/// A fused Cmp writes the branch condition before either arm. An arm
/// reading that same VBC register cannot use its pre-comparison value.
#[test]
fn diamond_arm_uses_the_new_comparison_not_the_previous_boolean() {
    use verum_vbc::bytecode::encode_instructions_with_fixup;
    let mut m = VbcModule::new("diamond_condition".into());
    let mut f = FunctionDescriptor::new(m.intern_string("branch_value"));
    f.id = FunctionId(0);
    f.params
        .extend([ParamDescriptor::default(), ParamDescriptor::default()]);
    f.register_count = 4;
    let body = [
        I::LoadFalse { dst: Reg(2) },
        I::CmpI {
            op: CompareOp::Lt,
            dst: Reg(2),
            a: Reg(0),
            b: Reg(1),
        },
        I::JmpNot {
            cond: Reg(2),
            offset: 3,
        },
        I::CvtBI {
            dst: Reg(3),
            src: Reg(2),
        },
        I::Jmp { offset: 2 },
        I::LoadI {
            dst: Reg(3),
            value: 42,
        },
        I::Ret { value: Reg(3) },
    ];
    f.bytecode_length = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
    let id = m.add_function(f);
    m.header.function_table_count = 1;
    let mut facts = TypedExecutionFacts::new();
    facts
        .insert(FunctionExecutionFact {
            function_id: id,
            param_reps: List::from_iter([ValueRep::UnboxedI64; 2]),
            param_ownership: List::from_iter([OwnershipFact::UniqueOwned; 2]),
            return_rep: ValueRep::UnboxedI64,
            return_ownership: OwnershipFact::UniqueOwned,
            pure_no_alloc: true,
            may_throw: false,
            bytecode_digest: TypedExecutionFacts::function_bytecode_digest(&m, id).unwrap(),
        })
        .unwrap();
    let m = Arc::new(m);
    let native = verum_vbc::jit::host_supports_native_jit()
        .then(|| CompiledScalarRegion::compile(JitPolicy::AllowNative, &m, id, &facts).unwrap());
    for (args, expected) in [([1, 2], 1), ([2, 1], 42), ([2, 2], 42)] {
        let reference = execute_tier0_with_args(Arc::clone(&m), id, &args).unwrap();
        assert_eq!(reference.try_as_i64(), Some(expected));
        if let Some(code) = &native {
            assert_eq!(
                code.execute(&args, 100).unwrap(),
                NativeExit::Returned {
                    value: expected,
                    remaining_fuel: 100
                }
            );
        }
    }
}

#[test]
fn division_by_zero_deopts_at_exact_pc_matching_tier0_error() {
    let mut module = VbcModule::new("jit_divzero".to_string());
    let mut bc = Vec::new();
    let div_pc = bc.len() as u32;
    encode_instruction(
        &I::BinaryI {
            op: BinaryIntOp::Div,
            dst: Reg(2),
            a: Reg(0),
            b: Reg(1),
        },
        &mut bc,
    );
    encode_instruction(
        &I::BinaryI {
            op: BinaryIntOp::Mod,
            dst: Reg(3),
            a: Reg(0),
            b: Reg(1),
        },
        &mut bc,
    );
    encode_instruction(
        &I::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(4),
            a: Reg(2),
            b: Reg(3),
        },
        &mut bc,
    );
    encode_instruction(&I::Ret { value: Reg(4) }, &mut bc);
    let bc_len = bc.len() as u32;
    module.bytecode = bc;
    let name = module.intern_string("div_and_mod");
    let fid = module.add_function(FunctionDescriptor {
        id: FunctionId(0),
        name,
        params: vec![ParamDescriptor::default(), ParamDescriptor::default()].into(),
        register_count: 5,
        bytecode_offset: 0,
        bytecode_length: bc_len,
        ..Default::default()
    });
    let digest = TypedExecutionFacts::function_bytecode_digest(&module, fid).unwrap();
    let mut facts = TypedExecutionFacts::new();
    facts
        .insert(FunctionExecutionFact {
            function_id: fid,
            param_reps: List::from(vec![ValueRep::UnboxedI64, ValueRep::UnboxedI64]),
            param_ownership: List::from(vec![
                OwnershipFact::UniqueOwned,
                OwnershipFact::UniqueOwned,
            ]),
            return_rep: ValueRep::UnboxedI64,
            return_ownership: OwnershipFact::UniqueOwned,
            pure_no_alloc: true,
            may_throw: true,
            bytecode_digest: digest,
        })
        .unwrap();
    let module = Arc::new(module);

    // Tier-0 confirms DivisionByZero for b=0 and exact value for b=7.
    assert_eq!(
        execute_tier0_with_args(Arc::clone(&module), fid, &[100, 7])
            .unwrap()
            .try_as_i64(),
        Some(100 / 7 + 100 % 7)
    );
    assert!(matches!(
        execute_tier0_with_args(Arc::clone(&module), fid, &[100, 0]),
        Err(InterpreterError::DivisionByZero)
    ));

    #[cfg(all(
    any(target_arch = "aarch64", target_arch = "x86_64"),
    any(target_os = "macos", target_os = "linux", target_os = "freebsd", target_os = "windows")
))]
    {
        let compiled =
            CompiledScalarRegion::compile(JitPolicy::AllowNative, &module, fid, &facts).unwrap();
        assert_eq!(
            compiled.execute(&[100, 7], 100).unwrap(),
            NativeExit::Returned {
                value: 100 / 7 + 100 % 7,
                remaining_fuel: 100
            }
        );
        match compiled.execute(&[100, 0], 100).unwrap() {
            NativeExit::DivisionByZero { vbc_pc, .. } => assert_eq!(vbc_pc, div_pc),
            other => panic!("expected DivisionByZero at pc={div_pc}, got {other:?}"),
        }
    }
}

#[test]
fn scalar_bitwise_unary_and_compare_ops_match_tier0() {
    let mut module = VbcModule::new("jit_ops".to_string());
    let mut bc = Vec::new();
    // r0 = a, r1 = b
    encode_instruction(&I::UnaryI { op: UnaryIntOp::Neg, dst: Reg(2), src: Reg(0) }, &mut bc);
    encode_instruction(&I::UnaryI { op: UnaryIntOp::Abs, dst: Reg(2), src: Reg(2) }, &mut bc);
    encode_instruction(&I::Bitwise { op: BitwiseOp::Xor, dst: Reg(3), a: Reg(2), b: Reg(1) }, &mut bc);
    encode_instruction(&I::LoadSmallI { dst: Reg(4), value: 3 }, &mut bc);
    encode_instruction(&I::Bitwise { op: BitwiseOp::Shl, dst: Reg(3), a: Reg(3), b: Reg(4) }, &mut bc);
    encode_instruction(&I::Bitwise { op: BitwiseOp::Shr, dst: Reg(3), a: Reg(3), b: Reg(4) }, &mut bc);
    encode_instruction(&I::Bitwise { op: BitwiseOp::And, dst: Reg(5), a: Reg(3), b: Reg(1) }, &mut bc);
    encode_instruction(&I::Bitwise { op: BitwiseOp::Or, dst: Reg(5), a: Reg(5), b: Reg(2) }, &mut bc);
    encode_instruction(&I::CmpI { op: CompareOp::Lt, dst: Reg(6), a: Reg(0), b: Reg(1) }, &mut bc);
    encode_instruction(&I::CvtBI { dst: Reg(7), src: Reg(6) }, &mut bc);
    encode_instruction(&I::BinaryI { op: BinaryIntOp::Add, dst: Reg(5), a: Reg(5), b: Reg(7) }, &mut bc);
    encode_instruction(&I::UnaryI { op: UnaryIntOp::Dec, dst: Reg(5), src: Reg(5) }, &mut bc);
    encode_instruction(&I::Ret { value: Reg(5) }, &mut bc);

    let bc_len = bc.len() as u32;
    module.bytecode = bc;
    let name = module.intern_string("mix");
    let fid = module.add_function(FunctionDescriptor {
        id: FunctionId(0),
        name,
        params: vec![ParamDescriptor::default(), ParamDescriptor::default()].into(),
        register_count: 8,
        bytecode_offset: 0,
        bytecode_length: bc_len,
        ..Default::default()
    });
    let digest = TypedExecutionFacts::function_bytecode_digest(&module, fid).unwrap();
    let mut facts = TypedExecutionFacts::new();
    facts
        .insert(FunctionExecutionFact {
            function_id: fid,
            param_reps: List::from(vec![ValueRep::UnboxedI64, ValueRep::UnboxedI64]),
            param_ownership: List::from(vec![
                OwnershipFact::UniqueOwned,
                OwnershipFact::UniqueOwned,
            ]),
            return_rep: ValueRep::UnboxedI64,
            return_ownership: OwnershipFact::UniqueOwned,
            pure_no_alloc: true,
            may_throw: false,
            bytecode_digest: digest,
        })
        .unwrap();
    let module = Arc::new(module);

    #[cfg(all(
    any(target_arch = "aarch64", target_arch = "x86_64"),
    any(target_os = "macos", target_os = "linux", target_os = "freebsd", target_os = "windows")
))]
    {
        let compiled =
            CompiledScalarRegion::compile(JitPolicy::AllowNative, &module, fid, &facts).unwrap();
        for (a, b) in [(0, 0), (-17, 42), (1000, -55), (123456, 654321), (-999, -1)] {
            let t0 = execute_tier0_with_args(Arc::clone(&module), fid, &[a, b])
                .unwrap()
                .try_as_i64()
                .unwrap();
            let NativeExit::Returned { value, .. } = compiled.execute(&[a, b], 100).unwrap() else {
                panic!("expected normal return for ({a}, {b})");
            };
            assert_eq!(value, t0, "mismatch for ({a}, {b})");
        }
    }
}

#[test]
fn default_policy_is_disabled_and_unverified_regions_fail_closed_to_portable_fallback() {
    assert_eq!(JitPolicy::default(), JitPolicy::Disabled);
    let (module, fid, facts) = build_sum_divisors_module();

    // 1. Default policy refuses native compilation and executes via portable Tier-0 fallback.
    assert_eq!(
        CompiledScalarRegion::compile(JitPolicy::default(), &module, fid, &facts).err(),
        Some(JitCompileError::PolicyDisabled)
    );
    let fallback =
        execute_or_fallback(JitPolicy::default(), Arc::clone(&module), fid, &facts, &[25], 1000)
            .unwrap();
    match fallback {
        JitExecutionOutcome::PortableFallback { value, reason } => {
            assert_eq!(value.try_as_i64(), Some(ref_sum_divisors(25)));
            assert!(reason.contains("Disabled"), "{reason}");
        }
        other => panic!("expected PortableFallback when disabled, got {other:?}"),
    }

    // 2. Tampered bytecode digest fails closed.
    let mut bad_facts = TypedExecutionFacts::new();
    let mut bad_entry = facts.get(fid).unwrap().clone();
    bad_entry.bytecode_digest[0] ^= 0xFF;
    bad_facts.insert(bad_entry).unwrap();
    assert!(matches!(
        CompiledScalarRegion::compile(JitPolicy::AllowNative, &module, fid, &bad_facts),
        Err(JitCompileError::Rejected(JitRejectReason::InvalidTypedFacts(
            TypedFactsError::BytecodeDigestMismatch(_)
        )))
    ));

    // 3. Non-pure_no_alloc function fails closed.
    let mut impure_facts = TypedExecutionFacts::new();
    let mut impure = facts.get(fid).unwrap().clone();
    impure.pure_no_alloc = false;
    impure_facts.insert(impure).unwrap();
    assert!(matches!(
        CompiledScalarRegion::compile(JitPolicy::AllowNative, &module, fid, &impure_facts),
        Err(JitCompileError::Rejected(JitRejectReason::NotPureNoAlloc(_)))
    ));

    // 4. Function containing heap allocation opcode (`New`) fails closed cleanly.
    let mut alloc_mod = VbcModule::new("jit_alloc".to_string());
    let mut bc = Vec::new();
    encode_instruction(
        &I::New {
            dst: Reg(0),
            type_id: 100,
            field_count: 1,
        },
        &mut bc,
    );
    encode_instruction(&I::Ret { value: Reg(0) }, &mut bc);
    let len = bc.len() as u32;
    alloc_mod.bytecode = bc;
    let name = alloc_mod.intern_string("alloc_fn");
    let afid = alloc_mod.add_function(FunctionDescriptor {
        id: FunctionId(0),
        name,
        params: Default::default(),
        register_count: 1,
        bytecode_offset: 0,
        bytecode_length: len,
        ..Default::default()
    });
    let adigest = TypedExecutionFacts::function_bytecode_digest(&alloc_mod, afid).unwrap();
    let mut afacts = TypedExecutionFacts::new();
    afacts
        .insert(FunctionExecutionFact {
            function_id: afid,
            param_reps: List::new(),
            param_ownership: List::new(),
            return_rep: ValueRep::UnboxedI64,
            return_ownership: OwnershipFact::UniqueOwned,
            pure_no_alloc: true,
            may_throw: false,
            bytecode_digest: adigest,
        })
        .unwrap();
    assert!(matches!(
        CompiledScalarRegion::compile(JitPolicy::AllowNative, &alloc_mod, afid, &afacts),
        Err(JitCompileError::Rejected(
            JitRejectReason::UnsupportedInstruction { .. }
        ))
    ));
}

#[test]
fn oscillator_binary64_kernel_exact_parity_fuel_deopt_and_nan_compares() {
    use verum_vbc::instruction::{BinaryFloatOp, FloatToIntMode, UnaryFloatOp};
    use verum_vbc::jit::{native_result_to_value, resume_typed_in_tier0};

    // Euler-Cromer symplectic harmonic oscillator (exact 9-workload `oscillator` kernel!):
    //   x = 1.0, v = 0.0, dt = 0.001, k = 1.0
    //   for step in 0..steps:
    //     v = v - k * x * dt
    //     x = x + v * dt
    //   return x + v
    let mut module = VbcModule::new("jit_oscillator".to_string());
    let mut bc = Vec::new();
    // r0 = steps (Int)
    // r1 = i (Int = 0)
    // r2 = x (Float = 1.0)
    // r3 = v (Float = 0.0)
    // r4 = dt (Float = 0.001)
    // r5 = tmp (Float)
    // r6 = cond (Bool)
    encode_instruction(&I::LoadSmallI { dst: Reg(1), value: 0 }, &mut bc);
    encode_instruction(&I::LoadF { dst: Reg(2), value: 1.0 }, &mut bc);
    encode_instruction(&I::LoadF { dst: Reg(3), value: 0.0 }, &mut bc);
    encode_instruction(&I::LoadF { dst: Reg(4), value: 0.001 }, &mut bc);

    let loop_hdr = bc.len();
    encode_instruction(
        &I::CmpI { op: CompareOp::Lt, dst: Reg(6), a: Reg(1), b: Reg(0) },
        &mut bc,
    );
    let jmp_exit_pos = bc.len();
    encode_instruction(&I::JmpNot { cond: Reg(6), offset: 0 }, &mut bc);
    let jmp_exit_after = bc.len();

    // v = v - x * dt
    encode_instruction(&I::BinaryF { op: BinaryFloatOp::Mul, dst: Reg(5), a: Reg(2), b: Reg(4) }, &mut bc);
    encode_instruction(&I::BinaryF { op: BinaryFloatOp::Sub, dst: Reg(3), a: Reg(3), b: Reg(5) }, &mut bc);
    // x = x + v * dt
    encode_instruction(&I::BinaryF { op: BinaryFloatOp::Mul, dst: Reg(5), a: Reg(3), b: Reg(4) }, &mut bc);
    encode_instruction(&I::BinaryF { op: BinaryFloatOp::Add, dst: Reg(2), a: Reg(2), b: Reg(5) }, &mut bc);
    // i += 1
    encode_instruction(&I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(1), src: Reg(1) }, &mut bc);
    // Backedge to loop_hdr
    let back_pos = bc.len();
    encode_instruction(&I::Jmp { offset: -64 }, &mut bc);
    let back_after = bc.len();
    let back_rel = (loop_hdr as i32) - (back_after as i32);
    let mut back_fixed = Vec::new();
    encode_instruction(&I::Jmp { offset: back_rel }, &mut back_fixed);
    assert_eq!(back_fixed.len(), back_after - back_pos);
    bc[back_pos..back_after].copy_from_slice(&back_fixed);

    let exit_pos = bc.len();
    let exit_rel = (exit_pos as i32) - (jmp_exit_after as i32);
    let mut exit_fixed = Vec::new();
    encode_instruction(&I::JmpNot { cond: Reg(6), offset: exit_rel }, &mut exit_fixed);
    assert_eq!(exit_fixed.len(), jmp_exit_after - jmp_exit_pos);
    bc[jmp_exit_pos..jmp_exit_after].copy_from_slice(&exit_fixed);

    // Return x + v (exercise UnaryF::Abs + UnaryF::Neg + Sqrt on a checkable path too? Keep pure oscillator!)
    encode_instruction(&I::BinaryF { op: BinaryFloatOp::Add, dst: Reg(5), a: Reg(2), b: Reg(3) }, &mut bc);
    encode_instruction(&I::Ret { value: Reg(5) }, &mut bc);

    let bc_len = bc.len() as u32;
    module.bytecode = bc;
    let name = module.intern_string("euler_cromer");
    let fid = module.add_function(FunctionDescriptor {
        id: FunctionId(0),
        name,
        params: vec![ParamDescriptor::default()].into(),
        register_count: 7,
        bytecode_offset: 0,
        bytecode_length: bc_len,
        ..Default::default()
    });
    let digest = TypedExecutionFacts::function_bytecode_digest(&module, fid).unwrap();
    let mut facts = TypedExecutionFacts::new();
    facts
        .insert(FunctionExecutionFact {
            function_id: fid,
            param_reps: List::from(vec![ValueRep::UnboxedI64]),
            param_ownership: List::from(vec![OwnershipFact::UniqueOwned]),
            return_rep: ValueRep::UnboxedF64,
            return_ownership: OwnershipFact::UniqueOwned,
            pure_no_alloc: true,
            may_throw: false,
            bytecode_digest: digest,
        })
        .unwrap();
    let module = Arc::new(module);

    // Exact IEEE-754 reference calculation.
    let ref_osc = |steps: i64| -> f64 {
        let mut x = 1.0_f64;
        let mut v = 0.0_f64;
        let dt = 0.001_f64;
        for _ in 0..steps {
            v -= x * dt;
            x += v * dt;
        }
        x + v
    };

    let steps = 100_000i64;
    let expected = ref_osc(steps);
    let t0 = Instant::now();
    let tier0_val = execute_tier0_with_args(Arc::clone(&module), fid, &[steps])
        .unwrap()
        .as_f64();
    let tier0_ns = t0.elapsed().as_nanos();
    assert_eq!(tier0_val.to_bits(), expected.to_bits());

    #[cfg(all(
    any(target_arch = "aarch64", target_arch = "x86_64"),
    any(target_os = "macos", target_os = "linux", target_os = "freebsd", target_os = "windows")
))]
    {
        let compiled =
            CompiledScalarRegion::compile(JitPolicy::AllowNative, &module, fid, &facts).unwrap();
        let tj = Instant::now();
        let exit = compiled.execute(&[steps], 1_000_000).unwrap();
        let jit_ns = tj.elapsed().as_nanos();
        match exit {
            NativeExit::Returned { value, remaining_fuel } => {
                let got = native_result_to_value(value, ValueRep::UnboxedF64)
                    .unwrap()
                    .as_f64();
                assert_eq!(
                    got.to_bits(),
                    expected.to_bits(),
                    "AArch64 binary64 oscillator must be bit-identical to IEEE-754 reference"
                );
                assert_eq!(remaining_fuel, 1_000_000 - steps as u64);
                eprintln!(
                    "[T6607 oscillator({steps})] bits={:#018x} compile={}us code={}B tier0={}us jit={}us speedup={:.2}x",
                    got.to_bits(),
                    compiled.compile_ns() / 1_000,
                    compiled.code_bytes(),
                    tier0_ns / 1_000,
                    jit_ns / 1_000,
                    (tier0_ns as f64) / (jit_ns.max(1) as f64),
                );
            }
            other => panic!("expected Returned, got {other:?}"),
        }

        // Mid-loop fuel exhaustion at fuel=25_000 deopts at exact loop_hdr and resumes
        // losslessly in Tier-0 with exact IEEE-754 float bits preserved!
        let partial = compiled.execute(&[steps], 25_000).unwrap();
        match partial {
            NativeExit::FuelExhausted { vbc_pc, regs } => {
                assert_eq!(vbc_pc, loop_hdr as u32);
                let resumed = resume_typed_in_tier0(
                    Arc::clone(&module),
                    fid,
                    vbc_pc,
                    regs.as_slice(),
                    compiled.region().slot_kinds.as_slice(),
                )
                .unwrap()
                .as_f64();
                assert_eq!(
                    resumed.to_bits(),
                    expected.to_bits(),
                    "FP deopt + Tier-0 resumption must stay bit-exact"
                );
            }
            other => panic!("expected FuelExhausted, got {other:?}"),
        }

        // Exercise UnaryF (Neg, Abs, Sqrt), CvtIF, CvtFI (Trunc/Ceil), and IEEE-754 NaN CmpF!
        let mut fp_mod = VbcModule::new("jit_fp_ops".to_string());
        let mut fbc = Vec::new();
        // r0 = Int(9), r1 = CvtIF(r0)=9.0, r2 = Sqrt(r1)=3.0, r3 = Neg(r2)=-3.0,
        // r4 = Abs(r3)=3.0, r5 = LoadF(0.7), r6 = r4 + r5 = 3.7,
        // r7 = CvtFI(Trunc, 3.7)=3, r8 = CvtFI(Ceil, 3.7)=4,
        // r9 = LoadF(NaN), r10 = CmpF(Lt, r9, r4)=false, r11 = CmpF(Ne, r9, r4)=true
        // Return r7 * 100 + r8 * 10 + (if r10 { -1 } else { 0 }) + (if r11 { 1 } else { 0 }) = 341
        verum_vbc::bytecode::encode_instructions_with_fixup(
            &[
                I::CvtIF { dst: Reg(1), src: Reg(0) },
                I::UnaryF { op: UnaryFloatOp::Sqrt, dst: Reg(2), src: Reg(1) },
                I::UnaryF { op: UnaryFloatOp::Neg, dst: Reg(3), src: Reg(2) },
                I::UnaryF { op: UnaryFloatOp::Abs, dst: Reg(4), src: Reg(3) },
                I::LoadF { dst: Reg(5), value: 0.7 },
                I::BinaryF { op: BinaryFloatOp::Add, dst: Reg(6), a: Reg(4), b: Reg(5) },
                I::CvtFI { mode: FloatToIntMode::Trunc, dst: Reg(7), src: Reg(6) },
                I::CvtFI { mode: FloatToIntMode::Ceil, dst: Reg(8), src: Reg(6) },
                I::LoadF { dst: Reg(9), value: f64::NAN },
                I::CmpF { op: CompareOp::Lt, dst: Reg(10), a: Reg(9), b: Reg(4) },
                I::CmpF { op: CompareOp::Ne, dst: Reg(11), a: Reg(9), b: Reg(4) },
                I::LoadSmallI { dst: Reg(12), value: 100 },
                I::BinaryI { op: BinaryIntOp::Mul, dst: Reg(13), a: Reg(7), b: Reg(12) },
                I::LoadSmallI { dst: Reg(12), value: 10 },
                I::BinaryI { op: BinaryIntOp::Mul, dst: Reg(14), a: Reg(8), b: Reg(12) },
                I::BinaryI { op: BinaryIntOp::Add, dst: Reg(13), a: Reg(13), b: Reg(14) },
                I::JmpNot { cond: Reg(10), offset: 2 },
                I::UnaryI { op: UnaryIntOp::Dec, dst: Reg(13), src: Reg(13) },
                I::JmpNot { cond: Reg(11), offset: 2 },
                I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(13), src: Reg(13) },
                I::Ret { value: Reg(13) },
            ],
            &mut fbc,
        );
        let fbc_len = fbc.len() as u32;
        fp_mod.bytecode = fbc;
        let fname = fp_mod.intern_string("fp_ops");
        let ffid = fp_mod.add_function(FunctionDescriptor {
            id: FunctionId(0),
            name: fname,
            params: vec![ParamDescriptor::default()].into(),
            register_count: 15,
            bytecode_offset: 0,
            bytecode_length: fbc_len,
            ..Default::default()
        });
        let fdig = TypedExecutionFacts::function_bytecode_digest(&fp_mod, ffid).unwrap();
        let mut ffacts = TypedExecutionFacts::new();
        ffacts
            .insert(FunctionExecutionFact {
                function_id: ffid,
                param_reps: List::from(vec![ValueRep::UnboxedI64]),
                param_ownership: List::from(vec![OwnershipFact::UniqueOwned]),
                return_rep: ValueRep::UnboxedI64,
                return_ownership: OwnershipFact::UniqueOwned,
                pure_no_alloc: true,
                may_throw: false,
                bytecode_digest: fdig,
            })
            .unwrap();
        let fp_mod = Arc::new(fp_mod);
        let t0_fp = execute_tier0_with_args(Arc::clone(&fp_mod), ffid, &[9])
            .unwrap()
            .try_as_i64()
            .unwrap();
        assert_eq!(t0_fp, 341);
        let compiled_fp =
            CompiledScalarRegion::compile(JitPolicy::AllowNative, &fp_mod, ffid, &ffacts).unwrap();
        assert_eq!(
            compiled_fp.execute(&[9], 100).unwrap(),
            NativeExit::Returned { value: 341, remaining_fuel: 100 }
        );

        // Negative control: mixing Float and Int in the same register MUST fail closed!
        let mut mixed_mod = VbcModule::new("jit_mixed_slot".to_string());
        let mut mbc = Vec::new();
        encode_instruction(&I::LoadF { dst: Reg(0), value: 1.5 }, &mut mbc);
        encode_instruction(&I::BinaryI { op: BinaryIntOp::Add, dst: Reg(0), a: Reg(0), b: Reg(0) }, &mut mbc);
        encode_instruction(&I::Ret { value: Reg(0) }, &mut mbc);
        let mlen = mbc.len() as u32;
        mixed_mod.bytecode = mbc;
        let mname = mixed_mod.intern_string("mixed");
        let mfid = mixed_mod.add_function(FunctionDescriptor {
            id: FunctionId(0),
            name: mname,
            params: Default::default(),
            register_count: 1,
            bytecode_offset: 0,
            bytecode_length: mlen,
            ..Default::default()
        });
        let mdig = TypedExecutionFacts::function_bytecode_digest(&mixed_mod, mfid).unwrap();
        let mut mfacts = TypedExecutionFacts::new();
        mfacts
            .insert(FunctionExecutionFact {
                function_id: mfid,
                param_reps: List::new(),
                param_ownership: List::new(),
                return_rep: ValueRep::UnboxedI64,
                return_ownership: OwnershipFact::UniqueOwned,
                pure_no_alloc: true,
                may_throw: false,
                bytecode_digest: mdig,
            })
            .unwrap();
        assert!(matches!(
            CompiledScalarRegion::compile(JitPolicy::AllowNative, &mixed_mod, mfid, &mfacts),
            Err(JitCompileError::Rejected(JitRejectReason::UnsupportedInstruction { .. }))
        ));
    }
}

#[test]
fn live_interpreter_runs_loadk_drop_typed_cold_deopt_and_multilevel_native_calls() {
    use verum_vbc::bytecode::encode_instructions_with_fixup;
    use verum_vbc::instruction::{BinaryFloatOp, FloatToIntMode, RegRange};
    use verum_vbc::interpreter::{InterpreterConfig, InterpreterError, InterpreterImage};
    use verum_vbc::module::Constant;
    use verum_vbc::serialize::serialize_interpreter_cache;
    use verum_vbc::types::{TypeId, TypeRef};

    let mut module = VbcModule::new("jit_live_e2e".to_string());
    let c_limit = module.add_constant(Constant::Int(1000)).0;
    let c_step = module.add_constant(Constant::Float(0.25)).0;
    let c_mod = module.add_constant(Constant::Int(1_000_003)).0;

    // f0: trim(x: Int) -> Int  (if x > 500 { x - 7 } else { x + 3 })
    let trim_body = vec![
        I::LoadI { dst: Reg(1), value: 500 },
        I::CmpI { op: CompareOp::Gt, dst: Reg(2), a: Reg(0), b: Reg(1) },
        I::JmpNot { cond: Reg(2), offset: 4 },
        I::LoadI { dst: Reg(3), value: 7 },
        I::BinaryI { op: BinaryIntOp::Sub, dst: Reg(4), a: Reg(0), b: Reg(3) },
        I::Jmp { offset: 3 },
        I::LoadI { dst: Reg(3), value: 3 },
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(4), a: Reg(0), b: Reg(3) },
        I::DropTyped { src: Reg(3), type_ref: TypeRef::Concrete(TypeId::INT) },
        I::CloneTyped { dst: Reg(5), src: Reg(4), type_ref: TypeRef::Concrete(TypeId::INT) },
        I::Ret { value: Reg(5) },
    ];
    let f0_off = module.bytecode.len() as u32;
    encode_instructions_with_fixup(&trim_body, &mut module.bytecode);
    let f0_len = module.bytecode.len() as u32 - f0_off;
    let mut f0 = FunctionDescriptor::new(module.intern_string("trim"));
    f0.id = FunctionId(0);
    f0.params.push(ParamDescriptor { type_ref: TypeRef::Concrete(TypeId::INT), ..Default::default() });
    f0.return_type = TypeRef::Concrete(TypeId::INT);
    f0.register_count = 6;
    f0.bytecode_offset = f0_off;
    f0.bytecode_length = f0_len;
    module.add_function(f0);

    // f1: reading(sample: Int) -> Int  (calls trim twice and reduces mod 1_000_003)
    let reading_body = vec![
        I::Call { dst: Reg(1), func_id: 0, args: RegRange { start: Reg(0), count: 1 } },
        I::LoadI { dst: Reg(2), value: 11 },
        I::BinaryI { op: BinaryIntOp::Mul, dst: Reg(3), a: Reg(1), b: Reg(2) },
        I::Call { dst: Reg(4), func_id: 0, args: RegRange { start: Reg(3), count: 1 } },
        I::LoadK { dst: Reg(5), const_id: c_mod },
        I::BinaryI { op: BinaryIntOp::Mod, dst: Reg(6), a: Reg(4), b: Reg(5) },
        I::Ret { value: Reg(6) },
    ];
    let f1_off = module.bytecode.len() as u32;
    encode_instructions_with_fixup(&reading_body, &mut module.bytecode);
    let f1_len = module.bytecode.len() as u32 - f1_off;
    let mut f1 = FunctionDescriptor::new(module.intern_string("reading"));
    f1.id = FunctionId(1);
    f1.params.push(ParamDescriptor { type_ref: TypeRef::Concrete(TypeId::INT), ..Default::default() });
    f1.return_type = TypeRef::Concrete(TypeId::INT);
    f1.register_count = 7;
    f1.bytecode_offset = f1_off;
    f1.bytecode_length = f1_len;
    module.add_function(f1);

    // f2: main_sum() -> Int  (loop 0..1000 calling reading(i) + LoadK(Float 0.25) FP work)
    let main_body = vec![
        I::LoadI { dst: Reg(0), value: 0 }, // total
        I::LoadI { dst: Reg(1), value: 0 }, // i
        I::LoadK { dst: Reg(2), const_id: c_limit }, // 1000
        I::LoadK { dst: Reg(3), const_id: c_step }, // 0.25
        I::LoadF { dst: Reg(4), value: 0.0 }, // acc_f
        // loop header (idx 5):
        I::CmpI { op: CompareOp::Lt, dst: Reg(5), a: Reg(1), b: Reg(2) },
        I::JmpNot { cond: Reg(5), offset: 7 }, // jump to idx 13
        I::Call { dst: Reg(6), func_id: 1, args: RegRange { start: Reg(1), count: 1 } },
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(0), a: Reg(0), b: Reg(6) },
        I::BinaryF { op: BinaryFloatOp::Add, dst: Reg(4), a: Reg(4), b: Reg(3) },
        I::LoadI { dst: Reg(7), value: 1 },
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(1), a: Reg(1), b: Reg(7) },
        I::Jmp { offset: -7 }, // back to idx 5
        // exit (idx 13):
        I::LoadUnit { dst: Reg(8) },
        I::CvtFI { mode: FloatToIntMode::Trunc, dst: Reg(9), src: Reg(4) },
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(0), a: Reg(0), b: Reg(9) },
        I::Ret { value: Reg(0) },
    ];
    let f2_off = module.bytecode.len() as u32;
    encode_instructions_with_fixup(&main_body, &mut module.bytecode);
    let f2_len = module.bytecode.len() as u32 - f2_off;
    let mut f2 = FunctionDescriptor::new(module.intern_string("main_sum"));
    f2.id = FunctionId(2);
    f2.return_type = TypeRef::Concrete(TypeId::INT);
    f2.register_count = 10;
    f2.bytecode_offset = f2_off;
    f2.bytecode_length = f2_len;
    module.add_function(f2);

    // f3: div_callee(x: Int) -> Int (divides 100 / x — triggers DivByZero on x == 0)
    let div_body = vec![
        I::LoadI { dst: Reg(1), value: 100 },
        I::BinaryI { op: BinaryIntOp::Div, dst: Reg(2), a: Reg(1), b: Reg(0) },
        I::Ret { value: Reg(2) },
    ];
    let f3_off = module.bytecode.len() as u32;
    encode_instructions_with_fixup(&div_body, &mut module.bytecode);
    let f3_len = module.bytecode.len() as u32 - f3_off;
    let mut f3 = FunctionDescriptor::new(module.intern_string("div_callee"));
    f3.id = FunctionId(3);
    f3.params.push(ParamDescriptor { type_ref: TypeRef::Concrete(TypeId::INT), ..Default::default() });
    f3.return_type = TypeRef::Concrete(TypeId::INT);
    f3.register_count = 3;
    f3.bytecode_offset = f3_off;
    f3.bytecode_length = f3_len;
    module.add_function(f3);

    // f4: caller_div(x: Int) -> Int (calls div_callee via native BLR; on 0 must deopt & raise DivisionByZero)
    let caller_div_body = vec![
        I::Call { dst: Reg(1), func_id: 3, args: RegRange { start: Reg(0), count: 1 } },
        I::Ret { value: Reg(1) },
    ];
    let f4_off = module.bytecode.len() as u32;
    encode_instructions_with_fixup(&caller_div_body, &mut module.bytecode);
    let f4_len = module.bytecode.len() as u32 - f4_off;
    let mut f4 = FunctionDescriptor::new(module.intern_string("caller_div"));
    f4.id = FunctionId(4);
    f4.params.push(ParamDescriptor { type_ref: TypeRef::Concrete(TypeId::INT), ..Default::default() });
    f4.return_type = TypeRef::Concrete(TypeId::INT);
    f4.register_count = 2;
    f4.bytecode_offset = f4_off;
    f4.bytecode_length = f4_len;
    module.add_function(f4);

    // f5: main_with_cold_deopt() -> () (loop 0..500, then DebugPrint -> cold DeoptToTier0, then RetV)
    let deopt_body = vec![
        I::LoadI { dst: Reg(0), value: 0 },
        I::LoadI { dst: Reg(1), value: 0 },
        I::LoadI { dst: Reg(2), value: 500 },
        // idx 3:
        I::CmpI { op: CompareOp::Lt, dst: Reg(3), a: Reg(1), b: Reg(2) },
        I::JmpNot { cond: Reg(3), offset: 4 }, // -> idx 8
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(0), a: Reg(0), b: Reg(1) },
        I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(1), src: Reg(1) },
        I::Jmp { offset: -4 }, // -> idx 3
        // idx 8:
        I::LoadUnit { dst: Reg(4) },
        I::DebugPrint { value: Reg(0) },
        I::RetV,
    ];
    let f5_off = module.bytecode.len() as u32;
    encode_instructions_with_fixup(&deopt_body, &mut module.bytecode);
    let f5_len = module.bytecode.len() as u32 - f5_off;
    let mut f5 = FunctionDescriptor::new(module.intern_string("main_with_cold_deopt"));
    f5.id = FunctionId(5);
    f5.return_type = TypeRef::Concrete(TypeId::UNIT);
    f5.register_count = 5;
    f5.bytecode_offset = f5_off;
    f5.bytecode_length = f5_len;
    module.add_function(f5);

    // Derive verified VBTF v1 facts and round-trip through strict VEX1 decode_cache!
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
    let vex1 = serialize_interpreter_cache(&mut module).expect("serialize VEX1 with VBTF");

    let run_with_policy = |policy: JitPolicy, fid: FunctionId, arg: Option<i64>| {
        let mut image = InterpreterImage::decode_cache(&vex1).expect("strict VEX1 decode");
        image.prepare_dispatch();
        let mut cfg = InterpreterConfig::default();
        cfg.jit_policy = policy;
        let mut vm = image.instantiate(cfg).expect("instantiate");
        if let Some(a) = arg {
            let rc = vm.state.module.get_function(fid).unwrap().register_count;
            let base = vm.state.registers.try_push_frame(rc).unwrap();
            vm.state.call_stack.push_frame(fid, rc, base, Reg(0)).unwrap();
            vm.state.registers.set(base, Reg(0), verum_vbc::value::Value::from_i64(a));
            let res = verum_vbc::interpreter::dispatch_loop_table(&mut vm.state);
            (res, vm.state.stdout_buffer.clone())
        } else {
            let res = vm.execute_function(fid);
            (res, vm.state.stdout_buffer.clone())
        }
    };

    // 1. Multi-level native calls + LoadK int/float + DropTyped/CloneTyped parity.
    let (t0_sum, _) = run_with_policy(JitPolicy::Disabled, FunctionId(2), None);
    let (jit_sum, _) = run_with_policy(JitPolicy::AllowNative, FunctionId(2), None);
    assert_eq!(jit_sum.unwrap().as_i64(), t0_sum.unwrap().as_i64());

    // 2. Native BLR callee normal return + exact DivisionByZero deopt-to-Tier0 parity.
    let (t0_ok, _) = run_with_policy(JitPolicy::Disabled, FunctionId(4), Some(4));
    let (jit_ok, _) = run_with_policy(JitPolicy::AllowNative, FunctionId(4), Some(4));
    assert_eq!(jit_ok.unwrap().as_i64(), t0_ok.unwrap().as_i64());
    assert_eq!(run_with_policy(JitPolicy::AllowNative, FunctionId(4), Some(4)).0.unwrap().as_i64(), 25);

    let (t0_div0, _) = run_with_policy(JitPolicy::Disabled, FunctionId(4), Some(0));
    let (jit_div0, _) = run_with_policy(JitPolicy::AllowNative, FunctionId(4), Some(0));
    assert!(matches!(t0_div0, Err(InterpreterError::DivisionByZero)));
    assert!(matches!(jit_div0, Err(InterpreterError::DivisionByZero)));

    // 3. Scalar loop followed by cold DebugPrint deopt + RetV (divisors/oscillator shape).
    let (t0_deopt, t0_out) = run_with_policy(JitPolicy::Disabled, FunctionId(5), None);
    let (jit_deopt, jit_out) = run_with_policy(JitPolicy::AllowNative, FunctionId(5), None);
    assert!(t0_deopt.unwrap().is_unit());
    assert!(jit_deopt.unwrap().is_unit());
    assert_eq!(jit_out, t0_out);
}

#[test]
fn flow_sensitive_verifier_allows_disjoint_temp_reuse_and_rejects_mismatched_read() {
    use verum_vbc::bytecode::encode_instructions_with_fixup;
    use verum_vbc::instruction::BinaryFloatOp;
    use verum_vbc::module::Constant;
    use verum_vbc::types::{TypeId, TypeRef};

    // Mirrors real `VbcCodegen` free-list temporary reuse: r2 holds Bool (CmpI),
    // then is overwritten with Float (LoadK), then overwritten with Int (LoadI).
    let mut module = VbcModule::new("jit_flow_reuse".to_string());
    let c_half = module.add_constant(Constant::Float(0.5)).0;
    let body = vec![
        I::LoadI { dst: Reg(0), value: 0 }, // sum: Int
        I::LoadI { dst: Reg(1), value: 10 }, // limit: Int
        I::LoadF { dst: Reg(3), value: 0.0 }, // fsum: Float
        // loop header idx 3:
        I::CmpI { op: CompareOp::Lt, dst: Reg(2), a: Reg(0), b: Reg(1) }, // r2 = Bool
        I::JmpNot { cond: Reg(2), offset: 6 }, // -> idx 10
        I::LoadK { dst: Reg(2), const_id: c_half }, // r2 overwritten as Float!
        I::BinaryF { op: BinaryFloatOp::Add, dst: Reg(3), a: Reg(3), b: Reg(2) },
        I::LoadI { dst: Reg(2), value: 1 }, // r2 overwritten as Int!
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(0), a: Reg(0), b: Reg(2) },
        I::Jmp { offset: -6 }, // -> idx 3
        // exit idx 10:
        I::Ret { value: Reg(3) },
    ];
    let len = encode_instructions_with_fixup(&body, &mut module.bytecode) as u32;
    let mut d = FunctionDescriptor::new(module.intern_string("reuse_loop"));
    d.id = FunctionId(0);
    d.return_type = TypeRef::Concrete(TypeId::FLOAT);
    d.register_count = 4;
    d.bytecode_offset = 0;
    d.bytecode_length = len;
    module.add_function(d);
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);

    let compiled = CompiledScalarRegion::compile(
        JitPolicy::AllowNative,
        &module,
        FunctionId(0),
        &module.typed_facts,
    )
    .expect("disjoint Bool -> Float -> Int reuse on r2 must pass flow-sensitive verifier");
    let NativeExit::Returned { value, .. } = compiled.execute(&[], 1000).unwrap() else {
        panic!("expected normal return");
    };
    assert_eq!(f64::from_bits(value as u64), 5.0);
}

#[cfg(all(
    any(target_arch = "aarch64", target_arch = "x86_64"),
    any(target_os = "macos", target_os = "linux", target_os = "freebsd", target_os = "windows")
))]
#[test]
fn jit_cache_binds_to_module_identity_and_packs_functions_into_shared_arena() {
    use verum_vbc::bytecode::encode_instructions_with_fixup;
    use verum_vbc::jit::JitCache;
    use verum_vbc::types::{TypeId, TypeRef};

    let build_const_module = |name: &str, val: i64| -> Arc<VbcModule> {
        let mut m = VbcModule::new(name.to_string());
        let body = vec![I::LoadI { dst: Reg(0), value: val }, I::Ret { value: Reg(0) }];
        let len = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
        let mut d = FunctionDescriptor::new(m.intern_string("const_fn"));
        d.id = FunctionId(0);
        d.return_type = TypeRef::Concrete(TypeId::INT);
        d.register_count = 1;
        d.bytecode_offset = 0;
        d.bytecode_length = len;
        m.add_function(d);
        m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
        Arc::new(m)
    };

    let mod_a = build_const_module("mod_a", 1);
    let mod_b = build_const_module("mod_b", 2);
    let mut cache = JitCache::new(&mod_a, 1);

    let entry_a = cache
        .get_or_compile(&mod_a, FunctionId(0))
        .expect("bound module A must compile");
    let NativeExit::Returned { value, .. } = entry_a.execute(&[], 100).unwrap() else {
        panic!("expected return from A");
    };
    assert_eq!(value, 1);

    // Peer-review negative control #1: querying the same JitCache with a
    // distinct module B MUST fail closed (never return A's cached code).
    assert!(
        cache.get_or_compile(&mod_b, FunctionId(0)).is_none(),
        "JitCache must reject lookups for any Arc<VbcModule> other than its bound image"
    );

    // These are 256 independent, immediately executable publications.
    // Only Apple Silicon has a thread-local write window. Page-sealing
    // hosts can share a page within a batch (see jit_publication).
    let mut big = VbcModule::new("packed_256".to_string());
    for i in 0..256u32 {
        let start = big.bytecode.len() as u32;
        let body = vec![
            I::LoadI { dst: Reg(1), value: i64::from(i) },
            I::BinaryI { op: BinaryIntOp::Add, dst: Reg(2), a: Reg(0), b: Reg(1) },
            I::Ret { value: Reg(2) },
        ];
        let len = encode_instructions_with_fixup(&body, &mut big.bytecode) as u32;
        let mut d = FunctionDescriptor::new(big.intern_string(&format!("leaf_{i}")));
        d.id = FunctionId(i);
        d.params.push(ParamDescriptor {
            name: big.intern_string("x"),
            type_ref: TypeRef::Concrete(TypeId::INT),
            type_name: verum_vbc::types::StringId::EMPTY,
            is_mut: false,
            default: None,
        });
        d.return_type = TypeRef::Concrete(TypeId::INT);
        d.register_count = 3;
        d.bytecode_offset = start;
        d.bytecode_length = len;
        big.add_function(d);
    }
    big.typed_facts = TypedExecutionFacts::derive_for_module(&big);
    let big = Arc::new(big);
    let mut big_cache = JitCache::new(&big, 256);
    for i in 0..256u32 {
        let entry = big_cache
            .get_or_compile(&big, FunctionId(i))
            .expect("leaf function must compile into shared arena");
        let NativeExit::Returned { value, .. } = entry.execute(&[10], 100).unwrap() else {
            panic!("expected return");
        };
        assert_eq!(value, 10 + i64::from(i));
    }
    if cfg!(all(target_arch = "aarch64", target_os = "macos")) {
        assert!(big_cache.arena_slab_count() <= 2);
        assert!(big_cache.arena_mapped_bytes() <= 128 * 1024);
    } else {
        let page = verum_vbc::jit::exec_mem::ExecCodeBuffer::from_bytes(&[0]).unwrap().mapped_len();
        let slab = (64 * 1024usize).next_multiple_of(page);
        let bound = 256usize.div_ceil(slab / page);
        assert!(big_cache.arena_slab_count() <= bound);
        assert!(big_cache.arena_mapped_bytes() <= bound * slab);
    }
}

#[cfg(all(
    any(target_arch = "aarch64", target_arch = "x86_64"),
    any(target_os = "macos", target_os = "linux", target_os = "freebsd", target_os = "windows")
))]
#[test]
fn jit_cache_depth_cutoff_does_not_poison_deeper_callees() {
    use verum_vbc::bytecode::encode_instructions_with_fixup;
    use verum_vbc::instruction::RegRange;
    use verum_vbc::jit::JitCache;
    use verum_vbc::types::{TypeId, TypeRef};

    // Peer-review control #2: f0 -> f1 -> f2 -> f3 -> f4 -> f5 (depth 5 > MAX=4).
    let mut m = VbcModule::new("deep_chain".to_string());
    for i in 0..6u32 {
        let start = m.bytecode.len() as u32;
        let body = if i < 5 {
            vec![
                I::Call {
                    dst: Reg(0),
                    func_id: i + 1,
                    args: RegRange { start: Reg(0), count: 0 },
                },
                I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(0), src: Reg(0) },
                I::Ret { value: Reg(0) },
            ]
        } else {
            vec![I::LoadI { dst: Reg(0), value: 100 }, I::Ret { value: Reg(0) }]
        };
        let len = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
        let mut d = FunctionDescriptor::new(m.intern_string(&format!("f{i}")));
        d.id = FunctionId(i);
        d.return_type = TypeRef::Concrete(TypeId::INT);
        d.register_count = 1;
        d.bytecode_offset = start;
        d.bytecode_length = len;
        m.add_function(d);
    }
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let m = Arc::new(m);
    let mut cache = JitCache::new(&m, 6);

    // Cold compile from f0 hits depth limit at f5 and must fail closed on f0
    // WITHOUT permanently marking f4 rejected.
    assert!(cache.get_or_compile(&m, FunctionId(0)).is_none());

    // Compiling f4 directly afterwards MUST succeed and execute f4 -> f5 natively.
    let f4 = cache
        .get_or_compile(&m, FunctionId(4))
        .expect("f4 must NOT be permanently rejected after f0 hit depth cutoff");
    let NativeExit::Returned { value, .. } = f4.execute(&[], 100).unwrap() else {
        panic!("expected native return from f4");
    };
    assert_eq!(value, 101);
}

#[test]
fn live_interpreter_max_instructions_budget_parity_with_baseline_jit() {
    use verum_vbc::bytecode::encode_instructions_with_fixup;
    use verum_vbc::instruction::RegRange;
    use verum_vbc::interpreter::{InterpreterConfig, InterpreterImage};
    use verum_vbc::serialize::serialize_interpreter_cache;
    use verum_vbc::types::{TypeId, TypeRef};

    // Peer-review control #3: add_one (3 steps) called by main (3 steps) under
    // `max_instructions = 4, count_instructions = false`. Both `AllowNative`
    // (pure=true or pure=false) and `Disabled` must hit InstructionLimitExceeded
    // identically instead of bypassing budget via straight-line BLR.
    let build_vex = |main_pure_override: Option<bool>| -> Vec<u8> {
        let mut m = VbcModule::new("budget_parity".to_string());
        // fn 0: add_one(x: Int) -> Int (3 instructions)
        let s0 = m.bytecode.len() as u32;
        let b0 = vec![
            I::LoadSmallI { dst: Reg(1), value: 1 },
            I::BinaryI { op: BinaryIntOp::Add, dst: Reg(2), a: Reg(0), b: Reg(1) },
            I::Ret { value: Reg(2) },
        ];
        let l0 = encode_instructions_with_fixup(&b0, &mut m.bytecode) as u32;
        let mut d0 = FunctionDescriptor::new(m.intern_string("add_one"));
        d0.id = FunctionId(0);
        d0.params.push(ParamDescriptor {
            name: m.intern_string("x"),
            type_ref: TypeRef::Concrete(TypeId::INT),
            type_name: verum_vbc::types::StringId::EMPTY,
            is_mut: false,
            default: None,
        });
        d0.return_type = TypeRef::Concrete(TypeId::INT);
        d0.register_count = 3;
        d0.bytecode_offset = s0;
        d0.bytecode_length = l0;
        m.add_function(d0);

        // fn 1: main() -> Int (3 instructions: LoadSmallI, Call add_one, Ret)
        let s1 = m.bytecode.len() as u32;
        let b1 = vec![
            I::LoadSmallI { dst: Reg(0), value: 41 },
            I::Call {
                dst: Reg(1),
                func_id: 0,
                args: RegRange { start: Reg(0), count: 1 },
            },
            I::Ret { value: Reg(1) },
        ];
        let l1 = encode_instructions_with_fixup(&b1, &mut m.bytecode) as u32;
        let mut d1 = FunctionDescriptor::new(m.intern_string("main"));
        d1.id = FunctionId(1);
        d1.return_type = TypeRef::Concrete(TypeId::INT);
        d1.register_count = 2;
        d1.bytecode_offset = s1;
        d1.bytecode_length = l1;
        m.add_function(d1);

        let mut facts = TypedExecutionFacts::derive_for_module(&m);
        if let Some(flag) = main_pure_override {
            let mut f1 = facts.get(FunctionId(1)).unwrap().clone();
            f1.pure_no_alloc = flag;
            let f0 = facts.get(FunctionId(0)).unwrap().clone();
            let mut rebuilt = TypedExecutionFacts::new();
            rebuilt.insert(f0).unwrap();
            rebuilt.insert(f1).unwrap();
            facts = rebuilt;
        }
        m.typed_facts = facts;
        serialize_interpreter_cache(&mut m)
            .expect("serialize VEX1")
            .to_vec()
    };

    let run = |vex: &[u8], policy: JitPolicy, max_insns: u64| {
        let mut img = InterpreterImage::decode_cache(vex).expect("decode VEX1");
        img.prepare_dispatch();
        let mut cfg = InterpreterConfig::default();
        cfg.jit_policy = policy;
        cfg.max_instructions = max_insns;
        cfg.count_instructions = false;
        let mut vm = img.instantiate(cfg).expect("instantiate");
        vm.execute_function(FunctionId(1))
    };

    let vex_pure = build_vex(None);
    let vex_conservative = build_vex(Some(false));

    // With unlimited budget (max_instructions = 0): all return 42 identically.
    assert_eq!(run(&vex_pure, JitPolicy::Disabled, 0).unwrap().as_i64(), 42);
    assert_eq!(run(&vex_pure, JitPolicy::AllowNative, 0).unwrap().as_i64(), 42);
    assert_eq!(run(&vex_conservative, JitPolicy::AllowNative, 0).unwrap().as_i64(), 42);

    // With max_instructions = 4: ALL THREE must fail identically at step 5.
    for (label, vex, policy) in [
        ("Disabled+pure", &vex_pure, JitPolicy::Disabled),
        ("AllowNative+pure", &vex_pure, JitPolicy::AllowNative),
        ("AllowNative+conservative", &vex_conservative, JitPolicy::AllowNative),
    ] {
        let err = run(vex, policy, 4).expect_err(label);
        assert!(
            matches!(err, InterpreterError::InstructionLimitExceeded { count: 5, limit: 4 }),
            "{label}: expected InstructionLimitExceeded {{ count: 5, limit: 4 }}, got {err:?}"
        );
    }
}

#[cfg(all(
    any(target_arch = "aarch64", target_arch = "x86_64"),
    any(target_os = "macos", target_os = "linux", target_os = "freebsd", target_os = "windows")
))]
#[test]
fn caller_loop_syncs_x23_fuel_across_looping_callee_and_handles_not_opcode() {
    use verum_vbc::bytecode::encode_instructions_with_fixup;
    use verum_vbc::instruction::RegRange;
    use verum_vbc::jit::JitCache;
    use verum_vbc::types::{TypeId, TypeRef};

    // Callee loops `n` times and uses `Not` on a boolean guard; caller loops 5
    // times calling callee(4), testing both `Not` in `TypedExecutionFacts` and
    // transitive X23 fuel synchronization across `BLR`.
    let mut m = VbcModule::new("x23_fuel_sync".to_string());

    // fn 0: inner(n: Int) -> Int
    let s0 = m.bytecode.len() as u32;
    let b0 = vec![
        I::LoadSmallI { dst: Reg(1), value: 0 }, // i = 0
        I::LoadSmallI { dst: Reg(2), value: 0 }, // acc = 0
        // idx 2: loop
        I::CmpI { op: CompareOp::Ge, dst: Reg(3), a: Reg(1), b: Reg(0) },
        I::Not { dst: Reg(3), src: Reg(3) },
        I::JmpNot { cond: Reg(3), offset: 4 }, // -> idx 8
        I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(2), src: Reg(2) },
        I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(1), src: Reg(1) },
        I::Jmp { offset: -5 }, // -> idx 2
        // idx 8:
        I::Ret { value: Reg(2) },
    ];
    let l0 = encode_instructions_with_fixup(&b0, &mut m.bytecode) as u32;
    let mut d0 = FunctionDescriptor::new(m.intern_string("inner"));
    d0.id = FunctionId(0);
    d0.params.push(ParamDescriptor {
        name: m.intern_string("n"),
        type_ref: TypeRef::Concrete(TypeId::INT),
        type_name: verum_vbc::types::StringId::EMPTY,
        is_mut: false,
        default: None,
    });
    d0.return_type = TypeRef::Concrete(TypeId::INT);
    d0.register_count = 4;
    d0.bytecode_offset = s0;
    d0.bytecode_length = l0;
    m.add_function(d0);

    // fn 1: outer() -> Int (loops 5 times calling inner(4))
    let s1 = m.bytecode.len() as u32;
    let b1 = vec![
        I::LoadSmallI { dst: Reg(0), value: 0 }, // i = 0
        I::LoadSmallI { dst: Reg(1), value: 5 }, // limit = 5
        I::LoadSmallI { dst: Reg(2), value: 0 }, // sum = 0
        I::LoadSmallI { dst: Reg(3), value: 4 }, // arg = 4
        // idx 4: loop
        I::CmpI { op: CompareOp::Lt, dst: Reg(4), a: Reg(0), b: Reg(1) },
        I::JmpNot { cond: Reg(4), offset: 5 }, // -> idx 10
        I::Call { dst: Reg(5), func_id: 0, args: RegRange { start: Reg(3), count: 1 } },
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(2), a: Reg(2), b: Reg(5) },
        I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(0), src: Reg(0) },
        I::Jmp { offset: -5 }, // -> idx 4
        // idx 10:
        I::Ret { value: Reg(2) },
    ];
    let l1 = encode_instructions_with_fixup(&b1, &mut m.bytecode) as u32;
    let mut d1 = FunctionDescriptor::new(m.intern_string("outer"));
    d1.id = FunctionId(1);
    d1.return_type = TypeRef::Concrete(TypeId::INT);
    d1.register_count = 6;
    d1.bytecode_offset = s1;
    d1.bytecode_length = l1;
    m.add_function(d1);

    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    assert!(m.typed_facts.get(FunctionId(0)).unwrap().pure_no_alloc);
    assert!(m.typed_facts.get(FunctionId(1)).unwrap().pure_no_alloc);

    let m = Arc::new(m);
    let mut cache = JitCache::new(&m, 2);
    let outer = cache.get_or_compile(&m, FunctionId(1)).expect("outer compiles");

    // 5 outer backedges + 5*4 = 20 inner backedges = 25 total backedges!
    let NativeExit::Returned { value, remaining_fuel } = outer.execute(&[], 100).unwrap() else {
        panic!("expected return with sufficient fuel");
    };
    assert_eq!(value, 20);
    assert_eq!(remaining_fuel, 75, "exact transitive fuel accounting across BLR");

    // Locate the actual Call independently of the native PC map and branch fixups.
    let wire = &m.bytecode[s1 as usize..(s1 + l1) as usize];
    let mut cursor = 0;
    let call_pc = loop {
        let pc = cursor as u32;
        if matches!(
            verum_vbc::bytecode::decode_instruction(wire, &mut cursor).unwrap(),
            I::Call { .. }
        ) {
            break pc;
        }
    };
    // Fail inside inner, including a partial run with a nonzero incoming budget.
    // None of the failed iterations has added a child result to the caller's sum.
    for (fuel, completed) in [(1, 0), (10, 2), (13, 2)] {
        let NativeExit::DeoptToTier0 { vbc_pc, regs, remaining_fuel } =
            outer.execute(&[], fuel).unwrap()
        else {
            panic!("expected deopt at outer Call with fuel {fuel}");
        };
        assert_eq!((vbc_pc, remaining_fuel), (call_pc, 0));
        assert_eq!((regs[0], regs[2]), (completed, 4 * completed));
    }
    assert_eq!(
        outer.execute(&[], 25).unwrap(),
        NativeExit::Returned { value: 20, remaining_fuel: 0 }
    );
}

#[cfg(all(
    any(target_arch = "aarch64", target_arch = "x86_64"),
    any(target_os = "macos", target_os = "linux", target_os = "freebsd", target_os = "windows")
))]
#[test]
fn fast_leaf_register_abi_and_cmp_branch_fusion_match_tier0() {
    use verum_vbc::bytecode::encode_instructions_with_fixup;
    use verum_vbc::instruction::RegRange;
    use verum_vbc::jit::JitCache;
    use verum_vbc::types::{StringId, TypeId, TypeRef};

    // Builds a 2-level call graph mirroring `calibration-calls`:
    //   fn 0: stage(x: Int) -> Int  (pure deopt-free <=10-reg fast leaf!)
    //         if x > 500 { x - 17 } else { x + 23 }
    //   fn 1: driver(n: Int) -> Int (loops 0..n calling stage(i), testing
    //         fast_entry_ptr direct X0->X0 call, CmpI+DropTyped+JmpNot fusion,
    //         imm12 folding, and RegCache write-through across branch targets).
    let mut m = VbcModule::new("fast_leaf_and_fusion".to_string());

    let s0 = m.bytecode.len() as u32;
    let b0 = vec![
        I::LoadI { dst: Reg(1), value: 500 },
        I::CmpI { op: CompareOp::Gt, dst: Reg(2), a: Reg(0), b: Reg(1) },
        I::DropTyped { src: Reg(1), type_ref: TypeRef::Concrete(TypeId::INT) },
        I::JmpNot { cond: Reg(2), offset: 4 }, // -> idx 7
        I::LoadI { dst: Reg(3), value: 17 },
        I::BinaryI { op: BinaryIntOp::Sub, dst: Reg(4), a: Reg(0), b: Reg(3) },
        I::Ret { value: Reg(4) },
        // idx 7:
        I::LoadI { dst: Reg(3), value: 23 },
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(4), a: Reg(0), b: Reg(3) },
        I::Ret { value: Reg(4) },
    ];
    let l0 = encode_instructions_with_fixup(&b0, &mut m.bytecode) as u32;
    let mut d0 = FunctionDescriptor::new(m.intern_string("stage"));
    d0.id = FunctionId(0);
    d0.params.push(ParamDescriptor {
        name: m.intern_string("x"),
        type_ref: TypeRef::Concrete(TypeId::INT),
        type_name: StringId::EMPTY,
        is_mut: false,
        default: None,
    });
    d0.return_type = TypeRef::Concrete(TypeId::INT);
    d0.register_count = 5;
    d0.bytecode_offset = s0;
    d0.bytecode_length = l0;
    m.add_function(d0);

    let s1 = m.bytecode.len() as u32;
    let b1 = vec![
        I::LoadSmallI { dst: Reg(1), value: 0 }, // i = 0
        I::LoadSmallI { dst: Reg(2), value: 0 }, // acc = 0
        // idx 2:
        I::LoadI { dst: Reg(4), value: 0 }, // dummy temp dropped right after CmpI
        I::CmpI { op: CompareOp::Lt, dst: Reg(3), a: Reg(1), b: Reg(0) },
        I::DropTyped { src: Reg(4), type_ref: TypeRef::Concrete(TypeId::INT) },
        I::JmpNot { cond: Reg(3), offset: 6 }, // -> idx 11
        I::Mov { dst: Reg(4), src: Reg(1) },
        I::Call { dst: Reg(5), func_id: 0, args: RegRange { start: Reg(4), count: 1 } },
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(2), a: Reg(2), b: Reg(5) },
        I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(1), src: Reg(1) },
        I::Jmp { offset: -8 }, // -> idx 2
        // idx 11:
        I::Ret { value: Reg(2) },
    ];
    let l1 = encode_instructions_with_fixup(&b1, &mut m.bytecode) as u32;
    let mut d1 = FunctionDescriptor::new(m.intern_string("driver"));
    d1.id = FunctionId(1);
    d1.params.push(ParamDescriptor {
        name: m.intern_string("n"),
        type_ref: TypeRef::Concrete(TypeId::INT),
        type_name: StringId::EMPTY,
        is_mut: false,
        default: None,
    });
    d1.return_type = TypeRef::Concrete(TypeId::INT);
    d1.register_count = 6;
    d1.bytecode_offset = s1;
    d1.bytecode_length = l1;
    m.add_function(d1);

    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let m = Arc::new(m);
    let mut cache = JitCache::new(&m, 2);

    // Direct call to fast leaf via JitEntryFn trampoline must match both branches.
    let stage = cache.get_or_compile(&m, FunctionId(0)).expect("stage compiles");
    assert!(
        stage.fast_entry_ptr().is_some(),
        "pure deopt-free <=10-reg integer leaf must emit fast_entry_ptr"
    );
    let NativeExit::Returned { value: v_lo, .. } = stage.execute(&[100], 10).unwrap() else {
        panic!("expected return");
    };
    let NativeExit::Returned { value: v_hi, .. } = stage.execute(&[600], 10).unwrap() else {
        panic!("expected return");
    };
    assert_eq!(v_lo, 123);
    assert_eq!(v_hi, 583);

    // Loop driver calling fast leaf via direct register ABI matches Tier-0 exactly.
    let driver = cache.get_or_compile(&m, FunctionId(1)).expect("driver compiles");
    let NativeExit::Returned { value: jit_val, .. } = driver.execute(&[1000], 10_000).unwrap() else {
        panic!("expected driver return");
    };
    let tier0_val = execute_tier0_with_args(Arc::clone(&m), FunctionId(1), &[1000])
        .unwrap()
        .as_i64();
    assert_eq!(jit_val, tier0_val);

    // Fuel exhaustion mid-loop with RegCache write-through must resume losslessly in Tier-0.
    let NativeExit::FuelExhausted { vbc_pc, regs } = driver.execute(&[1000], 250).unwrap() else {
        panic!("expected fuel deopt");
    };
    let resumed = resume_in_tier0(Arc::clone(&m), FunctionId(1), vbc_pc, regs.as_slice())
        .unwrap()
        .as_i64();
    assert_eq!(resumed, tier0_val);
}

fn alloc_test_list(vm: &mut verum_vbc::interpreter::Interpreter, elems: &[verum_vbc::Value]) -> verum_vbc::Value {
    use verum_vbc::types::TypeId;
    use verum_vbc::Value;
    let cap = elems.len().max(1);
    let backing = vm
        .state
        .heap
        .alloc(TypeId::UNIT, cap * std::mem::size_of::<Value>())
        .unwrap();
    unsafe {
        let base = (backing.as_ptr() as *mut u8).add(verum_vbc::interpreter::OBJECT_HEADER_SIZE)
            as *mut Value;
        for (i, &v) in elems.iter().enumerate() {
            base.add(i).write(v);
        }
    }
    let list_obj = vm
        .state
        .heap
        .alloc(TypeId::LIST, 3 * std::mem::size_of::<Value>())
        .unwrap();
    unsafe {
        let fields = (list_obj.as_ptr() as *mut u8).add(verum_vbc::interpreter::OBJECT_HEADER_SIZE)
            as *mut Value;
        fields.write(Value::from_i64(elems.len() as i64));
        fields.add(1).write(Value::from_i64(cap as i64));
        fields
            .add(2)
            .write(Value::from_ptr(backing.as_ptr() as *mut u8));
    }
    Value::from_ptr(list_obj.as_ptr() as *mut u8)
}

fn read_test_list(list: verum_vbc::Value) -> Vec<verum_vbc::Value> {
    use verum_vbc::Value;
    unsafe {
        let fields = list
            .as_ptr::<u8>()
            .add(verum_vbc::interpreter::OBJECT_HEADER_SIZE) as *const Value;
        let len = fields.read().as_i64() as usize;
        let backing = fields.add(2).read().as_ptr::<u8>();
        let data = backing.add(verum_vbc::interpreter::OBJECT_HEADER_SIZE) as *const Value;
        (0..len).map(|i| data.add(i).read()).collect()
    }
}

fn list_ref_type(elem: verum_vbc::types::TypeId, mutable: bool) -> verum_vbc::types::TypeRef {
    use verum_vbc::types::{CbgrTier, Mutability, TypeId, TypeRef};
    TypeRef::Reference {
        inner: Box::new(TypeRef::Instantiated {
            base: TypeId::LIST,
            args: vec![TypeRef::Concrete(elem)],
        }),
        mutability: if mutable {
            Mutability::Mutable
        } else {
            Mutability::Immutable
        },
        tier: CbgrTier::Tier0,
    }
}

const NATIVE_LIST_HOST: bool =
    cfg!(all(
        any(target_arch = "aarch64", target_arch = "x86_64"),
        any(target_os = "macos", target_os = "linux", target_os = "freebsd", target_os = "windows")
    ));

// A compiled entry can still decline the receiver, deopt before its first
// store or return via native code. Compare outcomes on every host, including
// the portable fallback on targets without a baseline emitter.
fn expected_frame_exits(deopt: bool) -> verum_vbc::jit::LiveFrameExits {
    verum_vbc::jit::LiveFrameExits {
        returned: u64::from(NATIVE_LIST_HOST && !deopt),
        deoptimized: u64::from(NATIVE_LIST_HOST && deopt),
    }
}

#[test]
fn checked_float_list_saxpy_and_dot_match_tier0_including_oob_nan_and_fuel_deopt() {
    use verum_vbc::bytecode::encode_instructions_with_fixup;
    use verum_vbc::instruction::{BinaryFloatOp, UnaryFloatOp};
    use verum_vbc::interpreter::{InterpreterConfig, InterpreterImage};
    use verum_vbc::jit::JitCache;
    use verum_vbc::serialize::serialize_interpreter_cache;
    use verum_vbc::types::{StringId, TypeId, TypeRef};
    use verum_vbc::Value;

    let mut m = VbcModule::new("jit_float_list_views".to_string());

    // Function 0: saxpy_and_l1(dst: &mut List<Float>, src: &List<Float>, alpha: Float) -> Float
    //   n = len(dst); acc = 0.0; i = 0;
    //   while i < n {
    //       let v = dst[i] + alpha * src[i];
    //       dst[i] = v;
    //       acc = acc + fabs(v);
    //       i += 1;
    //   }
    //   return sqrt(acc);
    let s0 = m.bytecode.len() as u32;
    let body = vec![
        I::Len { dst: Reg(3), arr: Reg(0), type_hint: 0 }, // r3 = n
        I::LoadSmallI { dst: Reg(4), value: 0 },           // r4 = i = 0
        I::LoadF { dst: Reg(5), value: 0.0 },              // r5 = acc = 0.0
        // idx 3: loop head
        I::CmpI { op: CompareOp::Lt, dst: Reg(6), a: Reg(4), b: Reg(3) },
        I::JmpNot { cond: Reg(6), offset: 11 },            // -> idx 15
        I::GetE { dst: Reg(7), arr: Reg(0), idx: Reg(4) }, // r7 = dst[i]
        I::GetE { dst: Reg(8), arr: Reg(1), idx: Reg(4) }, // r8 = src[i]
        I::BinaryF { op: BinaryFloatOp::Mul, dst: Reg(9), a: Reg(2), b: Reg(8) },
        I::BinaryF { op: BinaryFloatOp::Add, dst: Reg(7), a: Reg(7), b: Reg(9) },
        I::SetE { arr: Reg(0), idx: Reg(4), value: Reg(7) }, // dst[i] = v
        I::UnaryF { op: UnaryFloatOp::Abs, dst: Reg(8), src: Reg(7) },
        I::BinaryF { op: BinaryFloatOp::Add, dst: Reg(5), a: Reg(5), b: Reg(8) },
        I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(4), src: Reg(4) },
        I::Jmp { offset: -10 },                            // -> idx 3
        I::Nop,
        // idx 15:
        I::UnaryF { op: UnaryFloatOp::Sqrt, dst: Reg(5), src: Reg(5) },
        I::Ret { value: Reg(5) },
    ];
    let l0 = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
    let mut d0 = FunctionDescriptor::new(m.intern_string("saxpy_and_l1"));
    d0.id = FunctionId(0);
    d0.params.push(ParamDescriptor {
        name: m.intern_string("dst"),
        type_ref: list_ref_type(TypeId::FLOAT, true),
        type_name: StringId::EMPTY,
        is_mut: false,
        default: None,
    });
    d0.params.push(ParamDescriptor {
        name: m.intern_string("src"),
        type_ref: list_ref_type(TypeId::FLOAT, false),
        type_name: StringId::EMPTY,
        is_mut: false,
        default: None,
    });
    d0.params.push(ParamDescriptor {
        name: m.intern_string("alpha"),
        type_ref: TypeRef::Concrete(TypeId::FLOAT),
        type_name: StringId::EMPTY,
        is_mut: false,
        default: None,
    });
    d0.return_type = TypeRef::Concrete(TypeId::FLOAT);
    d0.register_count = 10;
    d0.bytecode_offset = s0;
    d0.bytecode_length = l0;
    m.add_function(d0);
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let vex = serialize_interpreter_cache(&mut m)
        .expect("serialize VEX1")
        .to_vec();
    let m = Arc::new(m);

    // Must compile into native baseline JIT with 2 verified ArrayView params.
    let mut probe_cache = JitCache::new(&m, 1);
    if NATIVE_LIST_HOST {
        let entry = probe_cache
            .get_or_compile(&m, FunctionId(0))
            .expect("saxpy_and_l1 with &mut List<Float> + &List<Float> must compile");
        assert_eq!(entry.view_params().len(), 2);
        assert!(entry.view_params()[0].writable);
        assert!(!entry.view_params()[1].writable);
    } else {
        assert!(probe_cache.get_or_compile(&m, FunctionId(0)).is_none());
    }
    assert_eq!(probe_cache.live_frame_exits(), Default::default());

    // 1. Exact bit-for-bit parity with Tier-0 on 128 floats (positive, negative, -0.0).
    let dst_vals: Vec<Value> = (0..128)
        .map(|i| Value::from_f64(if i == 0 { -0.0 } else { (i as f64) * 0.25 - 10.0 }))
        .collect();
    let src_vals: Vec<Value> = (0..128)
        .map(|i| Value::from_f64(((i % 11) as f64) - 5.0))
        .collect();
    let alpha = Value::from_f64(-1.75);

    let run_once = |policy: JitPolicy, d: &[Value], s: &[Value], max_instr: u64| {
        let mut cfg = InterpreterConfig::default();
        cfg.jit_policy = policy;
        cfg.max_instructions = max_instr;
        cfg.timeout_ms = 0;
        cfg.count_instructions = false;
        let mut image = InterpreterImage::decode_cache(&vex).expect("decode VEX1");
        image.prepare_dispatch();
        let mut vm = image.instantiate(cfg).expect("instantiate");
        let dl = alloc_test_list(&mut vm, d);
        let sl = alloc_test_list(&mut vm, s);
        let res = vm.execute_function_with_args(FunctionId(0), &[dl, sl, alpha]);
        let exits = vm.state.baseline_jit().map(|c| c.live_frame_exits()).unwrap_or_default();
        let mutated = read_test_list(dl);
        (res, mutated, exits, vm.state.global_instruction_count)
    };

    let (t0_res, t0_dst, t0_exits, _) = run_once(JitPolicy::Disabled, &dst_vals, &src_vals, 0);
    let (jit_res, jit_dst, exits, _) = run_once(JitPolicy::AllowNative, &dst_vals, &src_vals, 0);
    assert_eq!(t0_exits, Default::default());
    assert_eq!(exits, expected_frame_exits(false));
    let t0_bits = t0_res.unwrap().as_f64().to_bits();
    assert_eq!(jit_res.unwrap().as_f64().to_bits(), t0_bits);
    let expected_acc: f64 = dst_vals
        .iter()
        .zip(src_vals.iter())
        .fold(0.0f64, |acc, (d, s)| acc + (d.as_f64() + (-1.75) * s.as_f64()).abs())
        .sqrt();
    assert_eq!(t0_bits, expected_acc.to_bits());
    assert_eq!(jit_dst.len(), t0_dst.len());
    for (j, t) in jit_dst.iter().zip(t0_dst.iter()) {
        assert_eq!(j.to_bits(), t.to_bits());
    }

    // 2. Quiet NaN element deopts cleanly to Tier-0 and preserves NaN result.
    let mut nan_src = src_vals[..8].to_vec();
    nan_src[5] = Value::from_f64(f64::NAN);
    let (t0_nan, _, _, _) = run_once(JitPolicy::Disabled, &dst_vals[..8], &nan_src, 0);
    let (jit_nan, _, jit_nan_exits, _) =
        run_once(JitPolicy::AllowNative, &dst_vals[..8], &nan_src, 0);
    assert_eq!(jit_nan_exits, expected_frame_exits(true));
    assert!(t0_nan.unwrap().as_f64().is_nan());
    assert!(jit_nan.unwrap().as_f64().is_nan());

    // 3. Out-of-bounds read (src shorter than dst) deopts at exact GetE PC,
    // raising IndexOutOfBounds while preserving earlier SetE writes [0..4).
    let (t0_oob, t0_part, _, _) = run_once(JitPolicy::Disabled, &dst_vals[..8], &src_vals[..4], 0);
    let (jit_oob, jit_part, jit_oob_exits, _) =
        run_once(JitPolicy::AllowNative, &dst_vals[..8], &src_vals[..4], 0);
    assert_eq!(jit_oob_exits, expected_frame_exits(true));
    assert!(matches!(t0_oob, Err(InterpreterError::IndexOutOfBounds { index: 4, length: 4 })));
    assert!(matches!(jit_oob, Err(InterpreterError::IndexOutOfBounds { index: 4, length: 4 })));
    for (j, t) in jit_part.iter().zip(t0_part.iter()) {
        assert_eq!(j.to_bits(), t.to_bits());
    }

    // Vary the cutoff on either side of loop-carried writes. Comparing just
    // the error kind misses an extra SetE performed before resuming Tier 0.
    for limit in [1, 16, 32, 49, 50, 51, 63, 64, 127, 255, 256, 257, 1024] {
        let (t0_fuel, t0_prefix, _, t0_count) =
            run_once(JitPolicy::Disabled, &dst_vals, &src_vals, limit);
        let (jit_fuel, jit_prefix, exits, jit_count) =
            run_once(JitPolicy::AllowNative, &dst_vals, &src_vals, limit);
        assert_eq!(exits.returned, 0);
        if limit >= 50 {
            assert_eq!(exits, expected_frame_exits(true), "limit={limit}");
        }
        assert_eq!(jit_count, t0_count, "limit={limit}");
        assert_eq!(jit_prefix.len(), t0_prefix.len());
        for (idx, (actual, expected)) in jit_prefix.iter().zip(&t0_prefix).enumerate() {
            assert_eq!(actual.to_bits(), expected.to_bits(), "limit={limit}, idx={idx}");
        }
        for result in [t0_fuel, jit_fuel] {
            assert!(matches!(result, Err(InterpreterError::InstructionLimitExceeded {
                count, limit: bound,
            }) if count == t0_count && bound == limit), "limit={limit}: {result:?}");
        }
    }

    // Also cover normal metered completion and a guard in a partially
    // executed block. In both cases the retired count is observable.
    for length in [4, 8] {
        let (plain, _, _, count) =
            run_once(JitPolicy::Disabled, &dst_vals[..8], &src_vals[..length], 512);
        let (native, _, exits, steps) =
            run_once(JitPolicy::AllowNative, &dst_vals[..8], &src_vals[..length], 512);
        assert_eq!(exits, expected_frame_exits(length == 4));
        assert_eq!(steps, count);
        if length == 4 {
            for result in [plain, native] {
                assert!(matches!(result,
                    Err(InterpreterError::IndexOutOfBounds { index: 4, length: 4 })));
            }
        } else {
            assert_eq!(plain.unwrap().to_bits(), native.unwrap().to_bits());
        }
    }
}

#[test]
fn checked_int_list_transform_and_48bit_boxing_deopt_match_tier0() {
    use verum_vbc::bytecode::encode_instructions_with_fixup;
    use verum_vbc::interpreter::{InterpreterConfig, InterpreterImage};
    use verum_vbc::serialize::serialize_interpreter_cache;
    use verum_vbc::types::{StringId, TypeId, TypeRef};
    use verum_vbc::Value;

    let mut m = VbcModule::new("jit_int_list_views".to_string());
    // scale_ints(xs: &mut List<Int>, factor: Int) -> Int
    let s0 = m.bytecode.len() as u32;
    let body = vec![
        I::Len { dst: Reg(2), arr: Reg(0), type_hint: 0 }, // n
        I::LoadSmallI { dst: Reg(3), value: 0 },           // i = 0
        I::LoadSmallI { dst: Reg(4), value: 0 },           // sum = 0
        // idx 3:
        I::CmpI { op: CompareOp::Lt, dst: Reg(5), a: Reg(3), b: Reg(2) },
        I::JmpNot { cond: Reg(5), offset: 8 },             // -> idx 12
        I::GetE { dst: Reg(6), arr: Reg(0), idx: Reg(3) },
        I::BinaryI { op: BinaryIntOp::Mul, dst: Reg(6), a: Reg(6), b: Reg(1) },
        I::SetE { arr: Reg(0), idx: Reg(3), value: Reg(6) },
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(4), a: Reg(4), b: Reg(6) },
        I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(3), src: Reg(3) },
        I::Jmp { offset: -7 },                             // -> idx 3
        I::Nop,
        // idx 12:
        I::Ret { value: Reg(4) },
    ];
    let l0 = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
    let mut d0 = FunctionDescriptor::new(m.intern_string("scale_ints"));
    d0.id = FunctionId(0);
    d0.params.push(ParamDescriptor {
        name: m.intern_string("xs"),
        type_ref: list_ref_type(TypeId::INT, true),
        type_name: StringId::EMPTY,
        is_mut: false,
        default: None,
    });
    d0.params.push(ParamDescriptor {
        name: m.intern_string("factor"),
        type_ref: TypeRef::Concrete(TypeId::INT),
        type_name: StringId::EMPTY,
        is_mut: false,
        default: None,
    });
    d0.return_type = TypeRef::Concrete(TypeId::INT);
    d0.register_count = 7;
    d0.bytecode_offset = s0;
    d0.bytecode_length = l0;
    m.add_function(d0);
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let vex = serialize_interpreter_cache(&mut m)
        .expect("serialize VEX1")
        .to_vec();

    // Inline ints AND 49-bit boxed int overflow (`1 << 46` * 4 = `1 << 48` > MAX_SMALL_INT)
    let cases: [(&[i64], i64); 2] = [
        (&[-100, -1, 0, 1, 42, 99999], -3),
        (&[1, 2, 1i64 << 46, 5], 4),
    ];
    for (vals, factor) in cases {
        let elems: Vec<Value> = vals.iter().map(|&x| Value::from_i64(x)).collect();
        let run = |policy: JitPolicy| {
            let mut cfg = InterpreterConfig::default();
            cfg.jit_policy = policy;
            cfg.count_instructions = false;
            let mut image = InterpreterImage::decode_cache(&vex).expect("decode VEX1");
            image.prepare_dispatch();
            let mut vm = image.instantiate(cfg).expect("instantiate");
            let list = alloc_test_list(&mut vm, &elems);
            let out = vm
                .execute_function_with_args(FunctionId(0), &[list, Value::from_i64(factor)])
                .unwrap()
                .as_i64();
            if policy == JitPolicy::AllowNative {
                let exits = vm.state.baseline_jit().map(|c| c.live_frame_exits()).unwrap_or_default();
                let overflow = vals.iter().any(|v| !Value::from_i64(v * factor).is_inline_int());
                assert_eq!(exits, expected_frame_exits(overflow));
            }
            let after: Vec<i64> = read_test_list(list).into_iter().map(|v| v.as_i64()).collect();
            (out, after)
        };
        let jit_pair = run(JitPolicy::AllowNative);
        let t0_pair = run(JitPolicy::Disabled);
        assert_eq!(jit_pair, t0_pair);
        let expected_sum: i64 = vals.iter().map(|&x| x * factor).sum();
        assert_eq!(t0_pair.0, expected_sum);
    }
}

#[test]
fn immutable_list_rejects_sete_and_readonly_ref_bails_to_tier0() {
    use verum_vbc::bytecode::encode_instructions_with_fixup;
    use verum_vbc::interpreter::{InterpreterConfig, InterpreterImage};
    use verum_vbc::jit::verify::verify_scalar_region;
    use verum_vbc::serialize::serialize_interpreter_cache;
    use verum_vbc::types::{StringId, TypeId, TypeRef};
    use verum_vbc::value::{Capabilities, ThinRef};
    use verum_vbc::Value;

    // Negative control 1: SetE on `&List<Int>` (immutable) is rejected statically.
    let mut m_immut = VbcModule::new("jit_immut_sete".to_string());
    let s0 = m_immut.bytecode.len() as u32;
    let body = vec![
        I::LoadSmallI { dst: Reg(1), value: 0 },
        I::LoadSmallI { dst: Reg(2), value: 7 },
        I::SetE { arr: Reg(0), idx: Reg(1), value: Reg(2) },
        I::Ret { value: Reg(2) },
    ];
    let l0 = encode_instructions_with_fixup(&body, &mut m_immut.bytecode) as u32;
    let mut d0 = FunctionDescriptor::new(m_immut.intern_string("bad_write"));
    d0.id = FunctionId(0);
    d0.params.push(ParamDescriptor {
        name: m_immut.intern_string("xs"),
        type_ref: list_ref_type(TypeId::INT, false),
        type_name: StringId::EMPTY,
        is_mut: false,
        default: None,
    });
    d0.return_type = TypeRef::Concrete(TypeId::INT);
    d0.register_count = 3;
    d0.bytecode_offset = s0;
    d0.bytecode_length = l0;
    m_immut.add_function(d0);
    m_immut.typed_facts = TypedExecutionFacts::derive_for_module(&m_immut);
    assert!(matches!(
        verify_scalar_region(&m_immut, FunctionId(0), &m_immut.typed_facts),
        Err(JitRejectReason::UnsupportedInstruction { .. })
    ));

    // Negative control 2: overwriting a borrowed ArrayView parameter register is rejected.
    let mut m_clobber = VbcModule::new("jit_clobber_view".to_string());
    let sc = m_clobber.bytecode.len() as u32;
    let clobber_body = vec![
        I::LoadSmallI { dst: Reg(0), value: 1 },
        I::Ret { value: Reg(0) },
    ];
    let lc = encode_instructions_with_fixup(&clobber_body, &mut m_clobber.bytecode) as u32;
    let mut dc = FunctionDescriptor::new(m_clobber.intern_string("clobber"));
    dc.id = FunctionId(0);
    dc.params.push(ParamDescriptor {
        name: m_clobber.intern_string("xs"),
        type_ref: list_ref_type(TypeId::INT, false),
        type_name: StringId::EMPTY,
        is_mut: false,
        default: None,
    });
    dc.return_type = TypeRef::Concrete(TypeId::INT);
    dc.register_count = 2;
    dc.bytecode_offset = sc;
    dc.bytecode_length = lc;
    m_clobber.add_function(dc);
    m_clobber.typed_facts = TypedExecutionFacts::derive_for_module(&m_clobber);
    assert!(matches!(
        verify_scalar_region(&m_clobber, FunctionId(0), &m_clobber.typed_facts),
        Err(JitRejectReason::UnsupportedInstruction { .. })
    ));

    // Negative control 3: passing a READ_ONLY ThinRef to a `&mut List<Int>` JIT function
    // fails `resolve_live_list_view` and delegates to Tier-0 without silently mutating memory.
    let mut m_mut = VbcModule::new("jit_ro_thinref".to_string());
    let sm = m_mut.bytecode.len() as u32;
    let lm = encode_instructions_with_fixup(&body, &mut m_mut.bytecode) as u32;
    let mut dm = FunctionDescriptor::new(m_mut.intern_string("mut_write"));
    dm.id = FunctionId(0);
    dm.params.push(ParamDescriptor {
        name: m_mut.intern_string("xs"),
        type_ref: list_ref_type(TypeId::INT, true),
        type_name: StringId::EMPTY,
        is_mut: false,
        default: None,
    });
    dm.return_type = TypeRef::Concrete(TypeId::INT);
    dm.register_count = 3;
    dm.bytecode_offset = sm;
    dm.bytecode_length = lm;
    m_mut.add_function(dm);
    m_mut.typed_facts = TypedExecutionFacts::derive_for_module(&m_mut);
    let vex_mut = serialize_interpreter_cache(&mut m_mut)
        .expect("serialize VEX1")
        .to_vec();

    let mut cfg = InterpreterConfig::default();
    cfg.jit_policy = JitPolicy::AllowNative;
    cfg.count_instructions = false;
    let mut image = InterpreterImage::decode_cache(&vex_mut).expect("decode VEX1");
    image.prepare_dispatch();
    let mut vm = image.instantiate(cfg).expect("instantiate");
    let list = alloc_test_list(&mut vm, &[Value::from_i64(42)]);
    let hdr = unsafe { &*(list.as_ptr::<verum_vbc::interpreter::ObjectHeader>()) };
    let ro_ref = Value::from_thin_ref(ThinRef::new(
        list.as_ptr::<u8>(),
        hdr.generation,
        hdr.epoch,
        Capabilities::READ_ONLY,
    ));
    assert!(vm.execute_function_with_args(FunctionId(0), &[ro_ref]).is_err());
    if NATIVE_LIST_HOST {
        let cache = vm.state.baseline_jit().unwrap();
        assert!(cache.arena_code_bytes() > 0);
        assert_eq!(cache.live_frame_exits(), Default::default());
    }
    // Read-only ThinRef must NOT have bypassed CBGR via native SetE.
    assert!(
        read_test_list(list)[0].as_i64() == 42,
        "READ_ONLY ThinRef must never mutate element via baseline JIT"
    );
}

#[cfg(feature = "codegen")]
#[test]
fn real_compiler_saxpy_list_view_compiles_and_matches_tier0() {
    use verum_fast_parser::FastParser;
    use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
    use verum_vbc::interpreter::{InterpreterConfig, InterpreterImage};
    use verum_vbc::jit::verify::verify_scalar_region;
    use verum_vbc::serialize::serialize_interpreter_cache;
    use verum_vbc::Value;

    let src = r#"
fn saxpy_step(dst: &mut List<Float>, src: &List<Float>, alpha: Float) -> Float {
    let n = dst.len();
    let mut i = 0;
    let mut acc = 0.0;
    while i < n {
        let v = dst[i] + alpha * src[i];
        dst[i] = v;
        if v < 0.0 {
            acc = acc - v;
        } else {
            acc = acc + v;
        }
        i += 1;
    }
    acc
}
"#;
    let ast = FastParser::new()
        .parse_module_str(src, verum_ast::FileId::new(1))
        .expect("parse Verum source");
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("saxpy_real").with_validation());
    let mut module = cg.compile_module(&ast).expect("compile VBC module");
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);

    let fid = module
        .find_function_by_name("saxpy_real.saxpy_step")
        .or_else(|| module.find_function_by_name("saxpy_step"))
        .expect("find saxpy_step");

    let region = verify_scalar_region(&module, fid, &module.typed_facts).unwrap_or_else(|e| {
        let desc = module.get_function(fid).unwrap();
        panic!(
            "real-compiler saxpy_step must verify for baseline JIT, got {e}; params={:?}, sem={:?}, fact={:?}",
            desc.params,
            desc.semantic_params,
            module.typed_facts.get(fid)
        )
    });
    assert_eq!(region.view_params.len(), 2);
    assert!(region.view_params[0].writable);
    assert!(!region.view_params[1].writable);

    let vex = serialize_interpreter_cache(&mut module)
        .expect("serialize VEX1")
        .to_vec();

    let dst_vals: Vec<Value> = (0..64)
        .map(|i| Value::from_f64((i as f64) * 0.1 - 3.0))
        .collect();
    let src_vals: Vec<Value> = (0..64)
        .map(|i| Value::from_f64(((i % 7) as f64) * 0.05 - 0.15))
        .collect();
    let alpha = Value::from_f64(0.25);

    let run = |policy: JitPolicy| {
        let mut cfg = InterpreterConfig::default();
        cfg.jit_policy = policy;
        cfg.timeout_ms = 0;
        cfg.max_instructions = 0;
        cfg.count_instructions = false;
        cfg.max_instructions = 0;
        cfg.count_instructions = false;
        let mut image = InterpreterImage::decode_cache(&vex).expect("decode VEX1");
        image.prepare_dispatch();
        let mut vm = image.instantiate(cfg).expect("instantiate");
        let dl = alloc_test_list(&mut vm, &dst_vals);
        let sl = alloc_test_list(&mut vm, &src_vals);
        let out = vm
            .execute_function_with_args(fid, &[dl, sl, alpha])
            .unwrap()
            .as_f64()
            .to_bits();
        if policy == JitPolicy::AllowNative {
            let exits = vm.state.baseline_jit().map(|c| c.live_frame_exits()).unwrap_or_default();
            assert_eq!(exits, expected_frame_exits(false));
        }
        let mutated: Vec<u64> = read_test_list(dl).into_iter().map(|v| v.to_bits()).collect();
        (out, mutated)
    };

    assert_eq!(run(JitPolicy::AllowNative), run(JitPolicy::Disabled));
}

#[cfg(feature = "codegen")]
fn alloc_test_fixed_array(
    vm: &mut verum_vbc::interpreter::Interpreter,
    elems: &[verum_vbc::Value],
) -> verum_vbc::Value {
    use verum_vbc::types::TypeId;
    use verum_vbc::Value;
    let obj = vm
        .state
        .heap
        .alloc_array(TypeId::ARRAY, elems.len())
        .unwrap();
    unsafe {
        let base = (obj.as_ptr() as *mut u8).add(verum_vbc::interpreter::OBJECT_HEADER_SIZE)
            as *mut Value;
        for (i, &v) in elems.iter().enumerate() {
            base.add(i).write(v);
        }
    }
    Value::from_ptr(obj.as_ptr() as *mut u8)
}

#[cfg(feature = "codegen")]
fn read_test_fixed_array(arr: verum_vbc::Value, len: usize) -> Vec<verum_vbc::Value> {
    use verum_vbc::Value;
    unsafe {
        let base = arr
            .as_ptr::<u8>()
            .add(verum_vbc::interpreter::OBJECT_HEADER_SIZE) as *const Value;
        (0..len).map(|i| base.add(i).read()).collect()
    }
}

fn alloc_test_record(
    vm: &mut verum_vbc::interpreter::Interpreter,
    type_id: verum_vbc::types::TypeId,
    fields: &[verum_vbc::Value],
) -> verum_vbc::Value {
    use verum_vbc::Value;
    let obj = vm
        .state
        .heap
        .alloc(type_id, fields.len() * std::mem::size_of::<Value>())
        .unwrap();
    unsafe {
        let base = (obj.as_ptr() as *mut u8).add(verum_vbc::interpreter::OBJECT_HEADER_SIZE)
            as *mut Value;
        for (i, &v) in fields.iter().enumerate() {
            base.add(i).write(v);
        }
    }
    Value::from_ptr(obj.as_ptr() as *mut u8)
}

#[cfg(feature = "codegen")]
fn read_test_record(rec: verum_vbc::Value, field_count: usize) -> Vec<verum_vbc::Value> {
    use verum_vbc::Value;
    unsafe {
        let base = rec
            .as_ptr::<u8>()
            .add(verum_vbc::interpreter::OBJECT_HEADER_SIZE) as *const Value;
        (0..field_count).map(|i| base.add(i).read()).collect()
    }
}

#[cfg(feature = "codegen")]
#[test]
fn real_compiler_fixed_array_and_density7_record_views_match_tier0() {
    use verum_fast_parser::FastParser;
    use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
    use verum_vbc::interpreter::{InterpreterConfig, InterpreterError, InterpreterImage};
    use verum_vbc::jit::verify::{verify_scalar_region, ArrayElemKind, ViewKind};
    use verum_vbc::serialize::serialize_interpreter_cache;
    use verum_vbc::value::{Capabilities, ThinRef};
    use verum_vbc::Value;

    let src = r#"
type Density7 is {
    re: [Float; 49],
    im: [Float; 49],
};

fn dot_fixed(a: &[Float; 49], b: &[Float; 49]) -> Float {
    let mut sum = 0.0;
    let mut i = 0;
    while i < 49 {
        sum = sum + a[i] * b[i];
        i += 1;
    }
    sum
}

fn scale_fixed_mut(dst: &mut [Float; 49], alpha: Float) -> Float {
    let mut acc = 0.0;
    let mut i = 0;
    while i < 49 {
        let v = dst[i] * alpha;
        dst[i] = v;
        acc = acc + v;
        i += 1;
    }
    acc
}

fn density7_purity(d: &Density7) -> Float {
    let mut sum = 0.0;
    let mut i = 0;
    while i < 49 {
        let r = d.re[i];
        let im = d.im[i];
        sum = sum + r * r + im * im;
        i += 1;
    }
    sum
}

fn density7_scale_re(d: &mut Density7, alpha: Float) -> Float {
    let mut acc = 0.0;
    let mut i = 0;
    while i < 49 {
        let v = d.re[i] * alpha;
        d.re[i] = v;
        acc = acc + v;
        i += 1;
    }
    acc
}
"#;
    let ast = FastParser::new()
        .parse_module_str(src, verum_ast::FileId::new(1))
        .expect("parse Verum source");
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("density7_real").with_validation());
    let mut module = cg.compile_module(&ast).expect("compile VBC module");
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);

    let find_fn = |name: &str| {
        module
            .find_function_by_name(&format!("density7_real.{name}"))
            .or_else(|| module.find_function_by_name(name))
            .unwrap_or_else(|| panic!("missing function {name}"))
    };
    let dot_id = find_fn("dot_fixed");
    let scale_id = find_fn("scale_fixed_mut");
    let purity_id = find_fn("density7_purity");
    let scale_re_id = find_fn("density7_scale_re");

    // Verify all four functions admit into baseline JIT with exact expected ViewKinds.
    let dot_reg = verify_scalar_region(&module, dot_id, &module.typed_facts).unwrap_or_else(|e| {
        let desc = module.get_function(dot_id).unwrap();
        panic!("dot_fixed must verify: {e}; params={:?}, sem={:?}", desc.params, desc.semantic_params)
    });
    assert_eq!(dot_reg.view_params.len(), 2);
    assert_eq!(
        dot_reg.view_params[0].kind,
        ViewKind::FixedArray { elem: ArrayElemKind::Float, length: 49 }
    );
    assert!(!dot_reg.view_params[0].writable);

    let scale_reg = verify_scalar_region(&module, scale_id, &module.typed_facts)
        .expect("scale_fixed_mut must verify");
    assert_eq!(scale_reg.view_params.len(), 1);
    assert!(scale_reg.view_params[0].writable);

    let purity_reg = verify_scalar_region(&module, purity_id, &module.typed_facts).unwrap_or_else(|e| {
        let desc = module.get_function(purity_id).unwrap();
        panic!("density7_purity must verify: {e}; params={:?}, sem={:?}", desc.params, desc.semantic_params)
    });
    assert_eq!(purity_reg.view_params.len(), 3);
    let ViewKind::Record { type_id: density_tid, field_count: 2 } = purity_reg.view_params[0].kind else {
        panic!("expected Record view for Density7, got {:?}", purity_reg.view_params[0].kind);
    };
    assert!(!purity_reg.view_params[0].writable);
    assert!(matches!(
        purity_reg.view_params[1].kind,
        ViewKind::RecordFieldArray { owner_view_idx: 0, fixed_len: Some(49), elem: ArrayElemKind::Float, .. }
    ));
    assert!(matches!(
        purity_reg.view_params[2].kind,
        ViewKind::RecordFieldArray { owner_view_idx: 0, fixed_len: Some(49), elem: ArrayElemKind::Float, .. }
    ));

    let scale_re_reg = verify_scalar_region(&module, scale_re_id, &module.typed_facts)
        .expect("density7_scale_re must verify");
    assert_eq!(scale_re_reg.view_params.len(), 2);
    assert!(scale_re_reg.view_params[0].writable);
    assert!(scale_re_reg.view_params[1].writable);

    let vex = serialize_interpreter_cache(&mut module)
        .expect("serialize VEX1")
        .to_vec();

    let re_vals: Vec<Value> = (0..49)
        .map(|i| Value::from_f64(((i as f64) * 0.125) - 2.0))
        .collect();
    let im_vals: Vec<Value> = (0..49)
        .map(|i| Value::from_f64((((i % 7) as f64) * 0.25) - 0.75))
        .collect();
    let alpha = Value::from_f64(1.5);

    // 1. dot_fixed parity + wrong-length bailout
    let run_dot = |policy: JitPolicy, a_slice: &[Value], b_slice: &[Value]| {
        let mut cfg = InterpreterConfig::default();
        cfg.jit_policy = policy;
        cfg.timeout_ms = 0;
        cfg.max_instructions = 0;
        cfg.count_instructions = false;
        let mut img = InterpreterImage::decode_cache(&vex).expect("decode");
        img.prepare_dispatch();
        let mut vm = img.instantiate(cfg).expect("instantiate");
        let a = alloc_test_fixed_array(&mut vm, a_slice);
        let b = alloc_test_fixed_array(&mut vm, b_slice);
        let out = vm.execute_function_with_args(dot_id, &[a, b]);
        let exits = vm.state.baseline_jit().map(|c| c.live_frame_exits()).unwrap_or_default();
        (out.map(|v| v.as_f64().to_bits()), exits)
    };
    let (jit_dot, dot_exits) = run_dot(JitPolicy::AllowNative, &re_vals, &im_vals);
    let (t0_dot, _) = run_dot(JitPolicy::Disabled, &re_vals, &im_vals);
    assert_eq!(dot_exits, expected_frame_exits(false));
    assert_eq!(jit_dot.unwrap(), t0_dot.unwrap());
    // Wrong array length (48 != 49) must bail to Tier-0 with 0 native completions.
    let (wrong_len_res, wrong_len_exits) = run_dot(JitPolicy::AllowNative, &re_vals[..48], &im_vals);
    assert_eq!(wrong_len_exits, Default::default());
    assert!(matches!(wrong_len_res, Err(InterpreterError::IndexOutOfBounds { index: 48, length: 48 })));

    // 2. density7_purity normal + quiet-NaN deopt parity
    let run_purity = |policy: JitPolicy, r_vals: &[Value], i_vals: &[Value]| {
        let mut cfg = InterpreterConfig::default();
        cfg.jit_policy = policy;
        cfg.timeout_ms = 0;
        cfg.max_instructions = 0;
        cfg.count_instructions = false;
        let mut img = InterpreterImage::decode_cache(&vex).expect("decode");
        img.prepare_dispatch();
        let mut vm = img.instantiate(cfg).expect("instantiate");
        let ra = alloc_test_fixed_array(&mut vm, r_vals);
        let ia = alloc_test_fixed_array(&mut vm, i_vals);
        let rec = alloc_test_record(&mut vm, density_tid, &[ra, ia]);
        let out = vm.execute_function_with_args(purity_id, &[rec]).unwrap().as_f64();
        let exits = vm.state.baseline_jit().map(|c| c.live_frame_exits()).unwrap_or_default();
        (out, exits)
    };
    let (jit_p, p_exits) = run_purity(JitPolicy::AllowNative, &re_vals, &im_vals);
    let (t0_p, _) = run_purity(JitPolicy::Disabled, &re_vals, &im_vals);
    assert_eq!(p_exits, expected_frame_exits(false));
    assert_eq!(jit_p.to_bits(), t0_p.to_bits());

    let mut nan_re = re_vals.clone();
    nan_re[17] = Value::from_f64(f64::NAN);
    let (jit_nan_p, nan_exits) = run_purity(JitPolicy::AllowNative, &nan_re, &im_vals);
    let (t0_nan_p, _) = run_purity(JitPolicy::Disabled, &nan_re, &im_vals);
    assert_eq!(nan_exits, expected_frame_exits(true));
    assert!(jit_nan_p.is_nan() && t0_nan_p.is_nan());

    // 3. density7_scale_re normal + metered max_instructions cutoffs + READ_ONLY ThinRef bailout
    let run_scale_re = |policy: JitPolicy, max_instr: u64, ro_ref: bool| {
        let mut cfg = InterpreterConfig::default();
        cfg.jit_policy = policy;
        cfg.timeout_ms = 0;
        cfg.max_instructions = max_instr;
        cfg.count_instructions = false;
        let mut img = InterpreterImage::decode_cache(&vex).expect("decode");
        img.prepare_dispatch();
        let mut vm = img.instantiate(cfg).expect("instantiate");
        let ra = alloc_test_fixed_array(&mut vm, &re_vals);
        let ia = alloc_test_fixed_array(&mut vm, &im_vals);
        let rec = alloc_test_record(&mut vm, density_tid, &[ra, ia]);
        let arg = if ro_ref {
            let hdr = unsafe { &*(rec.as_ptr::<verum_vbc::interpreter::ObjectHeader>()) };
            Value::from_thin_ref(ThinRef::new(
                rec.as_ptr::<u8>(),
                hdr.generation,
                hdr.epoch,
                Capabilities::READ_ONLY,
            ))
        } else {
            rec
        };
        let out = vm.execute_function_with_args(scale_re_id, &[arg, alpha]);
        let exits = vm.state.baseline_jit().map(|c| c.live_frame_exits()).unwrap_or_default();
        let after: Vec<u64> = read_test_fixed_array(ra, 49)
            .into_iter()
            .map(|v| v.to_bits())
            .collect();
        (out, after, exits, vm.state.global_instruction_count)
    };
    let (jit_sr, jit_sr_after, sr_exits, _) = run_scale_re(JitPolicy::AllowNative, 0, false);
    let (t0_sr, t0_sr_after, _, _) = run_scale_re(JitPolicy::Disabled, 0, false);
    assert_eq!(sr_exits, expected_frame_exits(false));
    assert_eq!(jit_sr.unwrap().as_f64().to_bits(), t0_sr.unwrap().as_f64().to_bits());
    assert_eq!(jit_sr_after, t0_sr_after);

    for limit in [1, 17, 40, 80, 200] {
        let (t0_r, t0_a, _, t0_c) = run_scale_re(JitPolicy::Disabled, limit, false);
        let (jit_r, jit_a, exits, jit_c) = run_scale_re(JitPolicy::AllowNative, limit, false);
        assert_eq!(exits.returned, 0);
        assert_eq!(jit_c, t0_c, "limit={limit}");
        assert_eq!(jit_a, t0_a, "limit={limit}");
        assert!(matches!(t0_r, Err(InterpreterError::InstructionLimitExceeded { .. })));
        assert!(matches!(jit_r, Err(InterpreterError::InstructionLimitExceeded { .. })));
    }

    let (_, ro_after, ro_exits, _) = run_scale_re(JitPolicy::AllowNative, 0, true);
    assert_eq!(ro_exits, Default::default());
    // Unmutated if Tier-0 rejects write or exact Tier-0 parity; crucially never entered native JIT.
    let (_, t0_ro_after, _, _) = run_scale_re(JitPolicy::Disabled, 0, true);
    assert_eq!(ro_after, t0_ro_after);

    // 4. scale_fixed_mut parity + READ_ONLY ThinRef bailout
    let run_scale_fixed = |policy: JitPolicy, ro_ref: bool| {
        let mut cfg = InterpreterConfig::default();
        cfg.jit_policy = policy;
        cfg.timeout_ms = 0;
        cfg.max_instructions = 0;
        cfg.count_instructions = false;
        let mut img = InterpreterImage::decode_cache(&vex).expect("decode");
        img.prepare_dispatch();
        let mut vm = img.instantiate(cfg).expect("instantiate");
        let arr = alloc_test_fixed_array(&mut vm, &re_vals);
        let arg = if ro_ref {
            let hdr = unsafe { &*(arr.as_ptr::<verum_vbc::interpreter::ObjectHeader>()) };
            Value::from_thin_ref(ThinRef::new(
                arr.as_ptr::<u8>(),
                hdr.generation,
                hdr.epoch,
                Capabilities::READ_ONLY,
            ))
        } else {
            arr
        };
        let out = vm.execute_function_with_args(scale_id, &[arg, alpha]);
        let exits = vm.state.baseline_jit().map(|c| c.live_frame_exits()).unwrap_or_default();
        let after: Vec<u64> = read_test_fixed_array(arr, 49)
            .into_iter()
            .map(|v| v.to_bits())
            .collect();
        (out, after, exits)
    };
    let (jit_sf, jit_sf_after, sf_exits) = run_scale_fixed(JitPolicy::AllowNative, false);
    let (t0_sf, t0_sf_after, _) = run_scale_fixed(JitPolicy::Disabled, false);
    assert_eq!(sf_exits, expected_frame_exits(false));
    assert_eq!(jit_sf.unwrap().as_f64().to_bits(), t0_sf.unwrap().as_f64().to_bits());
    assert_eq!(jit_sf_after, t0_sf_after);

    let (ro_sf_res, ro_sf_after, ro_sf_exits) = run_scale_fixed(JitPolicy::AllowNative, true);
    assert_eq!(ro_sf_exits, Default::default());
    assert!(ro_sf_res.is_err());
    let orig_bits: Vec<u64> = re_vals.iter().map(|v| v.to_bits()).collect();
    assert_eq!(ro_sf_after, orig_bits);

    // 5. Real Verum `main()` allocating `Density7 { re: [0.0; 49], im: [0.0; 49] }`
    // (lowered via `NewList` + `ListPush`) and passing `&mut d` / `&d` via
    // `RefLocal` / `Ref` must enter native JIT on BOTH calls and match Tier-0.
    let e2e_src = r#"
type Density7 is {
    re: [Float; 49],
    im: [Float; 49],
};

fn density7_purity(d: &Density7) -> Float {
    let mut sum = 0.0;
    let mut i = 0;
    while i < 49 {
        let r = d.re[i];
        let im = d.im[i];
        sum = sum + r * r + im * im;
        i += 1;
    }
    sum
}

fn density7_scale_re(d: &mut Density7, alpha: Float) -> Float {
    let mut acc = 0.0;
    let mut i = 0;
    while i < 49 {
        let v = d.re[i] * alpha;
        d.re[i] = v;
        acc = acc + v;
        i += 1;
    }
    acc
}

fn run_e2e() -> Float {
    let mut d = Density7 {
        re: [0.5; 49],
        im: [-0.25; 49],
    };
    let s1 = density7_scale_re(&mut d, 2.0);
    let s2 = density7_purity(&d);
    s1 + s2
}
"#;
    let e2e_ast = FastParser::new()
        .parse_module_str(e2e_src, verum_ast::FileId::new(2))
        .expect("parse e2e Density7");
    let mut e2e_cg = VbcCodegen::with_config(CodegenConfig::new("density7_e2e").with_validation());
    let mut e2e_mod = e2e_cg.compile_module(&e2e_ast).expect("compile e2e Density7");
    e2e_mod.typed_facts = TypedExecutionFacts::derive_for_module(&e2e_mod);
    let run_e2e_id = e2e_mod
        .find_function_by_name("density7_e2e.run_e2e")
        .or_else(|| e2e_mod.find_function_by_name("run_e2e"))
        .expect("find run_e2e");
    let e2e_vex = serialize_interpreter_cache(&mut e2e_mod)
        .expect("serialize e2e VEX1")
        .to_vec();

    let run_e2e = |policy: JitPolicy| {
        let mut cfg = InterpreterConfig::default();
        cfg.jit_policy = policy;
        cfg.timeout_ms = 0;
        cfg.max_instructions = 0;
        cfg.count_instructions = false;
        let mut img = InterpreterImage::decode_cache(&e2e_vex).expect("decode e2e");
        img.prepare_dispatch();
        let mut vm = img.instantiate(cfg).expect("instantiate e2e");
        let out = vm.execute_function(run_e2e_id).unwrap().as_f64().to_bits();
        let exits = vm
            .state
            .baseline_jit()
            .map(|c| c.live_frame_exits())
            .unwrap_or_default();
        (out, exits)
    };
    let (jit_e2e, e2e_exits) = run_e2e(JitPolicy::AllowNative);
    let (t0_e2e, _) = run_e2e(JitPolicy::Disabled);
    assert_eq!(jit_e2e, t0_e2e);
    if NATIVE_LIST_HOST {
        assert_eq!(
            e2e_exits,
            verum_vbc::jit::LiveFrameExits {
                returned: 2,
                deoptimized: 0,
            },
            "both density7_scale_re(&mut d, ..) and density7_purity(&d) on [val; 49] repeat-literal backing must return natively"
        );
    }
}

#[cfg(feature = "codegen")]
#[test]
fn real_compiler_record_scalar_getf_setf_and_negative_controls() {
    use verum_fast_parser::FastParser;
    use verum_vbc::bytecode::encode_instructions_with_fixup;
    use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
    use verum_vbc::interpreter::{InterpreterConfig, InterpreterError, InterpreterImage};
    use verum_vbc::jit::verify::{verify_scalar_region, ViewKind};
    use verum_vbc::serialize::serialize_interpreter_cache;
    use verum_vbc::types::{CbgrTier, Mutability, StringId, TypeId, TypeRef};
    use verum_vbc::value::{Capabilities, ThinRef};
    use verum_vbc::Value;

    let src = r#"
type Particle is {
    x: Float,
    count: Int,
    active: Bool,
};

fn step_particle(p: &mut Particle, dt: Float, steps: Int) -> Float {
    let mut i = 0;
    while i < steps {
        if p.active {
            p.x = p.x + dt;
            p.count = p.count + 1;
        } else {
            p.x = p.x - dt * 0.5;
        }
        p.active = !p.active;
        i += 1;
    }
    p.x
}

fn read_particle(p: &Particle) -> Float {
    if p.active {
        p.x + (p.count as Float)
    } else {
        -p.x
    }
}
"#;
    let ast = FastParser::new()
        .parse_module_str(src, verum_ast::FileId::new(1))
        .expect("parse Verum source");
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("particle_real").with_validation());
    let mut module = cg.compile_module(&ast).expect("compile VBC module");
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);

    let find_fn = |name: &str| {
        module
            .find_function_by_name(&format!("particle_real.{name}"))
            .or_else(|| module.find_function_by_name(name))
            .unwrap_or_else(|| panic!("missing function {name}"))
    };
    let step_id = find_fn("step_particle");
    let read_id = find_fn("read_particle");

    let step_reg = verify_scalar_region(&module, step_id, &module.typed_facts).unwrap_or_else(|e| {
        let desc = module.get_function(step_id).unwrap();
        panic!("step_particle must verify: {e}; params={:?}, sem={:?}", desc.params, desc.semantic_params)
    });
    assert_eq!(step_reg.view_params.len(), 1);
    let ViewKind::Record { type_id: particle_tid, field_count: 3 } = step_reg.view_params[0].kind else {
        panic!("expected Record view for Particle");
    };
    assert!(step_reg.view_params[0].writable);

    let read_reg = verify_scalar_region(&module, read_id, &module.typed_facts)
        .expect("read_particle must verify");
    assert_eq!(read_reg.view_params.len(), 1);
    assert!(!read_reg.view_params[0].writable);

    let vex = serialize_interpreter_cache(&mut module)
        .expect("serialize VEX1")
        .to_vec();

    let run_step = |policy: JitPolicy, x0: f64, c0: i64, a0: bool, steps: i64, max_instr: u64, ro_ref: bool, wrong_tid: bool| {
        let mut cfg = InterpreterConfig::default();
        cfg.jit_policy = policy;
        cfg.timeout_ms = 0;
        cfg.max_instructions = max_instr;
        cfg.count_instructions = false;
        let mut img = InterpreterImage::decode_cache(&vex).expect("decode");
        img.prepare_dispatch();
        let mut vm = img.instantiate(cfg).expect("instantiate");
        let tid = if wrong_tid { TypeId(particle_tid.0 + 77) } else { particle_tid };
        let rec = alloc_test_record(
            &mut vm,
            tid,
            &[Value::from_f64(x0), Value::from_i64(c0), Value::from_bool(a0)],
        );
        let arg = if ro_ref {
            let hdr = unsafe { &*(rec.as_ptr::<verum_vbc::interpreter::ObjectHeader>()) };
            Value::from_thin_ref(ThinRef::new(
                rec.as_ptr::<u8>(),
                hdr.generation,
                hdr.epoch,
                Capabilities::READ_ONLY,
            ))
        } else {
            rec
        };
        let out = vm.execute_function_with_args(step_id, &[arg, Value::from_f64(0.25), Value::from_i64(steps)]);
        let exits = vm.state.baseline_jit().map(|c| c.live_frame_exits()).unwrap_or_default();
        let fields: Vec<u64> = read_test_record(rec, 3).into_iter().map(|v| v.to_bits()).collect();
        (out, fields, exits, vm.state.global_instruction_count)
    };

    // 1. Exact normal parity on Float + Int + Bool record mutations.
    let (jit_res, jit_fields, exits, _) = run_step(JitPolicy::AllowNative, 1.5, 10, true, 15, 0, false, false);
    let (t0_res, t0_fields, _, _) = run_step(JitPolicy::Disabled, 1.5, 10, true, 15, 0, false, false);
    assert_eq!(exits, expected_frame_exits(false));
    assert_eq!(jit_res.unwrap().as_f64().to_bits(), t0_res.unwrap().as_f64().to_bits());
    assert_eq!(jit_fields, t0_fields);

    // 2. 49-bit int overflow on p.count triggers clean deopt to Tier-0 with exact parity.
    let near_max = (1i64 << 47) - 3;
    let (jit_ovf, jit_ovf_f, ovf_exits, _) = run_step(JitPolicy::AllowNative, 0.0, near_max, true, 10, 0, false, false);
    let (t0_ovf, t0_ovf_f, _, _) = run_step(JitPolicy::Disabled, 0.0, near_max, true, 10, 0, false, false);
    assert_eq!(ovf_exits, expected_frame_exits(true));
    assert_eq!(jit_ovf.unwrap().as_f64().to_bits(), t0_ovf.unwrap().as_f64().to_bits());
    assert_eq!(jit_ovf_f.len(), t0_ovf_f.len());
    // Note: boxed-int pointer addresses differ across VMs; compare logical values.
    assert_eq!(jit_ovf_f[0], t0_ovf_f[0]);
    assert_eq!(jit_ovf_f[2], t0_ovf_f[2]);

    // 3. Quiet NaN on p.x deopts cleanly to Tier-0.
    let (jit_nan, _, nan_exits, _) = run_step(JitPolicy::AllowNative, f64::NAN, 0, true, 3, 0, false, false);
    assert_eq!(nan_exits, expected_frame_exits(true));
    assert!(jit_nan.unwrap().as_f64().is_nan());

    // 4. Metered step-limit parity.
    for limit in [1, 15, 35, 70] {
        let (t0_l, t0_lf, _, t0_c) = run_step(JitPolicy::Disabled, 1.5, 10, true, 15, limit, false, false);
        let (jit_l, jit_lf, l_exits, jit_c) = run_step(JitPolicy::AllowNative, 1.5, 10, true, 15, limit, false, false);
        assert_eq!(l_exits.returned, 0);
        assert_eq!(jit_c, t0_c, "limit={limit}");
        assert_eq!(jit_lf, t0_lf, "limit={limit}");
        assert!(matches!(t0_l, Err(InterpreterError::InstructionLimitExceeded { .. })));
        assert!(matches!(jit_l, Err(InterpreterError::InstructionLimitExceeded { .. })));
    }

    // 5. READ_ONLY ThinRef & wrong TypeId bail out before native execution.
    let (ro_res, ro_fields, ro_exits, _) = run_step(JitPolicy::AllowNative, 1.5, 10, true, 5, 0, true, false);
    assert_eq!(ro_exits, Default::default());
    assert!(ro_res.is_err());
    assert_eq!(
        ro_fields,
        vec![Value::from_f64(1.5).to_bits(), Value::from_i64(10).to_bits(), Value::from_bool(true).to_bits()]
    );

    let (_, _, wt_exits, _) = run_step(JitPolicy::AllowNative, 1.5, 10, true, 5, 0, false, true);
    assert_eq!(wt_exits, Default::default());

    // 6. Static negative controls:
    // (a) SetF on immutable &Particle rejected.
    let mut m_immut = module.clone();
    let s_im = m_immut.bytecode.len() as u32;
    let body_im = vec![
        I::LoadF { dst: Reg(1), value: 3.0 },
        I::SetF { obj: Reg(0), field_idx: 0, value: Reg(1) },
        I::Ret { value: Reg(1) },
    ];
    let l_im = encode_instructions_with_fixup(&body_im, &mut m_immut.bytecode) as u32;
    let bad_fid = FunctionId(m_immut.functions.len() as u32);
    let mut d_im = FunctionDescriptor::new(m_immut.intern_string("bad_immut_setf"));
    d_im.id = bad_fid;
    d_im.params.push(ParamDescriptor {
        name: m_immut.intern_string("p"),
        type_ref: TypeRef::Reference {
            inner: Box::new(TypeRef::Concrete(particle_tid)),
            mutability: Mutability::Immutable,
            tier: CbgrTier::Tier0,
        },
        type_name: StringId::EMPTY,
        is_mut: false,
        default: None,
    });
    d_im.return_type = TypeRef::Concrete(TypeId::FLOAT);
    d_im.register_count = 2;
    d_im.bytecode_offset = s_im;
    d_im.bytecode_length = l_im;
    m_immut.add_function(d_im);
    m_immut.typed_facts = TypedExecutionFacts::derive_for_module(&m_immut);
    assert!(matches!(
        verify_scalar_region(&m_immut, bad_fid, &m_immut.typed_facts),
        Err(JitRejectReason::UnsupportedInstruction { .. })
    ));

    // (b) &unsafe Particle (CbgrTier::Tier2) rejected at parameter classification.
    let mut m_unsafe = module.clone();
    let s_un = m_unsafe.bytecode.len() as u32;
    let body_un = vec![
        I::GetF { dst: Reg(1), obj: Reg(0), field_idx: 0 },
        I::Ret { value: Reg(1) },
    ];
    let l_un = encode_instructions_with_fixup(&body_un, &mut m_unsafe.bytecode) as u32;
    let un_fid = FunctionId(m_unsafe.functions.len() as u32);
    let mut d_un = FunctionDescriptor::new(m_unsafe.intern_string("bad_unsafe_ref"));
    d_un.id = un_fid;
    d_un.params.push(ParamDescriptor {
        name: m_unsafe.intern_string("p"),
        type_ref: TypeRef::Reference {
            inner: Box::new(TypeRef::Concrete(particle_tid)),
            mutability: Mutability::Immutable,
            tier: CbgrTier::Tier2,
        },
        type_name: StringId::EMPTY,
        is_mut: false,
        default: None,
    });
    d_un.return_type = TypeRef::Concrete(TypeId::FLOAT);
    d_un.register_count = 2;
    d_un.bytecode_offset = s_un;
    d_un.bytecode_length = l_un;
    m_unsafe.add_function(d_un);
    m_unsafe.typed_facts = TypedExecutionFacts::derive_for_module(&m_unsafe);
    assert!(matches!(
        verify_scalar_region(&m_unsafe, un_fid, &m_unsafe.typed_facts),
        Err(JitRejectReason::UnsupportedValueRep { .. })
    ));
}

#[test]
fn math_extended_sqrt_and_abs_f64_parity_and_rejection() {
    use verum_vbc::bytecode::encode_instructions_with_fixup;
    use verum_vbc::instruction::MathSubOpcode;
    use verum_vbc::interpreter::{InterpreterConfig, InterpreterImage};
    use verum_vbc::jit::verify::verify_scalar_region;
    use verum_vbc::serialize::serialize_interpreter_cache;
    use verum_vbc::types::{StringId, TypeId, TypeRef};
    use verum_vbc::Value;

    let mut m = VbcModule::new("math_ext_f64".to_string());

    // fn 0: sqrt_abs(x: Float) -> Float = sqrt_f64(abs_f64(x)) via MathExtended
    let s0 = m.bytecode.len() as u32;
    let b0 = vec![
        I::MathExtended {
            sub_op: MathSubOpcode::AbsF64 as u8,
            operands: vec![1, 0],
        },
        I::MathExtended {
            sub_op: MathSubOpcode::SqrtF64 as u8,
            operands: vec![2, 1],
        },
        I::Ret { value: Reg(2) },
    ];
    let l0 = encode_instructions_with_fixup(&b0, &mut m.bytecode) as u32;
    let mut d0 = FunctionDescriptor::new(m.intern_string("sqrt_abs"));
    d0.id = FunctionId(0);
    d0.has_source_body = true;
    d0.intrinsic_name = Some(m.intern_string("sqrt_f64"));
    d0.params.push(ParamDescriptor {
        name: m.intern_string("x"),
        type_ref: TypeRef::Concrete(TypeId::FLOAT),
        type_name: StringId::EMPTY,
        is_mut: false,
        default: None,
    });
    d0.return_type = TypeRef::Concrete(TypeId::FLOAT);
    d0.register_count = 3;
    d0.bytecode_offset = s0;
    d0.bytecode_length = l0;
    m.add_function(d0);

    // fn 1: abs_only(x: Float) -> Float via MathExtended::AbsF64 (check -0.0 -> +0.0)
    let s1 = m.bytecode.len() as u32;
    let b1 = vec![
        I::MathExtended {
            sub_op: MathSubOpcode::AbsF64 as u8,
            operands: vec![1, 0],
        },
        I::Ret { value: Reg(1) },
    ];
    let l1 = encode_instructions_with_fixup(&b1, &mut m.bytecode) as u32;
    let mut d1 = FunctionDescriptor::new(m.intern_string("abs_only"));
    d1.id = FunctionId(1);
    d1.has_source_body = true;
    d1.params.push(ParamDescriptor {
        name: m.intern_string("x"),
        type_ref: TypeRef::Concrete(TypeId::FLOAT),
        type_name: StringId::EMPTY,
        is_mut: false,
        default: None,
    });
    d1.return_type = TypeRef::Concrete(TypeId::FLOAT);
    d1.register_count = 2;
    d1.bytecode_offset = s1;
    d1.bytecode_length = l1;
    m.add_function(d1);

    // fn 2: negative control — unsupported MathSubOpcode::SinF64 rejected
    let s2 = m.bytecode.len() as u32;
    let b2 = vec![
        I::MathExtended {
            sub_op: MathSubOpcode::SinF64 as u8,
            operands: vec![1, 0],
        },
        I::Ret { value: Reg(1) },
    ];
    let l2 = encode_instructions_with_fixup(&b2, &mut m.bytecode) as u32;
    let mut d2 = FunctionDescriptor::new(m.intern_string("sin_bad"));
    d2.id = FunctionId(2);
    d2.has_source_body = true;
    d2.params.push(ParamDescriptor {
        name: m.intern_string("x"),
        type_ref: TypeRef::Concrete(TypeId::FLOAT),
        type_name: StringId::EMPTY,
        is_mut: false,
        default: None,
    });
    d2.return_type = TypeRef::Concrete(TypeId::FLOAT);
    d2.register_count = 2;
    d2.bytecode_offset = s2;
    d2.bytecode_length = l2;
    m.add_function(d2);

    // fn 3: negative control — trailing extra byte on SqrtF64 rejected
    let s3 = m.bytecode.len() as u32;
    let b3 = vec![
        I::MathExtended {
            sub_op: MathSubOpcode::SqrtF64 as u8,
            operands: vec![1, 0, 99],
        },
        I::Ret { value: Reg(1) },
    ];
    let l3 = encode_instructions_with_fixup(&b3, &mut m.bytecode) as u32;
    let mut d3 = FunctionDescriptor::new(m.intern_string("sqrt_trailing_bad"));
    d3.id = FunctionId(3);
    d3.has_source_body = true;
    d3.params.push(ParamDescriptor {
        name: m.intern_string("x"),
        type_ref: TypeRef::Concrete(TypeId::FLOAT),
        type_name: StringId::EMPTY,
        is_mut: false,
        default: None,
    });
    d3.return_type = TypeRef::Concrete(TypeId::FLOAT);
    d3.register_count = 2;
    d3.bytecode_offset = s3;
    d3.bytecode_length = l3;
    m.add_function(d3);

    // fn 4: negative control — bodyless external intrinsic stub omitted from TypedExecutionFacts
    let s4 = m.bytecode.len() as u32;
    let b4 = vec![I::Ret { value: Reg(0) }];
    let l4 = encode_instructions_with_fixup(&b4, &mut m.bytecode) as u32;
    let mut d4 = FunctionDescriptor::new(m.intern_string("external_stub"));
    d4.id = FunctionId(4);
    d4.has_source_body = false;
    d4.intrinsic_name = Some(m.intern_string("sqrt_f64"));
    d4.params.push(ParamDescriptor {
        name: m.intern_string("x"),
        type_ref: TypeRef::Concrete(TypeId::FLOAT),
        type_name: StringId::EMPTY,
        is_mut: false,
        default: None,
    });
    d4.return_type = TypeRef::Concrete(TypeId::FLOAT);
    d4.register_count = 1;
    d4.bytecode_offset = s4;
    d4.bytecode_length = l4;
    m.add_function(d4);

    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    assert!(
        m.typed_facts.get(FunctionId(0)).unwrap().pure_no_alloc,
        "source-backed intrinsic body with MathExtended::SqrtF64+AbsF64 must be pure_no_alloc"
    );
    assert!(m.typed_facts.get(FunctionId(1)).unwrap().pure_no_alloc);
    assert!(!m.typed_facts.get(FunctionId(2)).unwrap().pure_no_alloc);
    assert!(!m.typed_facts.get(FunctionId(3)).unwrap().pure_no_alloc);
    assert!(
        m.typed_facts.get(FunctionId(4)).is_none(),
        "bodyless external intrinsic stub must remain omitted from TypedExecutionFacts"
    );

    verify_scalar_region(&m, FunctionId(0), &m.typed_facts).expect("sqrt_abs must verify");
    verify_scalar_region(&m, FunctionId(1), &m.typed_facts).expect("abs_only must verify");
    assert!(verify_scalar_region(&m, FunctionId(2), &m.typed_facts).is_err());
    assert!(verify_scalar_region(&m, FunctionId(3), &m.typed_facts).is_err());

    let vex = serialize_interpreter_cache(&mut m)
        .expect("serialize VEX1")
        .to_vec();
    let run = |fid: FunctionId, x: f64, policy: JitPolicy| {
        let mut cfg = InterpreterConfig::default();
        cfg.jit_policy = policy;
        cfg.timeout_ms = 0;
        let mut img = InterpreterImage::decode_cache(&vex).expect("decode");
        img.prepare_dispatch();
        let mut vm = img.instantiate(cfg).expect("instantiate");
        let v = vm
            .execute_function_with_args(fid, &[Value::from_f64(x)])
            .expect("exec");
        let exits = vm
            .state
            .baseline_jit()
            .map(|c| c.live_frame_exits())
            .unwrap_or_default();
        (v.as_f64(), exits)
    };

    for &x in &[-9.0, -2.0, -0.0, 0.0, 16.0, 123.456] {
        let (jit_v, exits) = run(FunctionId(0), x, JitPolicy::AllowNative);
        let (t0_v, _) = run(FunctionId(0), x, JitPolicy::Disabled);
        assert_eq!(exits, expected_frame_exits(false), "x={x}");
        assert_eq!(jit_v.to_bits(), t0_v.to_bits(), "sqrt_abs parity x={x}");
    }
    let (jit_zero, exits_z) = run(FunctionId(1), -0.0, JitPolicy::AllowNative);
    assert_eq!(exits_z, expected_frame_exits(false));
    assert_eq!(jit_zero.to_bits(), 0.0f64.to_bits(), "abs(-0.0) must be +0.0");
}

#[test]
fn view_forwarding_native_call_vbc_and_fuel_deopt_parity() {
    use verum_vbc::bytecode::encode_instructions_with_fixup;
    use verum_vbc::instruction::{BinaryFloatOp, RegRange};
    use verum_vbc::interpreter::{InterpreterConfig, InterpreterImage};
    use verum_vbc::jit::JitCache;
    use verum_vbc::serialize::serialize_interpreter_cache;
    use verum_vbc::types::{CbgrTier, FieldDescriptor, Mutability, StringId, TypeDescriptor, TypeId, TypeKind, TypeRef};
    use verum_vbc::Value;

    // Pure-VBC test (runs under default features too):
    //   Record Pair is { arr: [Float; 4], bias: Float }
    //   fn 0: sum_arr(p: &Pair) -> Float       (loops 0..4 summing p.arr[i] + p.bias)
    //   fn 1: scaled_sum(p: &Pair, k: Float)   (forwards &Pair view to fn 0 without own GetF!)
    //   fn 2: mut_bias(p: &mut Pair) -> Float  (writes p.bias — MUST NOT be native-callable!)
    //   fn 3: bad_caller(p: &mut Pair)         (calls mut_bias — MUST fail closed!)
    let mut m = VbcModule::new("view_fwd_vbc".to_string());
    let pair_tid = TypeId(TypeId::FIRST_USER);
    let mut td = TypeDescriptor {
        id: pair_tid,
        name: m.intern_string("Pair"),
        kind: TypeKind::Record,
        ..Default::default()
    };
    let arr_ty = TypeRef::Array {
        element: Box::new(TypeRef::Concrete(TypeId::FLOAT)),
        length: 4,
    };
    td.fields.push(FieldDescriptor {
        name: m.intern_string("arr"),
        type_ref: arr_ty.clone(),
        declaration_type: Some(arr_ty),
        offset: 0,
        ..Default::default()
    });
    td.fields.push(FieldDescriptor {
        name: m.intern_string("bias"),
        type_ref: TypeRef::Concrete(TypeId::FLOAT),
        declaration_type: Some(TypeRef::Concrete(TypeId::FLOAT)),
        offset: 8,
        ..Default::default()
    });
    m.add_type(td);

    let ro_pair = TypeRef::Reference {
        inner: Box::new(TypeRef::Concrete(pair_tid)),
        mutability: Mutability::Immutable,
        tier: CbgrTier::Tier0,
    };
    let mut_pair = TypeRef::Reference {
        inner: Box::new(TypeRef::Concrete(pair_tid)),
        mutability: Mutability::Mutable,
        tier: CbgrTier::Tier0,
    };

    // fn 0: sum_arr(p: &Pair) -> Float
    let s0 = m.bytecode.len() as u32;
    let b0 = vec![
        I::GetF { dst: Reg(1), obj: Reg(0), field_idx: 0 }, // arr
        I::GetF { dst: Reg(2), obj: Reg(0), field_idx: 1 }, // sum = bias
        I::LoadSmallI { dst: Reg(3), value: 0 },            // i = 0
        I::LoadSmallI { dst: Reg(4), value: 4 },            // n = 4
        // idx 4:
        I::JmpCmp { op: CompareOp::Ge, a: Reg(3), b: Reg(4), offset: 5 }, // -> idx 9
        I::GetE { dst: Reg(5), arr: Reg(1), idx: Reg(3) },
        I::BinaryF { op: BinaryFloatOp::Add, dst: Reg(2), a: Reg(2), b: Reg(5) },
        I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(3), src: Reg(3) },
        I::Jmp { offset: -4 }, // -> idx 4
        // idx 9:
        I::Ret { value: Reg(2) },
    ];
    let l0 = encode_instructions_with_fixup(&b0, &mut m.bytecode) as u32;
    let mut d0 = FunctionDescriptor::new(m.intern_string("sum_arr"));
    d0.id = FunctionId(0);
    d0.params.push(ParamDescriptor {
        name: m.intern_string("p"),
        type_ref: ro_pair.clone(),
        type_name: StringId::EMPTY,
        is_mut: false,
        default: None,
    });
    d0.return_type = TypeRef::Concrete(TypeId::FLOAT);
    d0.register_count = 6;
    d0.bytecode_offset = s0;
    d0.bytecode_length = l0;
    m.add_function(d0);

    // fn 1: scaled_sum(p: &Pair, k: Float) -> Float
    let s1 = m.bytecode.len() as u32;
    let b1 = vec![
        I::Mov { dst: Reg(2), src: Reg(0) },
        I::Call {
            dst: Reg(3),
            func_id: 0,
            args: RegRange { start: Reg(2), count: 1 },
        },
        I::BinaryF { op: BinaryFloatOp::Mul, dst: Reg(4), a: Reg(3), b: Reg(1) },
        I::Ret { value: Reg(4) },
    ];
    let l1 = encode_instructions_with_fixup(&b1, &mut m.bytecode) as u32;
    let mut d1 = FunctionDescriptor::new(m.intern_string("scaled_sum"));
    d1.id = FunctionId(1);
    d1.params.push(ParamDescriptor {
        name: m.intern_string("p"),
        type_ref: ro_pair,
        type_name: StringId::EMPTY,
        is_mut: false,
        default: None,
    });
    d1.params.push(ParamDescriptor {
        name: m.intern_string("k"),
        type_ref: TypeRef::Concrete(TypeId::FLOAT),
        type_name: StringId::EMPTY,
        is_mut: false,
        default: None,
    });
    d1.return_type = TypeRef::Concrete(TypeId::FLOAT);
    d1.register_count = 5;
    d1.bytecode_offset = s1;
    d1.bytecode_length = l1;
    m.add_function(d1);

    // fn 2: mut_bias(p: &mut Pair) -> Float
    let s2 = m.bytecode.len() as u32;
    let b2 = vec![
        I::LoadF { dst: Reg(1), value: 99.0 },
        I::SetF { obj: Reg(0), field_idx: 1, value: Reg(1) },
        I::Ret { value: Reg(1) },
    ];
    let l2 = encode_instructions_with_fixup(&b2, &mut m.bytecode) as u32;
    let mut d2 = FunctionDescriptor::new(m.intern_string("mut_bias"));
    d2.id = FunctionId(2);
    d2.params.push(ParamDescriptor {
        name: m.intern_string("p"),
        type_ref: mut_pair.clone(),
        type_name: StringId::EMPTY,
        is_mut: false,
        default: None,
    });
    d2.return_type = TypeRef::Concrete(TypeId::FLOAT);
    d2.register_count = 2;
    d2.bytecode_offset = s2;
    d2.bytecode_length = l2;
    m.add_function(d2);

    // fn 3: bad_caller(p: &mut Pair) -> Float (calls writable mut_bias)
    let s3 = m.bytecode.len() as u32;
    let b3 = vec![
        I::Mov { dst: Reg(1), src: Reg(0) },
        I::Call {
            dst: Reg(2),
            func_id: 2,
            args: RegRange { start: Reg(1), count: 1 },
        },
        I::Ret { value: Reg(2) },
    ];
    let l3 = encode_instructions_with_fixup(&b3, &mut m.bytecode) as u32;
    let mut d3 = FunctionDescriptor::new(m.intern_string("bad_caller"));
    d3.id = FunctionId(3);
    d3.params.push(ParamDescriptor {
        name: m.intern_string("p"),
        type_ref: mut_pair,
        type_name: StringId::EMPTY,
        is_mut: false,
        default: None,
    });
    d3.return_type = TypeRef::Concrete(TypeId::FLOAT);
    d3.register_count = 3;
    d3.bytecode_offset = s3;
    d3.bytecode_length = l3;
    m.add_function(d3);

    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let arc_m = Arc::new(m.clone());
    let mut cache = JitCache::new(&arc_m, 4);
    assert!(
        cache.get_or_compile(&arc_m, FunctionId(3)).is_none(),
        "caller of writable &mut view callee must fail closed"
    );
    #[cfg(all(
    any(target_arch = "aarch64", target_arch = "x86_64"),
    any(target_os = "macos", target_os = "linux", target_os = "freebsd", target_os = "windows")
))]
    {
        let entry = cache
            .get_or_compile(&arc_m, FunctionId(1))
            .expect("scaled_sum must compile natively with derived callee view");
        // Auto-derived view 1 (arr) from sum_arr even though scaled_sum has no GetF!
        assert_eq!(entry.view_params().len(), 2);
    }

    let vex = serialize_interpreter_cache(&mut m)
        .expect("serialize VEX1")
        .to_vec();
    let run = |policy: JitPolicy| {
        let mut cfg = InterpreterConfig::default();
        cfg.jit_policy = policy;
        cfg.timeout_ms = 0;
        cfg.max_instructions = 0;
        cfg.count_instructions = false;
        let mut img = InterpreterImage::decode_cache(&vex).expect("decode");
        img.prepare_dispatch();
        let mut vm = img.instantiate(cfg).expect("instantiate");
        let arr = alloc_test_list(
            &mut vm,
            &[
                Value::from_f64(1.25),
                Value::from_f64(2.5),
                Value::from_f64(3.75),
                Value::from_f64(4.5),
            ],
        );
        let rec = alloc_test_record(&mut vm, pair_tid, &[arr, Value::from_f64(0.5)]);
        let v = vm
            .execute_function_with_args(FunctionId(1), &[rec, Value::from_f64(2.0)])
            .expect("scaled_sum");
        let exits = vm
            .state
            .baseline_jit()
            .map(|c| c.live_frame_exits())
            .unwrap_or_default();
        (v.as_f64(), exits)
    };
    let (t0, _) = run(JitPolicy::Disabled);
    let (jit, exits) = run(JitPolicy::AllowNative);
    assert_eq!(jit.to_bits(), t0.to_bits());
    assert_eq!(jit, 25.0);
    assert_eq!(exits, expected_frame_exits(false));
}

#[cfg(feature = "codegen")]
#[test]
fn view_forwarding_native_calls_density7_parity_and_negative_controls() {
    use verum_ast::FileId;
    use verum_fast_parser::FastParser;
    use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
    use verum_vbc::interpreter::{InterpreterConfig, InterpreterImage};
    use verum_vbc::jit::JitCache;
    use verum_vbc::serialize::serialize_interpreter_cache;
    use verum_vbc::Value;

    let src = r#"
type Density7 is {
    re: [Float; 49],
    im: [Float; 49],
};

fn f_abs(x: Float) -> Float {
    @intrinsic("fabs", x)
}

fn f_sqrt(x: Float) -> Float {
    @intrinsic("sqrt_f64", x)
}

fn eps() -> Float {
    0.0000000001
}

implement Density7 {
    fn trace(&self) -> Float {
        let mut s = 0.0;
        for i in 0..7 {
            s = s + self.re[i * 7 + i];
        }
        s
    }

    fn purity(&self) -> Float {
        let mut s = 0.0;
        for i in 0..7 {
            for j in 0..7 {
                let k = i * 7 + j;
                let a = self.re[k];
                let b = self.im[k];
                s = s + a * a + b * b;
            }
        }
        s
    }

    fn reflexivity(&self) -> Float {
        1.0 / (7.0 * self.purity())
    }

    fn coh_e(&self) -> Float {
        let p = self.purity();
        let mut diag = 0.0;
        for i in 0..7 {
            let a = self.re[i * 7 + i];
            diag = diag + a * a;
        }
        (p - diag) / p
    }

    fn d_diff(&self) -> Float {
        1.0 + 6.0 * self.coh_e()
    }

    fn integration_l1(&self) -> Float {
        let mut s = 0.0;
        for i in 0..7 {
            for j in 0..7 {
                if i != j {
                    let k = i * 7 + j;
                    let a = self.re[k];
                    let b = self.im[k];
                    s = s + f_sqrt(a * a + b * b);
                }
            }
        }
        s
    }

    fn is_hermitian(&self) -> Bool {
        for i in 0..7 {
            for j in 0..7 {
                let k1 = i * 7 + j;
                let k2 = j * 7 + i;
                if f_abs(self.re[k1] - self.re[k2]) > eps() {
                    return false;
                }
                if f_abs(self.im[k1] + self.im[k2]) > eps() {
                    return false;
                }
            }
        }
        true
    }

    fn bump_diag(&mut self, delta: Float) -> Float {
        self.re[0] = self.re[0] + delta;
        self.re[0]
    }

    fn mutate_then_read(&mut self, delta: Float) -> Float {
        self.re[0] = self.re[0] + delta;
        self.purity()
    }

    fn calls_mut_callee(&mut self, delta: Float) -> Float {
        self.bump_diag(delta) + self.purity()
    }
}

fn make_density() -> Density7 {
    let mut re = [0.0; 49];
    let mut im = [0.0; 49];
    for i in 0..7 {
        re[i * 7 + i] = 1.0 / 7.0;
        for j in 0..7 {
            if i < j {
                let v = 0.01 * ((i + 1) as Float) / ((j + 2) as Float);
                let w = 0.005 * ((j - i) as Float) / 7.0;
                re[i * 7 + j] = v;
                re[j * 7 + i] = v;
                im[i * 7 + j] = w;
                im[j * 7 + i] = 0.0 - w;
            }
        }
    }
    Density7 { re: re, im: im }
}
"#;

    let parser = FastParser::new();
    let ast = parser
        .parse_module_str(src, FileId::new(0))
        .expect("parse Density7 fixture");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("density7_view_calls"));
    let mut module = codegen.compile_module(&ast).expect("compile Density7");
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);

    let find_fn = |suffix: &str| -> FunctionId {
        module
            .functions
            .iter()
            .find(|f| module.get_string(f.name).is_some_and(|n| n.ends_with(suffix)))
            .map(|f| f.id)
            .unwrap_or_else(|| panic!("missing function {suffix}"))
    };

    let make_id = find_fn("make_density");
    let trace_id = find_fn("Density7.trace");
    let purity_id = find_fn("Density7.purity");
    let refl_id = find_fn("Density7.reflexivity");
    let coh_id = find_fn("Density7.coh_e");
    let ddiff_id = find_fn("Density7.d_diff");
    let intl1_id = find_fn("Density7.integration_l1");
    let herm_id = find_fn("Density7.is_hermitian");
    let mut_read_id = find_fn("Density7.mutate_then_read");
    let calls_mut_id = find_fn("Density7.calls_mut_callee");

    // 1. Negative control: calling a writable (`&mut`) view callee MUST fail closed
    //    so a callee deopt can never replay partial heap mutations!
    let arc_m = Arc::new(module.clone());
    let mut cache = JitCache::new(&arc_m, arc_m.functions.len());
    assert!(
        cache.get_or_compile(&arc_m, calls_mut_id).is_none(),
        "caller invoking a writable &mut view callee must fail closed"
    );

    // 2. Positive controls on AArch64: every read-only Density7 method (including
    //    2-level view-forwarding `d_diff -> coh_e -> purity`, `reflexivity -> purity`,
    //    `integration_l1 -> f_sqrt`, `is_hermitian -> f_abs + eps`, AND mutable
    //    caller `mutate_then_read(&mut self)` calling read-only `self.purity()`)
    //    MUST compile cleanly and return natively with zero deopts and bit-exact parity!
    #[cfg(all(
    any(target_arch = "aarch64", target_arch = "x86_64"),
    any(target_os = "macos", target_os = "linux", target_os = "freebsd", target_os = "windows")
))]
    {
        for (name, fid) in [
            ("trace", trace_id),
            ("purity", purity_id),
            ("reflexivity", refl_id),
            ("coh_e", coh_id),
            ("d_diff", ddiff_id),
            ("integration_l1", intl1_id),
            ("is_hermitian", herm_id),
            ("mutate_then_read", mut_read_id),
        ] {
            let entry = cache
                .get_or_compile(&arc_m, fid)
                .unwrap_or_else(|| panic!("Density7.{name} must compile natively in baseline JIT"));
            assert!(
                entry.view_params().len() >= 2,
                "Density7.{name} must have Record + derived RecordFieldArray views"
            );
        }
    }

    let vex = serialize_interpreter_cache(&mut module)
        .expect("serialize VEX1")
        .to_vec();

    let run_suite = |policy: JitPolicy| {
        let mut cfg = InterpreterConfig::default();
        cfg.jit_policy = policy;
        cfg.timeout_ms = 0;
        cfg.max_instructions = 0;
        cfg.count_instructions = false;
        let mut img = InterpreterImage::decode_cache(&vex).expect("decode");
        img.prepare_dispatch();
        let mut vm = img.instantiate(cfg).expect("instantiate");
        let d7 = vm.execute_function(make_id).expect("make_density");
        let r_trace = vm.execute_function_with_args(trace_id, &[d7]).unwrap().as_f64();
        let r_purity = vm.execute_function_with_args(purity_id, &[d7]).unwrap().as_f64();
        let r_refl = vm.execute_function_with_args(refl_id, &[d7]).unwrap().as_f64();
        let r_coh = vm.execute_function_with_args(coh_id, &[d7]).unwrap().as_f64();
        let r_ddiff = vm.execute_function_with_args(ddiff_id, &[d7]).unwrap().as_f64();
        let r_intl1 = vm.execute_function_with_args(intl1_id, &[d7]).unwrap().as_f64();
        let r_herm = vm.execute_function_with_args(herm_id, &[d7]).unwrap().as_bool();
        let r_mut_read = vm
            .execute_function_with_args(mut_read_id, &[d7, Value::from_f64(0.05)])
            .unwrap()
            .as_f64();
        let r_calls_mut = vm
            .execute_function_with_args(calls_mut_id, &[d7, Value::from_f64(0.02)])
            .unwrap()
            .as_f64();
        let exits = vm
            .state
            .baseline_jit()
            .map(|c| c.live_frame_exits())
            .unwrap_or_default();
        (
            (r_trace, r_purity, r_refl, r_coh, r_ddiff, r_intl1, r_herm, r_mut_read, r_calls_mut),
            exits,
        )
    };

    let (t0, _) = run_suite(JitPolicy::Disabled);
    let (jit, exits) = run_suite(JitPolicy::AllowNative);
    assert_eq!(jit.0.to_bits(), t0.0.to_bits(), "trace parity");
    assert_eq!(jit.1.to_bits(), t0.1.to_bits(), "purity parity");
    assert_eq!(jit.2.to_bits(), t0.2.to_bits(), "reflexivity parity");
    assert_eq!(jit.3.to_bits(), t0.3.to_bits(), "coh_e parity");
    assert_eq!(jit.4.to_bits(), t0.4.to_bits(), "d_diff parity");
    assert_eq!(jit.5.to_bits(), t0.5.to_bits(), "integration_l1 parity");
    assert_eq!(jit.6, t0.6, "is_hermitian parity");
    assert!(jit.6, "constructed Density7 must be Hermitian");
    assert_eq!(jit.7.to_bits(), t0.7.to_bits(), "mutate_then_read parity");
    assert_eq!(jit.8.to_bits(), t0.8.to_bits(), "calls_mut_callee fallback parity");

    #[cfg(all(
    any(target_arch = "aarch64", target_arch = "x86_64"),
    any(target_os = "macos", target_os = "linux", target_os = "freebsd", target_os = "windows")
))]
    {
        // All 8 read-only/mut-to-ro methods returned directly from native JIT,
        // plus calls_mut_callee ran cleanly on Tier-0 (calling native bump_diag + purity).
        assert!(
            exits.returned >= 8,
            "expected >= 8 native returns, got {exits:?}"
        );
        assert_eq!(exits.deoptimized, 0, "expected zero deopts, got {exits:?}");
    }
    let _ = exits;
}

#[test]
fn intercepted_runtime_bridge_and_wrapper_names_fail_closed_in_jit() {
    use verum_vbc::bytecode::encode_instructions_with_fixup;
    use verum_vbc::jit::JitCache;
    use verum_vbc::types::{TypeId, TypeRef};

    let mut m = VbcModule::new("intercept_guard".to_string());
    for (idx, name) in [
        "verum_get_runtime_async_worker_threads",
        "Heap.into_raw",
        "core.io.stdio.println_empty",
        "ordinary_const",
    ]
    .iter()
    .enumerate()
    {
        let start = m.bytecode.len() as u32;
        let body = vec![I::LoadSmallI { dst: Reg(0), value: 7 }, I::Ret { value: Reg(0) }];
        let len = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
        let mut d = FunctionDescriptor::new(m.intern_string(name));
        d.id = FunctionId(idx as u32);
        d.return_type = TypeRef::Concrete(TypeId::INT);
        d.register_count = 1;
        d.bytecode_offset = start;
        d.bytecode_length = len;
        m.add_function(d);
    }
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let arc_m = Arc::new(m);
    let mut cache = JitCache::new(&arc_m, 4);
    assert!(
        cache.get_or_compile(&arc_m, FunctionId(0)).is_none(),
        "runtime_bridge getter must not bypass interpreter intercept via JIT"
    );
    assert!(
        cache.get_or_compile(&arc_m, FunctionId(1)).is_none(),
        "Heap.into_raw wrapper name must not bypass wrapper intercept via JIT"
    );
    assert!(
        cache.get_or_compile(&arc_m, FunctionId(2)).is_none(),
        "core.io.stdio.println_empty must not bypass stdio intercept via JIT"
    );
    #[cfg(all(
    any(target_arch = "aarch64", target_arch = "x86_64"),
    any(target_os = "macos", target_os = "linux", target_os = "freebsd", target_os = "windows")
))]
    assert!(
        cache.get_or_compile(&arc_m, FunctionId(3)).is_some(),
        "ordinary pure scalar function must still compile natively"
    );
}

#[cfg(feature = "codegen")]
#[test]
fn float_method_abs_sqrt_direct_lowering_and_jit_record_plan_retention_parity() {
    use verum_ast::FileId;
    use verum_fast_parser::FastParser;
    use verum_vbc::bytecode::decode_instruction;
    use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
    use verum_vbc::interpreter::{InterpreterConfig, InterpreterImage};
    use verum_vbc::jit::JitCache;
    use verum_vbc::serialize::serialize_interpreter_cache;

    // Verifies TWO Wave 9 properties end-to-end:
    // 1. `(a - b).abs()` and `(a*a + b*b).sqrt()` on concrete Float lower directly
    //    to `UnaryF::Abs` / `MathExtended::SqrtF64` (zero `CallM`), unlocking
    //    `Density7.is_hermitian` and `Density7.integration_l1` into baseline JIT.
    // 2. Repeatedly constructing `Density7` and calling view-forwarding native JIT
    //    methods (`d_diff -> coh_e -> purity`, `reflexivity -> purity`) retains the
    //    same live heap under both policies. Independently bound the growth
    //    within each VM, since equally leaking implementations also agree.
    let src = r#"
type Density7 is {
    re: [Float; 49],
    im: [Float; 49],
};

fn eps() -> Float {
    0.0000000001
}

implement Density7 {
    fn from_diag(v: Float) -> Density7 {
        let mut re = [0.0; 49];
        let mut im = [0.0; 49];
        for i in 0..7 {
            re[i * 7 + i] = v;
        }
        Density7 { re: re, im: im }
    }

    fn purity(&self) -> Float {
        let mut s = 0.0;
        for i in 0..49 {
            let a = self.re[i];
            let b = self.im[i];
            s = s + a * a + b * b;
        }
        s
    }

    fn reflexivity(&self) -> Float {
        1.0 / (7.0 * self.purity())
    }

    fn coh_e(&self) -> Float {
        let p = self.purity();
        let mut diag = 0.0;
        for i in 0..7 {
            let a = self.re[i * 7 + i];
            diag = diag + a * a;
        }
        (p - diag) / p
    }

    fn d_diff(&self) -> Float {
        1.0 + 6.0 * self.coh_e()
    }

    fn integration_l1(&self) -> Float {
        let mut s = 0.0;
        for i in 0..7 {
            for j in 0..7 {
                if i != j {
                    let k = i * 7 + j;
                    let a = self.re[k];
                    let b = self.im[k];
                    s = s + (a * a + b * b).sqrt();
                }
            }
        }
        s
    }

    fn is_hermitian(&self) -> Bool {
        for i in 0..7 {
            for j in 0..7 {
                let k1 = i * 7 + j;
                let k2 = j * 7 + i;
                if (self.re[k1] - self.re[k2]).abs() > eps() {
                    return false;
                }
                if (self.im[k1] + self.im[k2]).abs() > eps() {
                    return false;
                }
            }
        }
        true
    }
}

fn abs_neg_zero() -> Float {
    let z = -0.0;
    z.abs()
}

fn run_loop(n: Int) -> Float {
    let mut acc = 0.0;
    for t in 0..n {
        let rho = Density7.from_diag(1.0 / 7.0);
        let p = rho.purity();
        let r = rho.reflexivity();
        let d = rho.d_diff();
        let l1 = rho.integration_l1();
        if rho.is_hermitian() {
            acc = acc + p + r + d + l1;
        }
    }
    acc
}
"#;
    let ast = FastParser::new()
        .parse_module_str(src, FileId::new(0))
        .expect("parse fixture");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("float_method_direct"));
    let mut module = codegen.compile_module(&ast).expect("compile fixture");
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);

    let find_fn = |suffix: &str| -> FunctionId {
        module
            .functions
            .iter()
            .find(|f| module.get_string(f.name).is_some_and(|n| n.ends_with(suffix)))
            .map(|f| f.id)
            .unwrap_or_else(|| panic!("missing function {suffix}"))
    };
    let herm_id = find_fn("Density7.is_hermitian");
    let intl1_id = find_fn("Density7.integration_l1");
    let abs_nz_id = find_fn("abs_neg_zero");
    let run_id = find_fn("run_loop");

    // 1. Structural check: zero CallM in is_hermitian and integration_l1!
    for (label, fid) in [("is_hermitian", herm_id), ("integration_l1", intl1_id)] {
        let desc = module.get_function(fid).unwrap();
        let body = &module.bytecode
            [desc.bytecode_offset as usize..(desc.bytecode_offset + desc.bytecode_length) as usize];
        let mut off = 0;
        while off < body.len() {
            let op = decode_instruction(body, &mut off).unwrap();
            assert!(
                !matches!(op, I::CallM { .. }),
                "{label} must lower Float.abs/Float.sqrt directly without CallM, found {op:?}"
            );
        }
    }

    #[cfg(all(
    any(target_arch = "aarch64", target_arch = "x86_64"),
    any(target_os = "macos", target_os = "linux", target_os = "freebsd", target_os = "windows")
))]
    {
        let arc_m = Arc::new(module.clone());
        let mut cache = JitCache::new(&arc_m, arc_m.functions.len());
        assert!(cache.get_or_compile(&arc_m, herm_id).is_some());
        assert!(cache.get_or_compile(&arc_m, intl1_id).is_some());
        assert!(cache.get_or_compile(&arc_m, abs_nz_id).is_some());
    }

    let vex = serialize_interpreter_cache(&mut module)
        .expect("serialize VEX1")
        .to_vec();
    let run = |policy: JitPolicy, iters: i64| {
        let mut cfg = InterpreterConfig::default();
        cfg.jit_policy = policy;
        cfg.max_instructions = 0;
        cfg.timeout_ms = 0;
        cfg.count_instructions = false;
        let mut img = InterpreterImage::decode_cache(&vex).expect("decode");
        img.prepare_dispatch();
        let mut vm = img.instantiate(cfg).expect("instantiate");
        let nz = vm.execute_function(abs_nz_id).unwrap().as_f64();
        let before = (vm.state.heap.object_count(), vm.state.heap.allocated());
        let allocs = vm.state.heap.stats().total_allocs;
        let frees = vm.state.heap.stats().total_frees;
        let first = vm
            .execute_function_with_args(run_id, &[verum_vbc::Value::from_i64(1)])
            .unwrap()
            .as_f64();
        assert_eq!(
            (vm.state.heap.object_count(), vm.state.heap.allocated()),
            before,
            "retained temporary records or arrays on first call, policy {policy:?}"
        );
        let out = vm
            .execute_function_with_args(run_id, &[verum_vbc::Value::from_i64(iters)])
            .unwrap()
            .as_f64();
        let live = vm.state.heap.object_count();
        assert_eq!(
            (live, vm.state.heap.allocated()),
            before,
            "retained temporary records or arrays after warmup, policy {policy:?}"
        );
        let stats = vm.state.heap.stats();
        assert_eq!(stats.total_allocs - allocs, stats.total_frees - frees);
        let native = vm.state.baseline_jit().map(|cache| {
            (
                cache.live_frame_exits(),
                cache.borrowed_sequence_exits(),
                cache.borrowed_sequence_calls(),
            )
        }).unwrap_or_default();
        (nz, first, out, live, native)
    };

    let (nz_t0, first_t0, out_t0, live_t0, _) = run(JitPolicy::Disabled, 60);
    let (nz_jit, first_jit, out_jit, live_jit, native) = run(JitPolicy::AllowNative, 60);
    assert_eq!(first_jit.to_bits(), first_t0.to_bits(), "cold run_loop parity");
    assert_eq!(nz_t0.to_bits(), 0.0f64.to_bits(), "Tier-0 (-0.0).abs() == +0.0");
    assert_eq!(nz_jit.to_bits(), 0.0f64.to_bits(), "JIT (-0.0).abs() == +0.0");
    assert_eq!(out_jit.to_bits(), out_t0.to_bits(), "run_loop exact parity");
    assert_eq!(
        live_jit, live_t0,
        "JIT mode must preserve Tier-0 RecordPlan deterministic retirement (live_jit={live_jit} vs live_t0={live_t0})"
    );
    #[cfg(all(
    any(target_arch = "aarch64", target_arch = "x86_64"),
    any(target_os = "macos", target_os = "linux", target_os = "freebsd", target_os = "windows")
))]
    {
        let (exits, groups, calls) = native;
        // Each warm iteration has five distinct scalar methods on rho.
        // A committed window contributes one physical return to the ledger.
        // Check native coverage and dispatch reduction independently.
        assert_eq!(groups, 60, "one shared receiver window per warm iteration");
        assert_eq!(calls, 5 * groups, "each window must execute all five calls");
        assert!(exits.returned >= groups && exits.returned < calls, "{native:?}");
        assert_eq!(exits.deoptimized, 0, "expected zero deopts, got {exits:?}");
    }
    let _ = native;
}

#[cfg(feature = "codegen")]
#[test]
fn osr_loop_region_executes_density7_from_cholesky_with_exact_parity_budget_and_oob_deopt() {
    use verum_ast::FileId;
    use verum_fast_parser::FastParser;
    use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
    use verum_vbc::interpreter::{InterpreterConfig, InterpreterError, InterpreterImage};
    use verum_vbc::jit::verify::verify_osr_loop_regions;
    use verum_vbc::serialize::serialize_interpreter_cache;

    let src = r#"
type Density7 is {
    re: [Float; 49],
    im: [Float; 49],
};

implement Density7 {
    fn from_cholesky(seed: Float) -> Density7 {
        let mut l_re = [0.0; 49];
        let mut l_im = [0.0; 49];
        for i in 0..7 {
            l_re[i * 7 + i] = 0.5 + seed * (i + 1) as Float * 0.03;
        }
        for i in 1..7 {
            for j in 0..i {
                l_re[i * 7 + j] = seed * ((i + j) as Float) * 0.02;
                l_im[i * 7 + j] = -seed * ((i - j) as Float) * 0.015;
            }
        }
        let mut g_re = [0.0; 49];
        let mut g_im = [0.0; 49];
        for i in 0..7 {
            for j in 0..7 {
                let mut s_re = 0.0;
                let mut s_im = 0.0;
                for k in 0..7 {
                    let a_re = l_re[i * 7 + k];
                    let a_im = l_im[i * 7 + k];
                    let b_re = l_re[j * 7 + k];
                    let b_im = l_im[j * 7 + k];
                    s_re = s_re + a_re * b_re + a_im * b_im;
                    s_im = s_im + a_im * b_re - a_re * b_im;
                }
                g_re[i * 7 + j] = s_re;
                g_im[i * 7 + j] = s_im;
            }
        }
        let mut tr = 0.0;
        for i in 0..7 {
            tr = tr + g_re[i * 7 + i];
        }
        let inv = 1.0 / tr;
        for x in 0..49 {
            g_re[x] = g_re[x] * inv;
            g_im[x] = g_im[x] * inv;
        }
        Density7 { re: g_re, im: g_im }
    }

    fn purity(&self) -> Float {
        let mut acc = 0.0;
        for i in 0..49 {
            let r = self.re[i];
            let im = self.im[i];
            acc = acc + r * r + im * im;
        }
        acc
    }

    fn is_hermitian(&self) -> Bool {
        let mut ok = true;
        for i in 0..7 {
            for j in 0..7 {
                if (self.re[i * 7 + j] - self.re[j * 7 + i]).abs() > 0.000000001 {
                    ok = false;
                }
                if (self.im[i * 7 + j] + self.im[j * 7 + i]).abs() > 0.000000001 {
                    ok = false;
                }
            }
        }
        ok
    }
}

fn bench_cholesky(n: Int) -> Float {
    let mut acc = 0.0;
    for i in 0..n {
        let d = Density7.from_cholesky(1.0 + (i as Float) * 0.05);
        if d.is_hermitian() {
            acc = acc + d.purity();
        }
    }
    acc
}

fn osr_oob_trigger(limit: Int) -> Float {
    let mut a = [1.0; 4];
    let mut s = 0.0;
    for i in 0..limit {
        s = s + a[i];
    }
    s
}
"#;
    let ast = FastParser::new()
        .parse_module_str(src, FileId::new(1))
        .expect("parse OSR density7 source");
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("osr_density7").with_validation());
    let mut module = cg.compile_module(&ast).expect("compile OSR density7");
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);

    let find = |suffix: &str| {
        module
            .functions
            .iter()
            .find(|f| {
                module
                    .get_string(f.name)
                    .is_some_and(|n| n == suffix || n.ends_with(&format!(".{suffix}")))
            })
            .unwrap_or_else(|| panic!("missing function {suffix}"))
            .id
    };
    let chol_id = find("Density7.from_cholesky");
    let bench_id = find("bench_cholesky");
    let oob_id = find("osr_oob_trigger");

    // Verify `Density7.from_cholesky` discovers >= 3 pure OSR loops (7x7x7 matmul,
    // 0..7 trace, 0..49 normalize) despite allocating 4 arrays + returning Density7.
    let osr_loops = verify_osr_loop_regions(&module, chol_id, &module.typed_facts);
    if osr_loops.len() < 3 {
        let f = module.get_function(chol_id).unwrap();
        let start = f.bytecode_offset as usize;
        let ops = verum_vbc::bytecode::decode_instructions(
            &module.bytecode[start..start + f.bytecode_length as usize],
        )
        .unwrap();
        panic!(
            "expected >= 3 verified OSR loops in Density7.from_cholesky, found {}; regs={} ops={ops:?}",
            osr_loops.len(),
            f.register_count
        );
    }
    let oob_loops = verify_osr_loop_regions(&module, oob_id, &module.typed_facts);
    assert_eq!(oob_loops.len(), 1, "osr_oob_trigger must verify its loop");

    let vex = serialize_interpreter_cache(&mut module)
        .expect("serialize VEX1")
        .to_vec();

    let run = |policy: JitPolicy, iters: i64, max_insns: u64| {
        let mut cfg = InterpreterConfig::default();
        cfg.jit_policy = policy;
        cfg.max_instructions = max_insns;
        cfg.timeout_ms = 0;
        cfg.count_instructions = false;
        let mut img = InterpreterImage::decode_cache(&vex).expect("decode");
        img.prepare_dispatch();
        let mut vm = img.instantiate(cfg).expect("instantiate");
        let res = vm.execute_function_with_args(bench_id, &[verum_vbc::Value::from_i64(iters)]);
        let live = vm.state.heap.object_count();
        let exits = vm
            .state
            .baseline_jit()
            .map(|c| c.live_frame_exits())
            .unwrap_or_default();
        let joined = vm.state.baseline_jit().map(|c| c.joined_osr_exits()).unwrap_or(0);
        (res, live, (exits, joined))
    };

    // 1. Unmetered exact bit-for-bit parity + deterministic heap retention over 32 iterations.
    let (res_t0, live_t0, _) = run(JitPolicy::Disabled, 32, 0);
    let (res_jit, live_jit, (exits, joined)) = run(JitPolicy::AllowNative, 32, 0);
    let val_t0 = res_t0.expect("Tier-0 bench_cholesky").as_f64();
    let val_jit = res_jit.expect("JIT OSR bench_cholesky").as_f64();
    assert!(val_t0 > 0.0 && val_t0.is_finite());
    assert_eq!(
        val_jit.to_bits(),
        val_t0.to_bits(),
        "OSR JIT from_cholesky must match Tier-0 bit-for-bit"
    );
    assert_eq!(
        live_jit, live_t0,
        "OSR JIT must preserve exact Tier-0 heap retirement (live_jit={live_jit} vs live_t0={live_t0})"
    );
    #[cfg(all(
    any(target_arch = "aarch64", target_arch = "x86_64"),
    any(target_os = "macos", target_os = "linux", target_os = "freebsd", target_os = "windows")
))]
    {
        // Five original loop headers plus two native methods per call.
        // Each group of two and three loops completes in one transition.
        assert_eq!(joined, 32 * 3);
        assert_eq!(exits.returned + joined, 32 * 7);
        assert_eq!(exits.deoptimized, 0, "expected zero unexpected deopts, got {exits:?}");
    }
    let _ = (exits, joined);

    // 2. Metered `max_instructions` budget parity cutting right through the middle
    //    of the 7x7x7 OSR loop in `from_cholesky`.
    for budget in [150u64, 1_500, 12_000] {
        let (r_t0, _, _) = run(JitPolicy::Disabled, 2, budget);
        let (r_jit, _, _) = run(JitPolicy::AllowNative, 2, budget);
        match (r_t0, r_jit) {
            (
                Err(InterpreterError::InstructionLimitExceeded { .. }),
                Err(InterpreterError::InstructionLimitExceeded { .. }),
            ) => {}
            (Ok(a), Ok(b)) => assert_eq!(a.to_bits(), b.to_bits(), "budget={budget}"),
            (a, b) => panic!("budget={budget}: Tier-0={a:?} vs JIT OSR={b:?}"),
        }
    }

    // 3. Out-of-bounds array index inside an OSR loop must deopt cleanly to Tier-0
    //    and raise the exact same IndexOutOfBounds error.
    let run_oob = |policy: JitPolicy| {
        let mut cfg = InterpreterConfig::default();
        cfg.jit_policy = policy;
        cfg.max_instructions = 0;
        cfg.timeout_ms = 0;
        let mut img = InterpreterImage::decode_cache(&vex).expect("decode");
        img.prepare_dispatch();
        let mut vm = img.instantiate(cfg).expect("instantiate");
        vm.execute_function_with_args(oob_id, &[verum_vbc::Value::from_i64(8)])
    };
    let err_t0 = run_oob(JitPolicy::Disabled).expect_err("Tier-0 OOB");
    let err_jit = run_oob(JitPolicy::AllowNative).expect_err("JIT OSR OOB");
    assert!(
        matches!(err_t0, InterpreterError::IndexOutOfBounds { index: 4, length: 4 }),
        "unexpected Tier-0 OOB error: {err_t0:?}"
    );
    assert!(
        matches!(err_jit, InterpreterError::IndexOutOfBounds { index: 4, length: 4 }),
        "OSR JIT OOB must match Tier-0 exact IndexOutOfBounds(4, 4), got {err_jit:?}"
    );
}
