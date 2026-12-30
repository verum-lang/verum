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

    #[cfg(all(target_arch = "aarch64", any(target_os = "macos", target_os = "linux")))]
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
    #[cfg(all(target_arch = "aarch64", any(target_os = "macos", target_os = "linux")))]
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

    #[cfg(all(target_arch = "aarch64", any(target_os = "macos", target_os = "linux")))]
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

    #[cfg(all(target_arch = "aarch64", any(target_os = "macos", target_os = "linux")))]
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

    #[cfg(all(target_arch = "aarch64", any(target_os = "macos", target_os = "linux")))]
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
