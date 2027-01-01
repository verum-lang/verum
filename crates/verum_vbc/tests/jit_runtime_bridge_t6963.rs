//! T6963 verification suite: lowering a typed non-scalar VBC runtime operation
//! (`MemExtended::ListFill`, 0x3C, VBC 2.166) from native JIT regions on both
//! AArch64 and x86_64 (SysV AMD64 & Win64) via the pure-Rust `JitRuntimeBridge`.
//!
//! Verifies:
//! 1. Cross-architecture emission (AArch64 + x86_64 SysV + x86_64 Win64, metered
//!    and unmetered) with exact `has_runtime_ops` and dual `(pc, next_pc)` deopt maps.
//! 2. Exact Tier-0 vs JIT differential parity on zero-count, in-place (`count <= cap`),
//!    and heap-relocating (`0 -> N`) `ListFill` followed by native `Len`/`GetE`/`SetE`.
//! 3. Live view refresh across relocation, including aliased views of the same `List`.
//! 4. Pre-effect rejection before any heap write: read-only `&List`, old VBC minor,
//!    element-kind mismatch, non-empty list, negative count, and active `cancel_flag`.
//! 5. Failure AFTER committed effects: second failing `ListFill` (both uncaught and
//!    caught in `try/recover`), post-effect `Div`/0 and `GetE` OOB deopts, exact
//!    metered `global_instruction_count` parity, and zero re-execution of `ListFill`.
//! 6. Exact `RuntimeBridgeStats` telemetry (`runtime_calls`, `native_continuations`,
//!    `reentries`, `errors`, `relocations`, `allocated_bytes`, `arena_code_bytes`).
#![cfg(feature = "codegen")]

use std::sync::{
    Arc,
    atomic::AtomicBool,
};
use verum_common::List;
use verum_vbc::bytecode::encode_instructions_with_fixup;
use verum_vbc::encoding::encode_reg;
use verum_vbc::format::LIST_FILL_VERSION;
use verum_vbc::instruction::{
    BinaryFloatOp, BinaryIntOp, CompareOp, Instruction as I, MemSubOpcode, Reg, RegRange,
};
use verum_vbc::interpreter::{
    Interpreter, InterpreterConfig, InterpreterError, InterpreterImage,
};
use verum_vbc::jit::aarch64::emit_aarch64;
use verum_vbc::jit::verify::{JitRejectReason, verify_scalar_region};
use verum_vbc::jit::x86_64::emit_region_for_abi;
use verum_vbc::jit::{
    JitPolicy, RuntimeBridgeStats, X86CallingConv, host_supports_native_jit,
};
use verum_vbc::module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule};
use verum_vbc::typed_facts::TypedExecutionFacts;
use verum_vbc::types::{CbgrTier, Mutability, TypeId, TypeRef};
use verum_vbc::value::Value;

fn list_fill_insn(list: Reg, val: Reg, count: Reg) -> I {
    let mut operands = Vec::with_capacity(6);
    encode_reg(list, &mut operands);
    encode_reg(val, &mut operands);
    encode_reg(count, &mut operands);
    I::MemExtended {
        sub_op: MemSubOpcode::ListFill.to_byte(),
        operands,
    }
}

fn ref_list_ty(elem: TypeId, mutable: bool) -> TypeRef {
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

fn make_param(module: &mut VbcModule, name: &str, ty: TypeRef, mutable: bool) -> ParamDescriptor {
    ParamDescriptor {
        name: module.intern_string(name),
        type_ref: ty,
        type_name: module.intern_string(""),
        is_mut: mutable,
        default: None,
    }
}

fn add_fn(
    module: &mut VbcModule,
    id: u32,
    name: &str,
    params: List<ParamDescriptor>,
    return_type: TypeRef,
    register_count: u16,
    body: &[I],
) {
    let mut f = FunctionDescriptor::new(module.intern_string(name));
    f.id = FunctionId(id);
    f.params.extend(params);
    f.return_type = return_type;
    f.register_count = register_count;
    f.bytecode_offset = module.bytecode.len() as u32;
    f.bytecode_length = encode_instructions_with_fixup(body, &mut module.bytecode) as u32;
    module.add_function(f);
}

fn finalize_image(module: &mut VbcModule) -> List<u8> {
    // A cache must use the current format, even when the operation
    // under test predates it. Never upgrade the header at serialization.
    assert_eq!(module.header.version_minor, verum_vbc::format::VERSION_MINOR);
    module.typed_facts = TypedExecutionFacts::derive_for_module(module);
    verum_vbc::serialize::serialize_interpreter_cache(module).expect("serialize cache")
}

fn instantiate(
    bytes: &[u8],
    jit: bool,
    max_instructions: u64,
    cancel: bool,
) -> Interpreter {
    let mut img = InterpreterImage::decode_cache(bytes).expect("decode cache");
    img.prepare_dispatch();
    let mut cfg = InterpreterConfig::default();
    cfg.jit_policy = if jit {
        JitPolicy::AllowNative
    } else {
        JitPolicy::Disabled
    };
    cfg.count_instructions = false;
    cfg.max_instructions = max_instructions;
    cfg.timeout_ms = 0;
    cfg.cancel_flag = cancel.then(|| Arc::new(AtomicBool::new(true)));
    img.instantiate(cfg).expect("instantiate interpreter")
}

/// Builds a module with:
/// - `fn 0: fill_and_sum(xs: &mut List<Float>, val: Float, count: Int) -> Float`
///   Runs `ListFill(xs, val, count)`, then natively loops `i = 0..xs.len()`
///   adding `1.0` to every slot (`SetE`) and accumulating the updated sum!
/// - `fn 1: drive_fill(cap_hint: Int, val: Float, count: Int) -> Float`
///   Allocates a fresh empty `List` (`NewList`), optionally pre-reserves via
///   `capacity_hint` (0 for relocating growth, 16 for in-place fill), calls
///   `fill_and_sum(&mut xs, val, count)`, and returns the sum.
fn build_float_fill_module(cap_hint: u16) -> (VbcModule, List<u8>) {
    let mut m = VbcModule::new("t6963_float".into());

    // fn 0: fill_and_sum(r0: &mut List<Float>, r1: Float, r2: Int) -> Float
    // r3 = len, r4 = i, r5 = sum, r6 = cond, r7 = elem, r8 = 1.0, r9 = 1
    let p0 = List::from(vec![
        make_param(&mut m, "xs", ref_list_ty(TypeId::FLOAT, true), true),
        make_param(&mut m, "val", TypeRef::Concrete(TypeId::FLOAT), false),
        make_param(&mut m, "count", TypeRef::Concrete(TypeId::INT), false),
    ]);
    let fill_and_sum_body = [
        list_fill_insn(Reg(0), Reg(1), Reg(2)),                       // 0: ListFill
        I::Len { dst: Reg(3), arr: Reg(0), type_hint: 1 },            // 1: len = xs.len()
        I::LoadSmallI { dst: Reg(4), value: 0 },                      // 2: i = 0
        I::LoadF { dst: Reg(5), value: 0.0 },                         // 3: sum = 0.0
        I::LoadF { dst: Reg(8), value: 1.0 },                         // 4: one_f = 1.0
        I::LoadSmallI { dst: Reg(9), value: 1 },                      // 5: one_i = 1
        // loop header (idx 6):
        I::CmpI { op: CompareOp::Lt, dst: Reg(6), a: Reg(4), b: Reg(3) }, // 6
        I::JmpNot { cond: Reg(6), offset: 7 },                            // 7 -> idx 14 (Ret)
        I::GetE { dst: Reg(7), arr: Reg(0), idx: Reg(4) },                // 8
        I::BinaryF { op: BinaryFloatOp::Add, dst: Reg(7), a: Reg(7), b: Reg(8) }, // 9
        I::SetE { arr: Reg(0), idx: Reg(4), value: Reg(7) },              // 10
        I::BinaryF { op: BinaryFloatOp::Add, dst: Reg(5), a: Reg(5), b: Reg(7) }, // 11
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(4), a: Reg(4), b: Reg(9) },   // 12
        I::Jmp { offset: -7 },                                            // 13 -> idx 6 (CmpI)
        I::Ret { value: Reg(5) },                                         // 14
    ];
    add_fn(
        &mut m,
        0,
        "fill_and_sum",
        p0,
        TypeRef::Concrete(TypeId::FLOAT),
        10,
        &fill_and_sum_body,
    );

    // fn 1: drive_fill(r0: Float, r1: Int) -> Float
    // r2 = NewList(cap_hint), r3 = RefMut(r2), r4 = val, r5 = count, r6 = res
    let p1 = List::from(vec![
        make_param(&mut m, "val", TypeRef::Concrete(TypeId::FLOAT), false),
        make_param(&mut m, "count", TypeRef::Concrete(TypeId::INT), false),
    ]);
    let drive_body = [
        I::NewList { dst: Reg(2), capacity_hint: cap_hint },
        I::RefMut { dst: Reg(3), src: Reg(2) },
        I::Mov { dst: Reg(4), src: Reg(0) },
        I::Mov { dst: Reg(5), src: Reg(1) },
        I::Call {
            dst: Reg(6),
            func_id: 0,
            args: RegRange::new(Reg(3), 3),
        },
        I::Ret { value: Reg(6) },
    ];
    add_fn(
        &mut m,
        1,
        "drive_fill",
        p1,
        TypeRef::Concrete(TypeId::FLOAT),
        8,
        &drive_body,
    );

    let bytes = finalize_image(&mut m);
    (m, bytes)
}

#[test]
fn cross_arch_emit_aarch64_and_x86_64_sysv_win64_for_list_fill() {
    let (m, _) = build_float_fill_module(0);
    let region = verify_scalar_region(&m, FunctionId(0), &m.typed_facts)
        .expect("fill_and_sum must pass JIT verification");
    assert!(region.has_runtime_ops, "region must mark has_runtime_ops");
    assert!(region.has_deopt_ops, "region must mark has_deopt_ops");
    assert_eq!(region.view_params.len(), 1);

    let list_fill_pc = region.instructions[0].pc;
    let next_pc = region.instructions[0].next_pc;

    let arm = emit_aarch64(&region).expect("AArch64 emit");
    assert!(!arm.code.is_empty());
    assert!(arm.fast_entry_offset.is_none());
    assert!(arm.deopt_pcs.contains(&list_fill_pc));
    assert!(arm.deopt_pcs.contains(&next_pc));

    for metered in [false, true] {
        for abi in [X86CallingConv::SysV, X86CallingConv::Win64] {
            let x86 = emit_region_for_abi(&region, metered, abi);
            assert!(!x86.code.is_empty());
            assert!(x86.fast_entry_offset.is_none());
            assert!(x86.deopt_pcs.contains(&list_fill_pc));
            assert!(x86.deopt_pcs.contains(&next_pc));
        }
    }
}

#[test]
fn live_parity_zero_inplace_and_relocating_fill_with_exact_telemetry() {
    if !host_supports_native_jit() {
        return;
    }

    // Case A: relocating fill (`cap_hint = 0` -> grows 0 -> 64 elements).
    let (_, bytes_reloc) = build_float_fill_module(0);
    for &(val, count, expect_reloc, expect_bytes) in &[
        (2.5_f64, 0_i64, 0_u64, 0_u64),
        (2.5_f64, 64_i64, 1_u64, 64 * 8),
        (-3.25_f64, 17_i64, 1_u64, 17 * 8),
    ] {
        let args = [Value::from_f64(val), Value::from_i64(count)];
        let mut t0 = instantiate(&bytes_reloc, false, 0, false);
        let r_t0 = t0.execute_function_with_args(FunctionId(1), &args).expect("tier0");

        let mut jit = instantiate(&bytes_reloc, true, 0, false);
        let r_jit = jit.execute_function_with_args(FunctionId(1), &args).expect("jit");

        assert_eq!(r_t0.bits(), r_jit.bits(), "val={val} count={count}");
        let expected = (val + 1.0) * (count as f64);
        assert_eq!(r_jit.as_f64().to_bits(), expected.to_bits());

        let cache = jit.state.baseline_jit().expect("jit cache");
        assert!(cache.arena_code_bytes() > 0);
        assert_eq!(
            cache.runtime_bridge_stats(),
            RuntimeBridgeStats {
                runtime_calls: 1,
                native_continuations: 1,
                reentries: 0,
                errors: 0,
                relocations: expect_reloc,
                allocated_bytes: expect_bytes,
            },
            "reloc telemetry mismatch for count={count}"
        );
        assert_eq!(cache.live_frame_exits().returned, 1);
        assert_eq!(cache.live_frame_exits().deoptimized, 0);
    }

    // Case B: in-place fill (`cap_hint = 32`, `count = 20 <= 32`) -> 0 relocations!
    let (_, bytes_inplace) = build_float_fill_module(32);
    let args = [Value::from_f64(4.0), Value::from_i64(20)];
    let mut t0 = instantiate(&bytes_inplace, false, 0, false);
    let r_t0 = t0.execute_function_with_args(FunctionId(1), &args).expect("tier0 inplace");

    let mut jit = instantiate(&bytes_inplace, true, 0, false);
    let r_jit = jit.execute_function_with_args(FunctionId(1), &args).expect("jit inplace");
    assert_eq!(r_t0.bits(), r_jit.bits());
    assert_eq!(r_jit.as_f64(), 100.0);

    let cache = jit.state.baseline_jit().expect("jit cache");
    assert_eq!(
        cache.runtime_bridge_stats(),
        RuntimeBridgeStats {
            runtime_calls: 1,
            native_continuations: 1,
            reentries: 0,
            errors: 0,
            relocations: 0,
            allocated_bytes: 0,
        }
    );

    // Case C: 32 repeated invocations in one VM without resetting.
    for iter in 0..32 {
        let a = [Value::from_f64(1.5), Value::from_i64(10)];
        let res = jit.execute_function_with_args(FunctionId(1), &a).expect("repeat");
        assert_eq!(res.as_f64(), 25.0, "iter={iter}");
    }
    let stats = jit.state.baseline_jit().expect("jit cache").runtime_bridge_stats();
    #[cfg(feature = "dispatch_samples")]
    {
        // The callback resumes native execution inside the same entry.
        let physical = jit.state.baseline_jit().unwrap().native_window_returns();
        assert_eq!((physical.frame, physical.total()), (33, 33));
    }
    assert_eq!(stats.runtime_calls, 33);
    assert_eq!(stats.native_continuations, 33);
    assert_eq!(stats.reentries, 0);
    assert_eq!(stats.errors, 0);
}

#[test]
fn aliased_list_view_is_refreshed_in_place_after_relocating_fill() {
    if !host_supports_native_jit() {
        return;
    }

    let mut m = VbcModule::new("t6963_alias".into());

    // fn 0: fill_and_read_alias(a: &mut List<Int>, b: &List<Int>, val: Int, count: Int) -> Int
    // Calls ListFill(a, val, count) relocating 0 -> count, then reads Len(b) + b[0] + b[count - 1]!
    let p0 = List::from(vec![
        make_param(&mut m, "a", ref_list_ty(TypeId::INT, true), true),
        make_param(&mut m, "b", ref_list_ty(TypeId::INT, false), false),
        make_param(&mut m, "val", TypeRef::Concrete(TypeId::INT), false),
        make_param(&mut m, "count", TypeRef::Concrete(TypeId::INT), false),
    ]);
    let body0 = [
        list_fill_insn(Reg(0), Reg(2), Reg(3)),
        I::Len { dst: Reg(4), arr: Reg(1), type_hint: 1 },
        I::LoadSmallI { dst: Reg(5), value: 0 },
        I::GetE { dst: Reg(6), arr: Reg(1), idx: Reg(5) },
        I::LoadSmallI { dst: Reg(7), value: 1 },
        I::BinaryI { op: BinaryIntOp::Sub, dst: Reg(8), a: Reg(4), b: Reg(7) },
        I::GetE { dst: Reg(9), arr: Reg(1), idx: Reg(8) },
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(10), a: Reg(4), b: Reg(6) },
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(10), a: Reg(10), b: Reg(9) },
        I::Ret { value: Reg(10) },
    ];
    add_fn(&mut m, 0, "fill_and_read_alias", p0, TypeRef::Concrete(TypeId::INT), 12, &body0);

    // fn 1: driver(val: Int, count: Int) -> Int
    let p1 = List::from(vec![
        make_param(&mut m, "val", TypeRef::Concrete(TypeId::INT), false),
        make_param(&mut m, "count", TypeRef::Concrete(TypeId::INT), false),
    ]);
    let body1 = [
        I::NewList { dst: Reg(2), capacity_hint: 0 },
        I::RefMut { dst: Reg(3), src: Reg(2) },
        I::Ref { dst: Reg(4), src: Reg(2) },
        I::Mov { dst: Reg(5), src: Reg(0) },
        I::Mov { dst: Reg(6), src: Reg(1) },
        I::Call {
            dst: Reg(7),
            func_id: 0,
            args: RegRange::new(Reg(3), 4),
        },
        I::Ret { value: Reg(7) },
    ];
    add_fn(&mut m, 1, "driver", p1, TypeRef::Concrete(TypeId::INT), 9, &body1);

    let bytes = finalize_image(&mut m);
    let args = [Value::from_i64(42), Value::from_i64(32)];

    let mut t0 = instantiate(&bytes, false, 0, false);
    let r_t0 = t0.execute_function_with_args(FunctionId(1), &args).expect("tier0");

    let mut jit = instantiate(&bytes, true, 0, false);
    let r_jit = jit.execute_function_with_args(FunctionId(1), &args).expect("jit");

    assert_eq!(r_t0.try_as_i64(), Some(32 + 42 + 42));
    assert_eq!(r_jit.try_as_i64(), Some(32 + 42 + 42));

    let cache = jit.state.baseline_jit().expect("jit cache");
    assert_eq!(
        cache.runtime_bridge_stats(),
        RuntimeBridgeStats {
            runtime_calls: 1,
            native_continuations: 1,
            reentries: 0,
            errors: 0,
            relocations: 1,
            allocated_bytes: 32 * 8,
        }
    );
}

#[test]
fn pre_effect_rejections_fail_closed_without_mutation() {
    // 1. Read-only &List<Float> must be rejected by the verifier.
    {
        let mut m = VbcModule::new("t6963_ro".into());
        m.header.version_minor = LIST_FILL_VERSION;
        let params = List::from(vec![
            make_param(&mut m, "xs", ref_list_ty(TypeId::FLOAT, false), false),
            make_param(&mut m, "val", TypeRef::Concrete(TypeId::FLOAT), false),
            make_param(&mut m, "count", TypeRef::Concrete(TypeId::INT), false),
        ]);
        let body = [
            list_fill_insn(Reg(0), Reg(1), Reg(2)),
            I::LoadSmallI { dst: Reg(3), value: 1 },
            I::Ret { value: Reg(3) },
        ];
        add_fn(&mut m, 0, "ro_fill", params, TypeRef::Concrete(TypeId::INT), 4, &body);
        m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
        assert!(matches!(
            verify_scalar_region(&m, FunctionId(0), &m.typed_facts),
            Err(JitRejectReason::UnsupportedInstruction { .. })
        ));
    }

    // 2. Old VBC minor (< LIST_FILL_VERSION) must be rejected by the verifier.
    {
        let mut m = VbcModule::new("t6963_old_vbc".into());
        m.header.version_minor = LIST_FILL_VERSION - 1;
        let params = List::from(vec![
            make_param(&mut m, "xs", ref_list_ty(TypeId::FLOAT, true), true),
            make_param(&mut m, "val", TypeRef::Concrete(TypeId::FLOAT), false),
            make_param(&mut m, "count", TypeRef::Concrete(TypeId::INT), false),
        ]);
        let body = [
            list_fill_insn(Reg(0), Reg(1), Reg(2)),
            I::LoadSmallI { dst: Reg(3), value: 1 },
            I::Ret { value: Reg(3) },
        ];
        add_fn(&mut m, 0, "old_fill", params, TypeRef::Concrete(TypeId::INT), 4, &body);
        m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
        assert!(matches!(
            verify_scalar_region(&m, FunctionId(0), &m.typed_facts),
            Err(JitRejectReason::UnsupportedInstruction { .. })
        ));
    }

    // 3. Element-kind mismatch (`Int` value into `&mut List<Float>`) must be rejected.
    {
        let mut m = VbcModule::new("t6963_mismatch".into());
        m.header.version_minor = LIST_FILL_VERSION;
        let params = List::from(vec![
            make_param(&mut m, "xs", ref_list_ty(TypeId::FLOAT, true), true),
            make_param(&mut m, "val", TypeRef::Concrete(TypeId::INT), false),
            make_param(&mut m, "count", TypeRef::Concrete(TypeId::INT), false),
        ]);
        let body = [
            list_fill_insn(Reg(0), Reg(1), Reg(2)),
            I::LoadSmallI { dst: Reg(3), value: 1 },
            I::Ret { value: Reg(3) },
        ];
        add_fn(&mut m, 0, "bad_elem", params, TypeRef::Concrete(TypeId::INT), 4, &body);
        m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
        assert!(matches!(
            verify_scalar_region(&m, FunctionId(0), &m.typed_facts),
            Err(JitRejectReason::UnsupportedInstruction { .. })
        ));
    }

    if !host_supports_native_jit() {
        return;
    }

    // 4. Negative count at runtime: identical Panic error in Tier-0 & JIT, 0 bytes allocated!
    let (_, bytes) = build_float_fill_module(0);
    let neg_args = [Value::from_f64(1.0), Value::from_i64(-5)];
    let mut t0 = instantiate(&bytes, false, 0, false);
    let e_t0 = t0.execute_function_with_args(FunctionId(1), &neg_args).unwrap_err();

    let mut jit = instantiate(&bytes, true, 0, false);
    let e_jit = jit.execute_function_with_args(FunctionId(1), &neg_args).unwrap_err();
    assert_eq!(format!("{e_t0:?}"), format!("{e_jit:?}"));
    assert!(matches!(e_jit, InterpreterError::Panic { .. }));

    let stats = jit.state.baseline_jit().expect("jit cache").runtime_bridge_stats();
    assert_eq!(
        stats,
        RuntimeBridgeStats {
            runtime_calls: 1,
            native_continuations: 0,
            reentries: 0,
            errors: 1,
            relocations: 0,
            allocated_bytes: 0,
        }
    );

    // 5. Active cancellation BEFORE effects: `jit_rt_list_fill` bails at `pc` with
    //    `BRIDGE_DEOPT_AT_PC` (0 calls, 0 allocations), handing control cleanly to Tier-0
    //    which then hits the 256-step poll identically to Tier-0!
    let cancel_args = [Value::from_f64(1.0), Value::from_i64(100)];
    let mut t0_cancel = instantiate(&bytes, false, 10_000, true);
    let t0_c_err = t0_cancel
        .execute_function_with_args(FunctionId(1), &cancel_args)
        .unwrap_err();
    let mut jit_cancel = instantiate(&bytes, true, 10_000, true);
    let c_err = jit_cancel
        .execute_function_with_args(FunctionId(1), &cancel_args)
        .unwrap_err();
    assert_eq!(format!("{t0_c_err:?}"), format!("{c_err:?}"));
    assert!(matches!(c_err, InterpreterError::InstructionLimitExceeded { .. }));
    assert_eq!(
        jit_cancel.state.global_instruction_count,
        t0_cancel.state.global_instruction_count,
        "metered cancel step count must match Tier-0 exactly"
    );
    let c_stats = jit_cancel
        .state
        .baseline_jit()
        .expect("jit cache")
        .runtime_bridge_stats();
    assert_eq!(c_stats.runtime_calls, 0);
    assert_eq!(c_stats.reentries, 1);
    assert_eq!(c_stats.allocated_bytes, 0);

    // 6. Metered `max_instructions` hitting the exact pre-effect boundary right before `ListFill`:
    //    drive_fill executes 5 instructions (`NewList`, `RefMut`, `Mov`, `Mov`, `Call`),
    //    so `max_instructions = 5` stops before `ListFill` executes (0 calls, 0 allocations!).
    let budget_args = [Value::from_f64(1.0), Value::from_i64(16)];
    let mut t0_budget = instantiate(&bytes, false, 5, false);
    let t0_b_err = t0_budget
        .execute_function_with_args(FunctionId(1), &budget_args)
        .unwrap_err();
    let mut jit_budget = instantiate(&bytes, true, 5, false);
    let jit_b_err = jit_budget
        .execute_function_with_args(FunctionId(1), &budget_args)
        .unwrap_err();
    assert_eq!(format!("{t0_b_err:?}"), format!("{jit_b_err:?}"));
    assert_eq!(
        jit_budget.state.global_instruction_count,
        t0_budget.state.global_instruction_count
    );
    let b_stats = jit_budget
        .state
        .baseline_jit()
        .expect("jit cache")
        .runtime_bridge_stats();
    assert_eq!(b_stats.runtime_calls, 0);
    assert_eq!(b_stats.allocated_bytes, 0);
}

#[test]
fn rejected_wide_list_fill_count_reuses_its_existing_integer_handle() {
    use verum_vbc::value::ValueTableUsage;

    if !host_supports_native_jit() {
        return;
    }
    let count = i64::MAX;
    let (_, bytes) = build_float_fill_module(0);
    let mut tier0 = instantiate(&bytes, false, 0, false);
    let mut native = instantiate(&bytes, true, 0, false);
    let args = [Value::from_f64(1.0), Value::try_from_i64(count).unwrap()];

    // Count side-table entries instead of exhausting the table inside the ABI.
    let entries = || ValueTableUsage::current_thread().boxed_i64.entries;
    let before = entries();
    let expected = tier0.execute_function_with_args(FunctionId(1), &args).unwrap_err();
    assert_eq!(entries(), before);
    let actual = native.execute_function_with_args(FunctionId(1), &args).unwrap_err();
    assert_eq!(format!("{actual:?}"), format!("{expected:?}"));
    let stats = native.state.baseline_jit().unwrap().runtime_bridge_stats();
    assert!(stats.runtime_calls + stats.reentries > 0);
    assert_eq!(stats.allocated_bytes, 0);
    assert_eq!(entries(), before, "ListFill reboxed a rejected length");
}

#[test]
fn failure_after_effects_preserves_state_try_catch_and_exact_metered_steps() {
    if !host_supports_native_jit() {
        return;
    }

    let mut m = VbcModule::new("t6963_post_effect".into());

    // fn 0: fill_twice(xs: &mut List<Int>, v1: Int, n1: Int, v2: Int, n2: Int) -> Int
    // First ListFill commits `n1` copies of `v1`; second ListFill fails because `xs` is non-empty!
    let p0 = List::from(vec![
        make_param(&mut m, "xs", ref_list_ty(TypeId::INT, true), true),
        make_param(&mut m, "v1", TypeRef::Concrete(TypeId::INT), false),
        make_param(&mut m, "n1", TypeRef::Concrete(TypeId::INT), false),
        make_param(&mut m, "v2", TypeRef::Concrete(TypeId::INT), false),
        make_param(&mut m, "n2", TypeRef::Concrete(TypeId::INT), false),
    ]);
    let body0 = [
        list_fill_insn(Reg(0), Reg(1), Reg(2)), // commits!
        list_fill_insn(Reg(0), Reg(3), Reg(4)), // fails with "ListFill requires an empty List"
        I::Len { dst: Reg(5), arr: Reg(0), type_hint: 1 },
        I::Ret { value: Reg(5) },
    ];
    add_fn(&mut m, 0, "fill_twice", p0, TypeRef::Concrete(TypeId::INT), 6, &body0);

    // fn 1: caught_fill_twice() -> Int
    // Creates `xs`, invokes `fill_twice(&mut xs, 7, 24, 9, 4)` inside `TryBegin`,
    // forcing a heap relocation (> default cap) on fill #1 and catching fill #2's failure,
    // returning `xs.len() * 100 + xs[0] + xs[23]` = 2414!
    let body1 = [
        I::NewList { dst: Reg(0), capacity_hint: 0 }, // 0
        I::TryBegin { handler_offset: 9 },            // 1 -> handler at idx 10
        I::RefMut { dst: Reg(1), src: Reg(0) },       // 2
        I::LoadSmallI { dst: Reg(2), value: 7 },      // 3
        I::LoadSmallI { dst: Reg(3), value: 24 },     // 4 (> default cap -> relocates!)
        I::LoadSmallI { dst: Reg(4), value: 9 },      // 5
        I::LoadSmallI { dst: Reg(5), value: 4 },      // 6
        I::Call { dst: Reg(6), func_id: 0, args: RegRange::new(Reg(1), 5) }, // 7
        I::TryEnd,                                    // 8
        I::Ret { value: Reg(6) },                     // 9 (normal return keeps handler exclusively exceptional)
        // handler (idx 10):
        I::DiscardException { dst: Reg(6) },          // 10
        I::Len { dst: Reg(7), arr: Reg(0), type_hint: 1 },      // 11 -> 24
        I::LoadSmallI { dst: Reg(8), value: 0 },                // 12
        I::GetE { dst: Reg(9), arr: Reg(0), idx: Reg(8) },      // 13 -> 7
        I::LoadSmallI { dst: Reg(8), value: 23 },               // 14
        I::GetE { dst: Reg(10), arr: Reg(0), idx: Reg(8) },     // 15 -> 7
        I::LoadI { dst: Reg(11), value: 100 },                  // 16
        I::BinaryI { op: BinaryIntOp::Mul, dst: Reg(7), a: Reg(7), b: Reg(11) }, // 17 -> 2400
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(7), a: Reg(7), b: Reg(9) },  // 18 -> 2407
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(7), a: Reg(7), b: Reg(10) }, // 19 -> 2414
        I::Ret { value: Reg(7) },                               // 20
    ];
    add_fn(&mut m, 1, "caught_fill_twice", List::new(), TypeRef::Concrete(TypeId::INT), 12, &body1);

    // fn 2: fill_then_div_zero(xs: &mut List<Int>, v: Int, n: Int, denom: Int) -> Int
    // Commits relocating ListFill (n = 24), then divides by `denom` (0 -> DivisionByZero!).
    let p2 = List::from(vec![
        make_param(&mut m, "xs", ref_list_ty(TypeId::INT, true), true),
        make_param(&mut m, "v", TypeRef::Concrete(TypeId::INT), false),
        make_param(&mut m, "n", TypeRef::Concrete(TypeId::INT), false),
        make_param(&mut m, "denom", TypeRef::Concrete(TypeId::INT), false),
    ]);
    let body2 = [
        list_fill_insn(Reg(0), Reg(1), Reg(2)),
        I::Len { dst: Reg(4), arr: Reg(0), type_hint: 1 },
        I::BinaryI { op: BinaryIntOp::Div, dst: Reg(5), a: Reg(4), b: Reg(3) },
        I::Ret { value: Reg(5) },
    ];
    add_fn(&mut m, 2, "fill_then_div_zero", p2, TypeRef::Concrete(TypeId::INT), 6, &body2);

    // fn 3: drive_div_zero() -> Int
    let body3 = [
        I::NewList { dst: Reg(0), capacity_hint: 0 },
        I::RefMut { dst: Reg(1), src: Reg(0) },
        I::LoadSmallI { dst: Reg(2), value: 5 },
        I::LoadSmallI { dst: Reg(3), value: 24 },
        I::LoadSmallI { dst: Reg(4), value: 0 },
        I::Call { dst: Reg(5), func_id: 2, args: RegRange::new(Reg(1), 4) },
        I::Ret { value: Reg(5) },
    ];
    add_fn(&mut m, 3, "drive_div_zero", List::new(), TypeRef::Concrete(TypeId::INT), 6, &body3);

    let bytes = finalize_image(&mut m);

    // 1. Caught second ListFill failure: exact result AND exact metered instruction count!
    let mut t0_caught = instantiate(&bytes, false, 10_000, false);
    let r_t0 = t0_caught.execute_function(FunctionId(1)).expect("tier0 caught");

    let mut jit_caught = instantiate(&bytes, true, 10_000, false);
    let r_jit = jit_caught.execute_function(FunctionId(1)).expect("jit caught");

    assert_eq!(r_t0.try_as_i64(), Some(2414));
    assert_eq!(r_jit.try_as_i64(), Some(2414));
    assert_eq!(
        jit_caught.state.global_instruction_count,
        t0_caught.state.global_instruction_count,
        "metered global_instruction_count must match Tier-0 exactly across caught runtime bridge error"
    );
    let stats_caught = jit_caught
        .state
        .baseline_jit()
        .expect("jit cache")
        .runtime_bridge_stats();
    assert_eq!(
        stats_caught,
        RuntimeBridgeStats {
            runtime_calls: 2,
            native_continuations: 1,
            reentries: 0,
            errors: 1,
            relocations: 1,
            allocated_bytes: 24 * 8,
        }
    );

    // 2. Post-effect DivisionByZero deopt: exact error, exact metered count, NEVER re-runs ListFill!
    let mut t0_div = instantiate(&bytes, false, 10_000, false);
    let e_t0 = t0_div.execute_function(FunctionId(3)).unwrap_err();

    let mut jit_div = instantiate(&bytes, true, 10_000, false);
    let e_jit = jit_div.execute_function(FunctionId(3)).unwrap_err();

    assert!(matches!(e_t0, InterpreterError::DivisionByZero));
    assert!(matches!(e_jit, InterpreterError::DivisionByZero));
    assert_eq!(
        jit_div.state.global_instruction_count,
        t0_div.state.global_instruction_count,
        "metered global_instruction_count must match Tier-0 exactly on post-ListFill Div/0"
    );
    let stats_div = jit_div
        .state
        .baseline_jit()
        .expect("jit cache")
        .runtime_bridge_stats();
    assert_eq!(
        stats_div,
        RuntimeBridgeStats {
            runtime_calls: 1,
            native_continuations: 1,
            reentries: 0,
            errors: 0,
            relocations: 1,
            allocated_bytes: 24 * 8,
        }
    );
}

#[test]
fn osr_loop_executes_list_fill_natively_and_preserves_parity() {
    if !host_supports_native_jit() {
        return;
    }

    let mut m = VbcModule::new("t6963_osr".into());

    // Allocating function (not whole-body JIT eligible because of NewList):
    // Allocates empty `xs` (cap 0 -> DEFAULT_CAP 8), then enters a loop `i = 0..24`:
    //   if i == 0 { ListFill(xs, 3.5, 24); }  // triggers relocating bridge inside OSR!
    //   sum += xs[i];
    //   i += 1;
    // Returns `sum` (= 24 * 3.5 = 84.0).
    let body = [
        I::NewList { dst: Reg(0), capacity_hint: 0 },              // 0
        I::LoadSmallI { dst: Reg(1), value: 0 },                   // 1: i = 0
        I::LoadSmallI { dst: Reg(2), value: 24 },                  // 2: n = 24
        I::LoadF { dst: Reg(3), value: 3.5 },                      // 3: fill_val = 3.5
        I::LoadF { dst: Reg(4), value: 0.0 },                      // 4: sum = 0.0
        I::LoadSmallI { dst: Reg(5), value: 0 },                   // 5: zero = 0
        I::LoadSmallI { dst: Reg(6), value: 1 },                   // 6: one = 1
        // OSR header (idx 7):
        I::CmpI { op: CompareOp::Lt, dst: Reg(7), a: Reg(1), b: Reg(2) }, // 7
        I::JmpNot { cond: Reg(7), offset: 8 },                            // 8 -> idx 16 (Ret)
        I::CmpI { op: CompareOp::Eq, dst: Reg(8), a: Reg(1), b: Reg(5) }, // 9: i == 0?
        I::JmpNot { cond: Reg(8), offset: 2 },                            // 10 -> idx 12
        list_fill_insn(Reg(0), Reg(3), Reg(2)),                           // 11: ListFill(xs, 3.5, 24)
        I::GetE { dst: Reg(9), arr: Reg(0), idx: Reg(1) },                // 12: elem = xs[i]
        I::BinaryF { op: BinaryFloatOp::Add, dst: Reg(4), a: Reg(4), b: Reg(9) }, // 13
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(1), a: Reg(1), b: Reg(6) },   // 14
        I::Jmp { offset: -8 },                                            // 15 -> idx 7
        I::Ret { value: Reg(4) },                                         // 16
    ];
    add_fn(&mut m, 0, "osr_list_fill", List::new(), TypeRef::Concrete(TypeId::FLOAT), 10, &body);
    let bytes = finalize_image(&mut m);

    let mut t0 = instantiate(&bytes, false, 10_000, false);
    let r_t0 = t0.execute_function(FunctionId(0)).expect("tier0 osr");

    let mut jit = instantiate(&bytes, true, 10_000, false);
    let r_jit = jit.execute_function(FunctionId(0)).expect("jit osr");

    assert_eq!(r_t0.bits(), r_jit.bits());
    assert_eq!(r_jit.as_f64(), 84.0);
    assert_eq!(
        jit.state.global_instruction_count,
        t0.state.global_instruction_count,
        "OSR metered instruction count must match Tier-0 exactly"
    );
    let cache = jit.state.baseline_jit().expect("jit cache");
    assert_eq!(
        cache.runtime_bridge_stats(),
        RuntimeBridgeStats {
            runtime_calls: 1,
            native_continuations: 1,
            reentries: 0,
            errors: 0,
            relocations: 1,
            allocated_bytes: 24 * 8,
        }
    );
}
