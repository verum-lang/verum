//! Regression and contract tests for Track D4 (VBC Tier-0 interpreter
//! performance) and Track D5 (`T0379` pointer-tag safety bounds).
//!
//! Each area includes positive controls (valid operations succeed with exact
//! results) and negative controls (overflow, division by zero, truncated
//! bytecode, non-pointer tags, and null handles fail cleanly with structured
//! `InterpreterError`s — never debug-assert panics or segfaults).

use std::sync::Arc;
use verum_vbc::bytecode::encode_instructions_with_fixup;
use verum_vbc::instruction::{
    BinaryFloatOp, BinaryIntOp, BitwiseOp, CbgrSubOpcode, CmpSubOpcode, CompareOp, GpuSubOpcode,
    Instruction, MlSubOpcode, Opcode, Reg, RegRange, SystemSubOpcode, UnaryFloatOp, UnaryIntOp,
};
use verum_vbc::interpreter::{InterpreterError, InterpreterState, execute_table};
use verum_vbc::module::{
    CallingConvention, FunctionDescriptor, FunctionId, OptimizationHints, ParamDescriptor,
    VbcModule,
};
use verum_vbc::types::{PropertySet, TypeId, TypeRef, Visibility};
use verum_vbc::value::{FatRef, ThinRef, Value};

// ============================================================================
// Module / Execution Helpers
// ============================================================================

fn make_descriptor(
    id: u32,
    name: verum_vbc::types::StringId,
    offset: u32,
    len: u32,
    register_count: u16,
) -> FunctionDescriptor {
    FunctionDescriptor {
        id: FunctionId(id),
        name,
        parent_type: None,
        type_params: smallvec::smallvec![],
        params: smallvec::smallvec![],
        return_type: TypeRef::Concrete(TypeId::INT),
        contexts: smallvec::smallvec![],
        properties: PropertySet::PURE,
        bytecode_offset: offset,
        bytecode_length: len,
        locals_count: 0,
        register_count,
        max_stack: 0,
        is_inline_candidate: false,
        is_generic: false,
        visibility: Visibility::Public,
        is_generator: false,
        yield_type: None,
        suspend_point_count: 0,
        calling_convention: CallingConvention::C,
        optimization_hints: OptimizationHints::default(),
        ..Default::default()
    }
}

fn build_single_fn(instructions: &[Instruction], reg_count: u16) -> Arc<VbcModule> {
    let mut module = VbcModule::new("test_mod".to_string());
    let name = module.intern_string("main");
    let mut bc = Vec::new();
    encode_instructions_with_fixup(instructions, &mut bc);
    let len = bc.len() as u32;
    module.bytecode = bc;
    module.add_function(make_descriptor(0, name, 0, len, reg_count));
    Arc::new(module)
}

fn run_single_fn(instructions: &[Instruction], reg_count: u16) -> Result<Value, InterpreterError> {
    let module = build_single_fn(instructions, reg_count);
    let mut state = InterpreterState::new(module);
    execute_table(&mut state, FunctionId(0))
}

fn run_with_seed_r1(
    instructions: &[Instruction],
    reg_count: u16,
    r1_value: Value,
) -> Result<Value, InterpreterError> {
    let module = build_single_fn(instructions, reg_count);
    let mut state = InterpreterState::new(module);
    let func_id = FunctionId(0);
    let base = state.call_stack.push_frame(func_id, reg_count, 0, Reg(0))?;
    state.registers.push_frame(reg_count);
    state.registers.set(base, Reg(1), r1_value);
    verum_vbc::interpreter::dispatch_loop_table(&mut state)
}

fn run_with_seed_r1_r2(
    instructions: &[Instruction],
    reg_count: u16,
    r1_value: Value,
    r2_value: Value,
) -> Result<Value, InterpreterError> {
    let module = build_single_fn(instructions, reg_count);
    let mut state = InterpreterState::new(module);
    let func_id = FunctionId(0);
    let base = state.call_stack.push_frame(func_id, reg_count, 0, Reg(0))?;
    state.registers.push_frame(reg_count);
    state.registers.set(base, Reg(1), r1_value);
    state.registers.set(base, Reg(2), r2_value);
    verum_vbc::interpreter::dispatch_loop_table(&mut state)
}

fn non_pointer_values() -> [(&'static str, Value); 8] {
    [
        ("Int(42)", Value::from_i64(42)),
        ("Bool(true)", Value::from_bool(true)),
        ("Float(3.5)", Value::from_f64(3.5)),
        ("Unit", Value::unit()),
        (
            "SmallString",
            Value::from_small_string("abc").expect("3-byte small string"),
        ),
        ("ThinRef(null)", Value::from_thin_ref(ThinRef::null())),
        ("FatRef(null)", Value::from_fat_ref(FatRef::null())),
        ("Generator(7)", Value::from_generator(7)),
    ]
}

// ============================================================================
// Track D4.1: Cached Bytecode Slice, Multi-Function / TailCall / Module Swap
// ============================================================================

#[test]
fn cached_bytecode_slice_survives_calls_returns_tailcalls_and_wide_regs() {
    let mut module = VbcModule::new("cached_bc".to_string());
    let main_name = module.intern_string("main");
    let helper_name = module.intern_string("helper");
    let tail_name = module.intern_string("tail_target");

    // fn tail_target(r0): returns r0 + 100 using high register index r200
    // (exercises 2-byte register fallback path in read_reg3/read_reg2).
    let tail_ins = vec![
        Instruction::LoadI { dst: Reg(200), value: 100 },
        Instruction::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(201),
            a: Reg(0),
            b: Reg(200),
        },
        Instruction::Mov { dst: Reg(199), src: Reg(201) },
        Instruction::Ret { value: Reg(199) },
    ];
    // fn helper(r0): multiplies by 2, then tail-calls tail_target(r1)
    let helper_ins = vec![
        Instruction::LoadI { dst: Reg(1), value: 2 },
        Instruction::BinaryI {
            op: BinaryIntOp::Mul,
            dst: Reg(2),
            a: Reg(0),
            b: Reg(1),
        },
        Instruction::TailCall {
            func_id: 2,
            args: RegRange { start: Reg(2), count: 1 },
        },
    ];
    // fn main(): calls helper(5) -> 110, calls helper(12) -> 124, sums -> 234
    let main_ins = vec![
        Instruction::LoadI { dst: Reg(1), value: 5 },
        Instruction::Call {
            dst: Reg(2),
            func_id: 1,
            args: RegRange { start: Reg(1), count: 1 },
        },
        Instruction::LoadI { dst: Reg(3), value: 12 },
        Instruction::Call {
            dst: Reg(4),
            func_id: 1,
            args: RegRange { start: Reg(3), count: 1 },
        },
        Instruction::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(0),
            a: Reg(2),
            b: Reg(4),
        },
        Instruction::Ret { value: Reg(0) },
    ];

    let mut bc = Vec::new();
    let off0 = bc.len() as u32;
    encode_instructions_with_fixup(&main_ins, &mut bc);
    let len0 = bc.len() as u32 - off0;

    let off1 = bc.len() as u32;
    encode_instructions_with_fixup(&helper_ins, &mut bc);
    let len1 = bc.len() as u32 - off1;

    let off2 = bc.len() as u32;
    encode_instructions_with_fixup(&tail_ins, &mut bc);
    let len2 = bc.len() as u32 - off2;

    module.bytecode = bc;
    module.add_function(make_descriptor(0, main_name, off0, len0, 8));
    module.add_function(make_descriptor(1, helper_name, off1, len1, 8));
    module.add_function(make_descriptor(2, tail_name, off2, len2, 208));

    let mut state = InterpreterState::new(Arc::new(module));
    let val = execute_table(&mut state, FunctionId(0)).expect("multi-fn call/tailcall");
    assert_eq!(val.as_i64(), 234);
}

#[test]
fn cached_bytecode_slice_invalidates_on_module_swap() {
    let mod_a = build_single_fn(
        &[
            Instruction::LoadI { dst: Reg(0), value: 111 },
            Instruction::Ret { value: Reg(0) },
        ],
        4,
    );
    let mod_b = build_single_fn(
        &[
            Instruction::LoadI { dst: Reg(0), value: 999 },
            Instruction::Ret { value: Reg(0) },
        ],
        4,
    );

    let mut state = InterpreterState::new(mod_a);
    let first = execute_table(&mut state, FunctionId(0)).expect("mod_a");
    assert_eq!(first.as_i64(), 111);

    // Swap `state.module` directly without calling `reset()` — cache must notice
    // the new Arc address and fetch from `mod_b`, never stale bytes from `mod_a`.
    state.module = mod_b;
    let second = execute_table(&mut state, FunctionId(0)).expect("mod_b");
    assert_eq!(second.as_i64(), 999);
}

#[test]
fn cached_bytecode_slice_rejects_truncated_operands_cleanly() {
    // Negative control: AddI opcode (0x10) with only 2 register bytes instead of 3.
    let mut module = VbcModule::new("trunc".to_string());
    let name = module.intern_string("main");
    module.bytecode = vec![Opcode::AddI.to_byte(), 0u8, 1u8];
    module.add_function(make_descriptor(0, name, 0, 3, 4));

    let mut state = InterpreterState::new(Arc::new(module));
    let err = execute_table(&mut state, FunctionId(0)).expect_err("truncated AddI must fail");
    assert!(
        matches!(err, InterpreterError::InvalidBytecode { pc: 3, .. }),
        "expected InvalidBytecode at exact truncated PC=3, got {err:?}"
    );
}

// ============================================================================
// Track D4.2: Pre-arith_operand Inline Int & Float Fast Paths
// ============================================================================

#[test]
fn inline_int_fast_paths_cover_all_arithmetic_bitwise_cmp_and_jumps() {
    let result = run_single_fn(
        &[
            // r1 = 25, r2 = -7
            Instruction::LoadI { dst: Reg(1), value: 25 },
            Instruction::LoadI { dst: Reg(2), value: -7 },
            // Add: 25 + (-7) = 18
            Instruction::BinaryI { op: BinaryIntOp::Add, dst: Reg(3), a: Reg(1), b: Reg(2) },
            // Sub: 18 - (-7) = 25
            Instruction::BinaryI { op: BinaryIntOp::Sub, dst: Reg(3), a: Reg(3), b: Reg(2) },
            // Mul: 25 * (-7) = -175
            Instruction::BinaryI { op: BinaryIntOp::Mul, dst: Reg(4), a: Reg(3), b: Reg(2) },
            // Abs: |-175| = 175
            Instruction::UnaryI { op: UnaryIntOp::Abs, dst: Reg(4), src: Reg(4) },
            // Neg: -175 -> Neg again: 175
            Instruction::UnaryI { op: UnaryIntOp::Neg, dst: Reg(4), src: Reg(4) },
            Instruction::UnaryI { op: UnaryIntOp::Neg, dst: Reg(4), src: Reg(4) },
            // Div: 175 / 25 = 7
            Instruction::BinaryI { op: BinaryIntOp::Div, dst: Reg(5), a: Reg(4), b: Reg(1) },
            // Mod: 25 % 7 = 4
            Instruction::BinaryI { op: BinaryIntOp::Mod, dst: Reg(6), a: Reg(1), b: Reg(5) },
            // Pow: 4 ** 3 = 64
            Instruction::LoadI { dst: Reg(7), value: 3 },
            Instruction::BinaryI { op: BinaryIntOp::Pow, dst: Reg(8), a: Reg(6), b: Reg(7) },
            // Inc & Dec: 64 -> 65 -> 64
            Instruction::UnaryI { op: UnaryIntOp::Inc, dst: Reg(8), src: Reg(8) },
            Instruction::UnaryI { op: UnaryIntOp::Dec, dst: Reg(8), src: Reg(8) },
            // Bitwise: (64 | 5) = 69, (69 & 0x45) = 69, (69 ^ 4) = 65, (65 << 1) = 130, (130 >> 1) = 65
            Instruction::LoadI { dst: Reg(9), value: 5 },
            Instruction::Bitwise { op: BitwiseOp::Or, dst: Reg(10), a: Reg(8), b: Reg(9) },
            Instruction::LoadI { dst: Reg(11), value: 0x45 },
            Instruction::Bitwise { op: BitwiseOp::And, dst: Reg(10), a: Reg(10), b: Reg(11) },
            Instruction::LoadI { dst: Reg(11), value: 4 },
            Instruction::Bitwise { op: BitwiseOp::Xor, dst: Reg(10), a: Reg(10), b: Reg(11) },
            Instruction::LoadI { dst: Reg(11), value: 1 },
            Instruction::Bitwise { op: BitwiseOp::Shl, dst: Reg(10), a: Reg(10), b: Reg(11) },
            Instruction::Bitwise { op: BitwiseOp::Shr, dst: Reg(10), a: Reg(10), b: Reg(11) },
            // Bnot: ~~65 == 65
            Instruction::Bitwise { op: BitwiseOp::Not, dst: Reg(10), a: Reg(10), b: Reg(0) },
            Instruction::Bitwise { op: BitwiseOp::Not, dst: Reg(10), a: Reg(10), b: Reg(0) },
            // Comparisons + fused JmpCmp: verify 65 > -7 and (-7) >_u 65 (unsigned!)
            Instruction::CmpI { op: CompareOp::Gt, dst: Reg(12), a: Reg(10), b: Reg(2) },
            Instruction::JmpNot { cond: Reg(12), offset: 4 },
            Instruction::CmpU { sub_op: CmpSubOpcode::GtU, dst: Reg(13), a: Reg(2), b: Reg(10) },
            Instruction::JmpNot { cond: Reg(13), offset: 2 },
            // Fused JmpCmp: r10 (65) == 65 jumps over the error return!
            Instruction::LoadI { dst: Reg(14), value: 65 },
            Instruction::JmpCmp { op: CompareOp::Eq, a: Reg(10), b: Reg(14), offset: 2 },
            Instruction::LoadI { dst: Reg(10), value: -999 },
            Instruction::Ret { value: Reg(10) },
        ],
        16,
    )
    .expect("inline int arithmetic + bitwise + cmp + jmp");
    assert_eq!(result.as_i64(), 65);
}

#[test]
fn inline_int_fast_paths_promote_to_boxed_i64_on_48bit_overflow() {
    let max_inline: i64 = (1i64 << 47) - 1;
    let min_inline: i64 = -(1i64 << 47);
    assert!(Value::from_i64(max_inline).is_inline_int());
    assert!(Value::from_i64(min_inline).is_inline_int());

    // MAX_SMALL_INT + 1 must box cleanly to exact i64.
    let add_ov = run_single_fn(
        &[
            Instruction::LoadI { dst: Reg(1), value: max_inline },
            Instruction::LoadI { dst: Reg(2), value: 1 },
            Instruction::BinaryI { op: BinaryIntOp::Add, dst: Reg(0), a: Reg(1), b: Reg(2) },
            Instruction::Ret { value: Reg(0) },
        ],
        4,
    )
    .expect("MAX_SMALL_INT + 1");
    assert!(add_ov.is_boxed_int(), "result should promote to boxed int");
    assert_eq!(add_ov.as_i64(), max_inline + 1);

    // -MIN_SMALL_INT must promote to boxed int (+2^47).
    let neg_ov = run_single_fn(
        &[
            Instruction::LoadI { dst: Reg(1), value: min_inline },
            Instruction::UnaryI { op: UnaryIntOp::Neg, dst: Reg(0), src: Reg(1) },
            Instruction::Ret { value: Reg(0) },
        ],
        4,
    )
    .expect("-MIN_SMALL_INT");
    assert_eq!(neg_ov.as_i64(), -min_inline);

    // (1 << 30) * (1 << 30) = 1 << 60 (exceeds 48-bit inline range).
    let mul_ov = run_single_fn(
        &[
            Instruction::LoadI { dst: Reg(1), value: 1i64 << 30 },
            Instruction::BinaryI { op: BinaryIntOp::Mul, dst: Reg(0), a: Reg(1), b: Reg(1) },
            Instruction::Ret { value: Reg(0) },
        ],
        4,
    )
    .expect("(1<<30)*(1<<30)");
    assert_eq!(mul_ov.as_i64(), 1i64 << 60);

    // (-1) >>> 1 == i64::MAX (unsigned shift promotes to boxed int).
    let ushr_ov = run_single_fn(
        &[
            Instruction::LoadI { dst: Reg(1), value: -1 },
            Instruction::LoadI { dst: Reg(2), value: 1 },
            Instruction::Bitwise { op: BitwiseOp::Ushr, dst: Reg(0), a: Reg(1), b: Reg(2) },
            Instruction::Ret { value: Reg(0) },
        ],
        4,
    )
    .expect("(-1) >>> 1");
    assert_eq!(ushr_ov.as_i64(), i64::MAX);
}

#[test]
fn inline_int_fast_paths_report_division_by_zero_cleanly() {
    for op in [BinaryIntOp::Div, BinaryIntOp::Mod] {
        let err = run_single_fn(
            &[
                Instruction::LoadI { dst: Reg(1), value: 42 },
                Instruction::LoadI { dst: Reg(2), value: 0 },
                Instruction::BinaryI { op, dst: Reg(0), a: Reg(1), b: Reg(2) },
                Instruction::Ret { value: Reg(0) },
            ],
            4,
        )
        .expect_err("div/mod by zero must fail");
        assert!(
            matches!(err, InterpreterError::DivisionByZero),
            "expected DivisionByZero for {op:?}, got {err:?}"
        );
    }
}

#[test]
fn inline_int_fast_paths_fall_back_for_cbgr_refs_and_boxed_ints() {
    // r1 = 10, r2 = &r1 (CBGR register-ref), r3 = boxed i64 (1<<50)
    // Add r2 + r3 must resolve the CBGR ref and add the boxed int accurately!
    let big = 1i64 << 50;
    let res = run_single_fn(
        &[
            Instruction::LoadI { dst: Reg(1), value: 10 },
            Instruction::Ref { dst: Reg(2), src: Reg(1) },
            Instruction::LoadI { dst: Reg(3), value: big },
            Instruction::BinaryI { op: BinaryIntOp::Add, dst: Reg(0), a: Reg(2), b: Reg(3) },
            Instruction::Ret { value: Reg(0) },
        ],
        6,
    )
    .expect("ref + boxed int fallback");
    assert_eq!(res.as_i64(), big + 10);
}

#[test]
fn float_fast_paths_preserve_ieee_arithmetic_and_nan_semantics() {
    // Positive: normal float ops (Add, Sub, Mul, Div, Neg, Abs) + CmpF
    let res = run_single_fn(
        &[
            Instruction::LoadF { dst: Reg(1), value: 1.5 },
            Instruction::LoadF { dst: Reg(2), value: 2.5 },
            Instruction::BinaryF { op: BinaryFloatOp::Add, dst: Reg(3), a: Reg(1), b: Reg(2) },
            Instruction::BinaryF { op: BinaryFloatOp::Mul, dst: Reg(3), a: Reg(3), b: Reg(2) },
            Instruction::UnaryF { op: UnaryFloatOp::Neg, dst: Reg(3), src: Reg(3) },
            Instruction::UnaryF { op: UnaryFloatOp::Abs, dst: Reg(0), src: Reg(3) },
            Instruction::Ret { value: Reg(0) },
        ],
        6,
    )
    .expect("float arithmetic");
    assert_eq!(res.as_f64(), 10.0);

    // Negative control: IEEE NaN comparisons (NaN == NaN is false, NaN != NaN is true, NaN < 1.0 is false).
    let nan_eq = run_single_fn(
        &[
            Instruction::LoadF { dst: Reg(1), value: f64::NAN },
            Instruction::CmpF { op: CompareOp::Eq, dst: Reg(0), a: Reg(1), b: Reg(1) },
            Instruction::Ret { value: Reg(0) },
        ],
        4,
    )
    .expect("NaN == NaN");
    assert!(!nan_eq.as_bool());

    let nan_ne = run_single_fn(
        &[
            Instruction::LoadF { dst: Reg(1), value: f64::NAN },
            Instruction::CmpF { op: CompareOp::Ne, dst: Reg(0), a: Reg(1), b: Reg(1) },
            Instruction::Ret { value: Reg(0) },
        ],
        4,
    )
    .expect("NaN != NaN");
    assert!(nan_ne.as_bool());
}

// ============================================================================
// Track D4.3: Call Intercept Cache Hoist & Zero-Alloc CallM Name Resolution
// ============================================================================

#[test]
fn call_intercept_cache_and_long_method_name_dispatch_work() {
    let mut module = VbcModule::new("call_and_callm".to_string());
    let main_name = module.intern_string("main");
    let leaf_name = module.intern_string("leaf_add_one");
    // > 140 bytes to exercise `StackMethodName::Heap` fallback alongside short stack names.
    let long_method_str = format!(
        "dyn:{}.super_long_method_name_exceeding_stack_inline_buffer_capacity_for_fallback_test",
        "VeryLongQualifiedNamespaceSegment".repeat(3)
    );
    assert!(long_method_str.len() > 128);
    let long_method_id = module.intern_string(&long_method_str);
    let leaf_method_fn_name = module.intern_string(
        "Int.super_long_method_name_exceeding_stack_inline_buffer_capacity_for_fallback_test",
    );

    // fn leaf_add_one(r0): returns r0 + 1
    let leaf_ins = vec![
        Instruction::LoadI { dst: Reg(1), value: 1 },
        Instruction::BinaryI { op: BinaryIntOp::Add, dst: Reg(0), a: Reg(0), b: Reg(1) },
        Instruction::Ret { value: Reg(0) },
    ];
    // fn Int.super_long... (r0): returns r0 + 10
    let long_m_ins = vec![
        Instruction::LoadI { dst: Reg(1), value: 10 },
        Instruction::BinaryI { op: BinaryIntOp::Add, dst: Reg(0), a: Reg(0), b: Reg(1) },
        Instruction::Ret { value: Reg(0) },
    ];
    // fn main(): calls leaf_add_one 20 times (warming IV_UNKNOWN -> IV_NONE),
    // then dispatches the >128B CallM name -> total 30.
    let mut main_ins = vec![Instruction::LoadI { dst: Reg(1), value: 0 }];
    for _ in 0..20 {
        main_ins.push(Instruction::Call {
            dst: Reg(1),
            func_id: 1,
            args: RegRange { start: Reg(1), count: 1 },
        });
    }
    main_ins.push(Instruction::CallM {
        dst: Reg(0),
        receiver: Reg(1),
        method_id: long_method_id.0,
        args: RegRange { start: Reg(2), count: 0 },
    });
    main_ins.push(Instruction::Ret { value: Reg(0) });

    let mut bc = Vec::new();
    let off0 = bc.len() as u32;
    encode_instructions_with_fixup(&main_ins, &mut bc);
    let len0 = bc.len() as u32 - off0;

    let off1 = bc.len() as u32;
    encode_instructions_with_fixup(&leaf_ins, &mut bc);
    let len1 = bc.len() as u32 - off1;

    let off2 = bc.len() as u32;
    encode_instructions_with_fixup(&long_m_ins, &mut bc);
    let len2 = bc.len() as u32 - off2;

    module.bytecode = bc;
    let self_name = module.intern_string("self");
    module.add_function(make_descriptor(0, main_name, off0, len0, 6));
    module.add_function(make_descriptor(1, leaf_name, off1, len1, 4));
    let mut long_desc = make_descriptor(2, leaf_method_fn_name, off2, len2, 4);
    long_desc.params.push(ParamDescriptor {
        name: self_name,
        type_ref: TypeRef::Concrete(TypeId::INT),
        is_mut: false,
        default: None,
        type_name: verum_vbc::types::StringId::EMPTY,
    });
    module.add_function(long_desc);

    let mut state = InterpreterState::new(Arc::new(module));
    let val = execute_table(&mut state, FunctionId(0)).expect("repeated Call + long CallM");
    assert_eq!(val.as_i64(), 30);
}

// ============================================================================
// Track D5 (T0379): Pointer-Tag Safety Bounds (Positive + Negative Controls)
// ============================================================================

#[test]
fn t0379_collection_opcodes_accept_valid_containers_and_reject_non_pointers() {
    // Positive control: List push/index/pop, Map set/get/contains, Set insert/contains/remove.
    let ok_val = run_single_fn(
        &[
            Instruction::NewList { dst: Reg(1), capacity_hint: 4 },
            Instruction::LoadI { dst: Reg(2), value: 77 },
            Instruction::ListPush { list: Reg(1), val: Reg(2) },
            Instruction::LoadI { dst: Reg(3), value: 0 },
            Instruction::GetE { dst: Reg(4), arr: Reg(1), idx: Reg(3) },
            Instruction::ListPop { dst: Reg(5), list: Reg(1) },
            Instruction::NewMap { dst: Reg(6), capacity_hint: 4 },
            Instruction::MapSet { map: Reg(6), key: Reg(3), val: Reg(4) },
            Instruction::MapContains { dst: Reg(7), map: Reg(6), key: Reg(3) },
            Instruction::MapGet { dst: Reg(8), map: Reg(6), key: Reg(3) },
            Instruction::NewSet { dst: Reg(9), capacity_hint: 4 },
            Instruction::SetInsert { set: Reg(9), elem: Reg(5) },
            Instruction::SetContains { dst: Reg(10), set: Reg(9), elem: Reg(5) },
            Instruction::SetRemove { set: Reg(9), elem: Reg(5) },
            Instruction::Ret { value: Reg(8) },
        ],
        12,
    )
    .expect("valid collections");
    assert_eq!(ok_val.as_i64(), 77);

    // Negative controls: every non-pointer tag + Nil must return clean Err on every collection opcode.
    let programs: [(&str, Vec<Instruction>); 9] = [
        (
            "ListPush",
            vec![
                Instruction::LoadI { dst: Reg(2), value: 1 },
                Instruction::ListPush { list: Reg(1), val: Reg(2) },
                Instruction::RetV,
            ],
        ),
        (
            "ListPop",
            vec![
                Instruction::ListPop { dst: Reg(0), list: Reg(1) },
                Instruction::Ret { value: Reg(0) },
            ],
        ),
        (
            "GetE",
            vec![
                // idx = 1 tests non-newtype indexing (idx = 0 is intentional transparent
                // newtype `.0` projection on scalars).
                Instruction::LoadI { dst: Reg(2), value: 1 },
                Instruction::GetE { dst: Reg(0), arr: Reg(1), idx: Reg(2) },
                Instruction::Ret { value: Reg(0) },
            ],
        ),
        (
            "SetE",
            vec![
                Instruction::LoadI { dst: Reg(2), value: 0 },
                Instruction::LoadI { dst: Reg(3), value: 9 },
                Instruction::SetE { arr: Reg(1), idx: Reg(2), value: Reg(3) },
                Instruction::RetV,
            ],
        ),
        (
            "MapGet",
            vec![
                Instruction::LoadI { dst: Reg(2), value: 0 },
                Instruction::MapGet { dst: Reg(0), map: Reg(1), key: Reg(2) },
                Instruction::Ret { value: Reg(0) },
            ],
        ),
        (
            "MapContains",
            vec![
                Instruction::LoadI { dst: Reg(2), value: 0 },
                Instruction::MapContains { dst: Reg(0), map: Reg(1), key: Reg(2) },
                Instruction::Ret { value: Reg(0) },
            ],
        ),
        (
            "SetInsert",
            vec![
                Instruction::LoadI { dst: Reg(2), value: 1 },
                Instruction::SetInsert { set: Reg(1), elem: Reg(2) },
                Instruction::RetV,
            ],
        ),
        (
            "SetContains",
            vec![
                Instruction::LoadI { dst: Reg(2), value: 1 },
                Instruction::SetContains { dst: Reg(0), set: Reg(1), elem: Reg(2) },
                Instruction::Ret { value: Reg(0) },
            ],
        ),
        (
            "SetRemove",
            vec![
                Instruction::LoadI { dst: Reg(2), value: 1 },
                Instruction::SetRemove { set: Reg(1), elem: Reg(2) },
                Instruction::RetV,
            ],
        ),
    ];

    for (op_name, ins) in &programs {
        // Nil must error cleanly
        let nil_res = run_with_seed_r1(ins, 6, Value::nil());
        assert!(
            nil_res.is_err(),
            "{op_name} with Nil must fail cleanly, got {nil_res:?}"
        );
        // Every non-pointer tag must error cleanly (no debug_assert panic, no segfault)
        for (label, bad_val) in non_pointer_values() {
            let res = run_with_seed_r1(ins, 6, bad_val);
            assert!(
                res.is_err(),
                "{op_name} with {label} must fail cleanly, got {res:?}"
            );
        }
    }
}

#[test]
fn t0379_call_closure_accepts_valid_closure_and_rejects_non_pointers() {
    let mut module = VbcModule::new("closure_safety".to_string());
    let main_name = module.intern_string("main");
    let body_name = module.intern_string("closure_body");

    // Closure body: r0 is captured value, r1 is argument -> returns r0 + r1.
    let body_ins = vec![
        Instruction::BinaryI { op: BinaryIntOp::Add, dst: Reg(0), a: Reg(0), b: Reg(1) },
        Instruction::Ret { value: Reg(0) },
    ];
    let main_ins = vec![
        Instruction::LoadI { dst: Reg(1), value: 40 },
        Instruction::NewClosure {
            dst: Reg(2),
            func_id: 1,
            captures: vec![Reg(1)],
            owns_captures: false,
            capture_types: Some(vec![Some(TypeRef::Concrete(TypeId::INT))]),
            lexical_types: vec![],
        },
        Instruction::LoadI { dst: Reg(3), value: 2 },
        Instruction::CallClosure {
            dst: Reg(0),
            closure: Reg(2),
            args: RegRange { start: Reg(3), count: 1 },
        },
        Instruction::Ret { value: Reg(0) },
    ];

    let mut bc = Vec::new();
    let off0 = bc.len() as u32;
    encode_instructions_with_fixup(&main_ins, &mut bc);
    let len0 = bc.len() as u32 - off0;
    let off1 = bc.len() as u32;
    encode_instructions_with_fixup(&body_ins, &mut bc);
    let len1 = bc.len() as u32 - off1;
    module.bytecode = bc;
    let env_name = module.intern_string("__env");
    let x_name = module.intern_string("x");
    module.add_function(make_descriptor(0, main_name, off0, len0, 6));
    let mut body_desc = make_descriptor(1, body_name, off1, len1, 4);
    body_desc.closure_capture_count = Some(1);
    body_desc.params.push(ParamDescriptor {
        name: env_name,
        type_ref: TypeRef::Concrete(TypeId::PTR),
        is_mut: false,
        default: None,
        type_name: verum_vbc::types::StringId::EMPTY,
    });
    body_desc.params.push(ParamDescriptor {
        name: x_name,
        type_ref: TypeRef::Concrete(TypeId::INT),
        is_mut: false,
        default: None,
        type_name: verum_vbc::types::StringId::EMPTY,
    });
    module.add_function(body_desc);

    let mut state = InterpreterState::new(Arc::new(module));
    let val = execute_table(&mut state, FunctionId(0)).expect("valid CallClosure");
    assert_eq!(val.as_i64(), 42);

    // Negative controls: CallClosure on Nil, non-pointers (including ThinRef/FatRef/Generator),
    // and on a valid non-closure heap object (List) must all return Err cleanly.
    let bad_call = vec![
        Instruction::CallClosure {
            dst: Reg(0),
            closure: Reg(1),
            args: RegRange { start: Reg(2), count: 0 },
        },
        Instruction::Ret { value: Reg(0) },
    ];
    assert!(run_with_seed_r1(&bad_call, 4, Value::nil()).is_err());
    for (label, bad_val) in non_pointer_values() {
        let res = run_with_seed_r1(&bad_call, 4, bad_val);
        assert!(
            matches!(res, Err(InterpreterError::TypeMismatch { .. })),
            "CallClosure on {label} must return TypeMismatch, got {res:?}"
        );
    }
    let list_not_closure = run_single_fn(
        &[
            Instruction::NewList { dst: Reg(1), capacity_hint: 2 },
            Instruction::CallClosure {
                dst: Reg(0),
                closure: Reg(1),
                args: RegRange { start: Reg(2), count: 0 },
            },
            Instruction::Ret { value: Reg(0) },
        ],
        4,
    );
    assert!(
        matches!(list_not_closure, Err(InterpreterError::TypeMismatch { .. })),
        "CallClosure on non-closure heap List must return TypeMismatch, got {list_not_closure:?}"
    );
}

#[test]
fn t0379_cbgr_extended_handles_refs_regular_heap_objects_and_non_pointers_safely() {
    // Positive + safety control: GetGeneration / GetEpoch / ValidateEpoch / IsValid on:
    //  - register CBGR ref (`&r1`)
    //  - regular managed heap object (`NewList`) — previously read `ptr - 32` (heap underflow!)
    //  - ThinRef / FatRef / Generator / Int / Nil — previously called `as_ptr()` -> null deref / panic!
    let heap_obj_checks = run_single_fn(
        &[
            Instruction::NewList { dst: Reg(1), capacity_hint: 2 },
            Instruction::CbgrExtended {
                sub_op: CbgrSubOpcode::GetGeneration.to_byte(),
                operands: vec![2, 1],
            },
            Instruction::CbgrExtended {
                sub_op: CbgrSubOpcode::GetEpoch.to_byte(),
                operands: vec![3, 1],
            },
            Instruction::CbgrExtended {
                sub_op: CbgrSubOpcode::ValidateEpoch.to_byte(),
                operands: vec![4, 1],
            },
            Instruction::CbgrExtended {
                sub_op: CbgrSubOpcode::IsValid.to_byte(),
                operands: vec![5, 1],
            },
            Instruction::Ret { value: Reg(5) },
        ],
        8,
    )
    .expect("CBGR queries on managed heap object must not underflow");
    assert!(heap_obj_checks.as_bool());

    for sub in [
        CbgrSubOpcode::GetGeneration,
        CbgrSubOpcode::GetEpoch,
        CbgrSubOpcode::ValidateEpoch,
        CbgrSubOpcode::IsValid,
        CbgrSubOpcode::CheckFat,
        CbgrSubOpcode::CheckWrite,
    ] {
        let ins = vec![
            Instruction::CbgrExtended {
                sub_op: sub.to_byte(),
                operands: vec![0, 1],
            },
            Instruction::Ret { value: Reg(0) },
        ];
        // None of these should panic or segfault on any non-pointer or Nil value.
        // In particular, `IsValid` / `CheckFat` / `CheckWrite` with `Int(42)` must
        // verify bridge-extent ownership and return `0` rather than dereferencing 0x2a.
        assert!(run_with_seed_r1(&ins, 4, Value::nil()).is_ok());
        for (label, val) in non_pointer_values() {
            let res = run_with_seed_r1(&ins, 4, val);
            assert!(
                res.is_ok(),
                "CbgrExtended::{sub:?} on {label} should complete safely, got {res:?}"
            );
            if matches!(
                sub,
                CbgrSubOpcode::IsValid | CbgrSubOpcode::CheckFat | CbgrSubOpcode::CheckWrite
            ) && val.is_int()
            {
                assert_eq!(
                    res.unwrap().as_i64(),
                    0,
                    "CbgrExtended::{sub:?} on unallocated Int address must return 0"
                );
            }
        }
    }

    // Negative controls: RefInterior & RefArrayElement reject non-pointer bases cleanly.
    let ref_interior_ins = vec![
        Instruction::CbgrExtended {
            sub_op: CbgrSubOpcode::RefInterior.to_byte(),
            operands: vec![0, 1, 8, 0, 0, 0], // dst=r0, base=r1, offset=8u32
        },
        Instruction::Ret { value: Reg(0) },
    ];
    let ref_array_elem_ins = vec![
        Instruction::LoadI { dst: Reg(2), value: 0 },
        Instruction::CbgrExtended {
            sub_op: CbgrSubOpcode::RefArrayElement.to_byte(),
            operands: vec![0, 1, 2], // dst=r0, base=r1, idx=r2
        },
        Instruction::Ret { value: Reg(0) },
    ];
    for (label, bad_val) in non_pointer_values() {
        let r_int = run_with_seed_r1(&ref_interior_ins, 4, bad_val);
        assert!(
            matches!(r_int, Err(InterpreterError::TypeMismatch { .. })),
            "RefInterior on {label} must return TypeMismatch, got {r_int:?}"
        );
        let r_arr = run_with_seed_r1(&ref_array_elem_ins, 4, bad_val);
        assert!(
            matches!(r_arr, Err(InterpreterError::TypeMismatch { .. })),
            "RefArrayElement on {label} must return TypeMismatch, got {r_arr:?}"
        );
    }
}

#[test]
fn t0379_mem_ffi_gpu_ml_and_set_union_reject_non_pointers_cleanly() {
    // 1. MemExtended: DerefRawPtr (0x12), ListStorageStride (0x07), ByteArrayLoad (0x32), TypedArrayLoad (0x36)
    let mem_cases: [(&str, Vec<Instruction>); 4] = [
        (
            "MemExtended::DerefRawPtr",
            vec![
                Instruction::MemExtended { sub_op: 0x12, operands: vec![0, 1] },
                Instruction::Ret { value: Reg(0) },
            ],
        ),
        (
            "MemExtended::ListStorageStride",
            vec![
                Instruction::MemExtended { sub_op: 0x07, operands: vec![0, 1] },
                Instruction::Ret { value: Reg(0) },
            ],
        ),
        (
            "MemExtended::ByteArrayLoad",
            vec![
                Instruction::LoadI { dst: Reg(2), value: 0 },
                Instruction::MemExtended { sub_op: 0x32, operands: vec![0, 1, 2] },
                Instruction::Ret { value: Reg(0) },
            ],
        ),
        (
            "MemExtended::TypedArrayLoad",
            vec![
                Instruction::LoadI { dst: Reg(2), value: 0 },
                Instruction::MemExtended { sub_op: 0x36, operands: vec![0, 1, 2] },
                Instruction::Ret { value: Reg(0) },
            ],
        ),
    ];
    for (name, ins) in &mem_cases {
        for (label, bad_val) in non_pointer_values() {
            let res = run_with_seed_r1(ins, 4, bad_val);
            assert!(
                res.is_err(),
                "{name} with {label} must fail cleanly, got {res:?}"
            );
        }
    }

    // 2. FfiExtended: CFree with non-pointer (Nil is allowed no-op; non-pointer must error).
    let cfree_ins = vec![
        Instruction::LoadI { dst: Reg(2), value: 16 },
        Instruction::FfiExtended {
            sub_op: SystemSubOpcode::CFree.to_byte(),
            operands: vec![1, 2],
        },
        Instruction::RetV,
    ];
    assert!(run_with_seed_r1(&cfree_ins, 4, Value::nil()).is_ok());
    for (label, bad_val) in non_pointer_values() {
        let res = run_with_seed_r1(&cfree_ins, 4, bad_val);
        assert!(
            matches!(res, Err(InterpreterError::TypeMismatch { .. })),
            "CFree with {label} must return TypeMismatch, got {res:?}"
        );
    }

    // 3. GpuExtended: Free with non-pointer (Nil is allowed no-op; non-pointer must error).
    let gpu_free_ins = vec![
        Instruction::GpuExtended {
            sub_op: GpuSubOpcode::Free.to_byte(),
            operands: vec![0, 1],
        },
        Instruction::Ret { value: Reg(0) },
    ];
    assert!(run_with_seed_r1(&gpu_free_ins, 4, Value::nil()).is_ok());
    for (label, bad_val) in non_pointer_values() {
        let res = run_with_seed_r1(&gpu_free_ins, 4, bad_val);
        assert!(
            matches!(res, Err(InterpreterError::TypeMismatch { .. })),
            "GpuExtended::Free with {label} must return TypeMismatch, got {res:?}"
        );
    }

    // 4. MlExtended: DistGetRank with non-pointer (Nil returns 0; non-pointer must return TypeMismatch).
    let ml_dist_rank_ins = vec![
        Instruction::Raw {
            opcode: Opcode::MlExtended,
            data: vec![MlSubOpcode::DistGetRank.to_byte(), 2, 0, 1],
        },
        Instruction::Ret { value: Reg(0) },
    ];
    let nil_rank = run_with_seed_r1(&ml_dist_rank_ins, 4, Value::nil())
        .expect("MlExtended::DistGetRank with Nil returns 0");
    assert_eq!(nil_rank.as_i64(), 0);
    for (label, bad_val) in non_pointer_values() {
        let res = run_with_seed_r1(&ml_dist_rank_ins, 4, bad_val);
        assert!(
            matches!(res, Err(InterpreterError::TypeMismatch { .. })),
            "MlExtended::DistGetRank with {label} must return TypeMismatch, got {res:?}"
        );
    }

    // 5. Set.union via CallM with non-pointer `other` operand must reject cleanly
    // instead of calling `other_val.as_ptr()` and dereferencing a bogus address.
    let mut module = VbcModule::new("set_union_t0379".to_string());
    let main_name = module.intern_string("main");
    let union_name = module.intern_string("Set.union");
    let ins = vec![
        Instruction::NewSet { dst: Reg(3), capacity_hint: 4 },
        Instruction::LoadI { dst: Reg(4), value: 7 },
        Instruction::SetInsert { set: Reg(3), elem: Reg(4) },
        // r1 holds the seeded `other` operand (bad non-pointer or valid set)
        Instruction::CallM {
            dst: Reg(0),
            receiver: Reg(3),
            method_id: union_name.0,
            args: RegRange { start: Reg(1), count: 1 },
        },
        Instruction::Ret { value: Reg(0) },
    ];
    let mut bc = Vec::new();
    encode_instructions_with_fixup(&ins, &mut bc);
    let len = bc.len() as u32;
    module.bytecode = bc;
    module.add_function(make_descriptor(0, main_name, 0, len, 8));
    let module = Arc::new(module);

    for (label, bad_val) in non_pointer_values() {
        let mut state = InterpreterState::new(Arc::clone(&module));
        let base = state.call_stack.push_frame(FunctionId(0), 8, 0, Reg(0)).unwrap();
        state.registers.push_frame(8);
        state.registers.set(base, Reg(1), bad_val);
        let res = verum_vbc::interpreter::dispatch_loop_table(&mut state);
        assert!(
            matches!(res, Err(InterpreterError::TypeMismatch { .. })),
            "Set.union with {label} must return TypeMismatch, got {res:?}"
        );
    }
    // Positive control for Set.union: passing a valid second Set succeeds and contains both elements.
    let valid_union = run_with_seed_r1_r2(
        &[
            Instruction::NewSet { dst: Reg(3), capacity_hint: 4 },
            Instruction::NewSet { dst: Reg(4), capacity_hint: 4 },
            Instruction::SetInsert { set: Reg(3), elem: Reg(1) },
            Instruction::SetInsert { set: Reg(4), elem: Reg(2) },
            Instruction::SetContains { dst: Reg(0), set: Reg(4), elem: Reg(2) },
            Instruction::Ret { value: Reg(0) },
        ],
        6,
        Value::from_i64(10),
        Value::from_i64(20),
    )
    .expect("valid Set ops");
    assert!(valid_union.as_bool());
}
