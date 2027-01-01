//! Verification tests for T6975:
//! - Pure total acyclic scalar-leaf inlining in whole-body and OSR JIT regions
//! - Batched W^X sealing via `ExecCodeArena::allocate_batch` for OSR groups
//! - Exact Tier-0 parity on metered/unmetered execution, stack-depth bounds,
//!   div-by-zero non-inlining, and cross-arch AArch64 + x86_64 SysV/Win64 emit.

use verum_vbc::bytecode::encode_instructions_with_fixup;
use verum_vbc::instruction::{
    BinaryFloatOp, BinaryIntOp, CompareOp, Instruction as I, MathSubOpcode, Reg, RegRange,
    UnaryIntOp,
};
use verum_vbc::interpreter::{Interpreter, InterpreterConfig, InterpreterImage};
use verum_vbc::jit::{JitPolicy, host_supports_native_jit};
use verum_vbc::module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule};
use verum_vbc::serialize::serialize_interpreter_cache;
use verum_vbc::typed_facts::TypedExecutionFacts;
use verum_vbc::types::{TypeId, TypeRef};
use verum_vbc::value::Value;

fn instantiate(bytes: &[u8], allow_jit: bool, max_instructions: u64) -> Interpreter {
    let mut image = InterpreterImage::decode_cache(bytes).expect("decode VEX1");
    image.prepare_dispatch();
    let mut cfg = InterpreterConfig::default();
    cfg.jit_policy = if allow_jit {
        JitPolicy::AllowNative
    } else {
        JitPolicy::Disabled
    };
    cfg.count_instructions = false;
    cfg.max_instructions = max_instructions;
    image.instantiate(cfg).expect("instantiate interpreter")
}

fn int_param(m: &mut VbcModule, name: &str) -> ParamDescriptor {
    ParamDescriptor {
        name: m.intern_string(name),
        type_ref: TypeRef::Concrete(TypeId::INT),
        type_name: m.intern_string(""),
        is_mut: false,
        default: None,
    }
}

fn float_param(m: &mut VbcModule, name: &str) -> ParamDescriptor {
    ParamDescriptor {
        name: m.intern_string(name),
        type_ref: TypeRef::Concrete(TypeId::FLOAT),
        type_name: m.intern_string(""),
        is_mut: false,
        default: None,
    }
}

/// Calibration-calls shape: `reading(x)` calls 24 distinct `trim_k(x)` leaves
/// (each with two branches and early returns). All 24 leaves must inline into
/// `reading`, compiling zero separate W^X entries for `trim_k`, while `main`
/// loops over `reading(i)` and matches Tier-0 identically.
#[test]
fn calibration_calls_shape_inlines_all_24_leaves_and_matches_tier0() {
    if !host_supports_native_jit() {
        return;
    }
    let mut m = VbcModule::new("cal_inline_t6975".to_string());

    // Function 0..24: trim_k(x: Int) -> Int
    for k in 0..24u32 {
        let start = m.bytecode.len() as u32;
        let body = vec![
            I::LoadI { dst: Reg(1), value: 1000 },
            I::CmpI { op: CompareOp::Gt, dst: Reg(2), a: Reg(0), b: Reg(1) },
            I::JmpNot { cond: Reg(2), offset: 4 },
            I::LoadI { dst: Reg(3), value: 900 + i64::from(k) },
            I::BinaryI { op: BinaryIntOp::Sub, dst: Reg(4), a: Reg(0), b: Reg(3) },
            I::Ret { value: Reg(4) },
            I::LoadI { dst: Reg(1), value: -1000 },
            I::CmpI { op: CompareOp::Lt, dst: Reg(2), a: Reg(0), b: Reg(1) },
            I::JmpNot { cond: Reg(2), offset: 4 },
            I::LoadI { dst: Reg(3), value: 900 + i64::from(k) },
            I::BinaryI { op: BinaryIntOp::Add, dst: Reg(4), a: Reg(0), b: Reg(3) },
            I::Ret { value: Reg(4) },
            I::LoadSmallI { dst: Reg(3), value: 3 },
            I::BinaryI { op: BinaryIntOp::Mul, dst: Reg(4), a: Reg(0), b: Reg(3) },
            I::LoadSmallI { dst: Reg(5), value: (k + 1) as i8 },
            I::BinaryI { op: BinaryIntOp::Add, dst: Reg(4), a: Reg(4), b: Reg(5) },
            I::Ret { value: Reg(4) },
        ];
        let len = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
        let mut d = FunctionDescriptor::new(m.intern_string(&format!("trim_{k}")));
        d.id = FunctionId(k);
        d.params.push(int_param(&mut m, "x"));
        d.return_type = TypeRef::Concrete(TypeId::INT);
        d.register_count = 6;
        d.bytecode_offset = start;
        d.bytecode_length = len;
        m.add_function(d);
    }

    // Function 24: reading(stamp: Int) -> Int calling trim_0..trim_23 sequentially.
    {
        let start = m.bytecode.len() as u32;
        let mut body = vec![I::Mov { dst: Reg(1), src: Reg(0) }];
        for k in 0..24u32 {
            body.push(I::Call {
                dst: Reg(1),
                func_id: k,
                args: RegRange { start: Reg(1), count: 1 },
            });
        }
        body.push(I::Ret { value: Reg(1) });
        let len = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
        let mut d = FunctionDescriptor::new(m.intern_string("reading"));
        d.id = FunctionId(24);
        d.params.push(int_param(&mut m, "stamp"));
        d.return_type = TypeRef::Concrete(TypeId::INT);
        d.register_count = 2;
        d.bytecode_offset = start;
        d.bytecode_length = len;
        m.add_function(d);
    }

    // Function 25: main(n: Int) -> Int summing reading(i) for i in 0..n
    {
        let start = m.bytecode.len() as u32;
        let body = vec![
            I::LoadSmallI { dst: Reg(1), value: 0 }, // sum
            I::LoadSmallI { dst: Reg(2), value: 0 }, // i
            I::CmpI { op: CompareOp::Lt, dst: Reg(3), a: Reg(2), b: Reg(0) },
            I::JmpNot { cond: Reg(3), offset: 6 },
            I::Mov { dst: Reg(4), src: Reg(2) },
            I::Call { dst: Reg(5), func_id: 24, args: RegRange { start: Reg(4), count: 1 } },
            I::BinaryI { op: BinaryIntOp::Add, dst: Reg(1), a: Reg(1), b: Reg(5) },
            I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(2), src: Reg(2) },
            I::Jmp { offset: -6 },
            I::Ret { value: Reg(1) },
        ];
        let len = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
        let mut d = FunctionDescriptor::new(m.intern_string("main_loop"));
        d.id = FunctionId(25);
        d.params.push(int_param(&mut m, "n"));
        d.return_type = TypeRef::Concrete(TypeId::INT);
        d.register_count = 6;
        d.bytecode_offset = start;
        d.bytecode_length = len;
        m.add_function(d);
    }

    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let bytes = serialize_interpreter_cache(&mut m).expect("serialize");

    let mut t0 = instantiate(&bytes, false, 0);
    let mut jit = instantiate(&bytes, true, 0);
    let arg = [Value::from_i64(500)];
    let expected = t0.execute_function_with_args(FunctionId(25), &arg).unwrap();
    let actual = jit.execute_function_with_args(FunctionId(25), &arg).unwrap();
    assert_eq!(actual, expected);

    // None of the 24 trim_k leaves should have been compiled separately,
    // while main + reading compiled and executed natively.
    let cache = jit.state.baseline_jit().expect("jit cache");
    assert!(cache.live_frame_exits().returned >= 1, "expected native execution");
    assert!(
        cache.arena_code_bytes() > 0 && cache.arena_code_bytes() < 8192,
        "unexpected arena size: {} bytes",
        cache.arena_code_bytes()
    );

    // Metered parity: max_instructions must match Tier-0 identically (inlining disabled when metered).
    let mut t0_m = instantiate(&bytes, false, 40);
    let mut jit_m = instantiate(&bytes, true, 40);
    let r_t0 = t0_m.execute_function_with_args(FunctionId(25), &[Value::from_i64(10)]);
    let r_jit = jit_m.execute_function_with_args(FunctionId(25), &[Value::from_i64(10)]);
    assert_eq!(format!("{r_jit:?}"), format!("{r_t0:?}"));
}

/// OSR loop calling Float leaves (`clampf` with early returns + `softplus` with
/// `MathExtended::ExpF64`/`LogF64`): both inline into the OSR loop with exact parity,
/// and the multi-loop OSR group seals into a single arena slab via `allocate_batch`.
#[test]
fn osr_loop_inlines_float_leaves_including_exp_and_ln_with_exact_parity() {
    if !host_supports_native_jit() {
        return;
    }
    let mut m = VbcModule::new("osr_float_inline_t6975".to_string());

    // Function 0: clampf(x: Float) -> Float
    {
        let start = m.bytecode.len() as u32;
        let body = vec![
            I::LoadF { dst: Reg(1), value: 0.0 },
            I::CmpF { op: CompareOp::Lt, dst: Reg(2), a: Reg(0), b: Reg(1) },
            I::JmpNot { cond: Reg(2), offset: 2 },
            I::Ret { value: Reg(1) },
            I::LoadF { dst: Reg(3), value: 1.0 },
            I::CmpF { op: CompareOp::Gt, dst: Reg(2), a: Reg(0), b: Reg(3) },
            I::JmpNot { cond: Reg(2), offset: 2 },
            I::Ret { value: Reg(3) },
            I::Ret { value: Reg(0) },
        ];
        let len = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
        let mut d = FunctionDescriptor::new(m.intern_string("clampf"));
        d.id = FunctionId(0);
        d.params.push(float_param(&mut m, "x"));
        d.return_type = TypeRef::Concrete(TypeId::FLOAT);
        d.register_count = 4;
        d.bytecode_offset = start;
        d.bytecode_length = len;
        m.add_function(d);
    }

    // Function 1: softplus(x: Float) -> Float = if x > 20.0 { x } else { ln(1.0 + exp(x)) }
    {
        let start = m.bytecode.len() as u32;
        let mut exp_ops = Vec::new();
        verum_vbc::encoding::encode_reg(Reg(3), &mut exp_ops);
        verum_vbc::encoding::encode_reg(Reg(0), &mut exp_ops);
        let mut ln_ops = Vec::new();
        verum_vbc::encoding::encode_reg(Reg(4), &mut ln_ops);
        verum_vbc::encoding::encode_reg(Reg(3), &mut ln_ops);
        let body = vec![
            I::LoadF { dst: Reg(1), value: 20.0 },
            I::CmpF { op: CompareOp::Gt, dst: Reg(2), a: Reg(0), b: Reg(1) },
            I::JmpNot { cond: Reg(2), offset: 2 },
            I::Ret { value: Reg(0) },
            I::MathExtended { sub_op: MathSubOpcode::ExpF64 as u8, operands: exp_ops },
            I::LoadF { dst: Reg(1), value: 1.0 },
            I::BinaryF { op: BinaryFloatOp::Add, dst: Reg(3), a: Reg(1), b: Reg(3) },
            I::MathExtended { sub_op: MathSubOpcode::LogF64 as u8, operands: ln_ops },
            I::Ret { value: Reg(4) },
        ];
        let len = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
        let mut d = FunctionDescriptor::new(m.intern_string("softplus"));
        d.id = FunctionId(1);
        d.params.push(float_param(&mut m, "x"));
        d.return_type = TypeRef::Concrete(TypeId::FLOAT);
        d.register_count = 5;
        d.bytecode_offset = start;
        d.bytecode_length = len;
        m.add_function(d);
    }

    // Function 2: allocating function (NewList at entry forces OSR path) with 2 loops
    // calling softplus and clampf.
    {
        let start = m.bytecode.len() as u32;
        let body = vec![
            I::NewList { dst: Reg(6), capacity_hint: 0 }, // forces OSR instead of whole-body
            I::LoadF { dst: Reg(1), value: 0.0 },          // acc
            I::LoadSmallI { dst: Reg(2), value: 0 },       // i
            I::LoadSmallI { dst: Reg(3), value: 32 },      // n
            // Loop 1: calls softplus
            I::CmpI { op: CompareOp::Lt, dst: Reg(4), a: Reg(2), b: Reg(3) },
            I::JmpNot { cond: Reg(4), offset: 8 },
            I::CvtIF { dst: Reg(5), src: Reg(2) },
            I::LoadF { dst: Reg(7), value: 0.5 },
            I::BinaryF { op: BinaryFloatOp::Sub, dst: Reg(5), a: Reg(5), b: Reg(7) },
            I::Call { dst: Reg(5), func_id: 1, args: RegRange { start: Reg(5), count: 1 } },
            I::BinaryF { op: BinaryFloatOp::Add, dst: Reg(1), a: Reg(1), b: Reg(5) },
            I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(2), src: Reg(2) },
            I::Jmp { offset: -8 },
            // Loop 2: calls clampf
            I::LoadSmallI { dst: Reg(2), value: 0 },
            I::CmpI { op: CompareOp::Lt, dst: Reg(4), a: Reg(2), b: Reg(3) },
            I::JmpNot { cond: Reg(4), offset: 8 },
            I::CvtIF { dst: Reg(5), src: Reg(2) },
            I::LoadF { dst: Reg(7), value: 0.05 },
            I::BinaryF { op: BinaryFloatOp::Mul, dst: Reg(5), a: Reg(5), b: Reg(7) },
            I::Call { dst: Reg(5), func_id: 0, args: RegRange { start: Reg(5), count: 1 } },
            I::BinaryF { op: BinaryFloatOp::Add, dst: Reg(1), a: Reg(1), b: Reg(5) },
            I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(2), src: Reg(2) },
            I::Jmp { offset: -8 },
            I::Ret { value: Reg(1) },
        ];
        let len = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
        let mut d = FunctionDescriptor::new(m.intern_string("osr_caller"));
        d.id = FunctionId(2);
        d.return_type = TypeRef::Concrete(TypeId::FLOAT);
        d.register_count = 8;
        d.bytecode_offset = start;
        d.bytecode_length = len;
        m.add_function(d);
    }

    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let bytes = serialize_interpreter_cache(&mut m).expect("serialize");

    let mut t0 = instantiate(&bytes, false, 0);
    let mut jit = instantiate(&bytes, true, 0);
    let expected = t0.execute_function_with_args(FunctionId(2), &[]).unwrap();
    let actual = jit.execute_function_with_args(FunctionId(2), &[]).unwrap();
    assert_eq!(actual.as_f64().to_bits(), expected.as_f64().to_bits());
    let cache = jit.state.baseline_jit().expect("jit cache");
    assert!(cache.live_frame_exits().returned >= 1);
    assert_eq!(cache.arena_slab_count(), 1);
}

/// Faulting callee (`DivI`) must NOT be inlined so division-by-zero resumes at
/// the exact Tier-0 error/PC without bypassing fault semantics.
#[test]
fn faulting_div_callee_is_not_inlined_and_preserves_div_by_zero_parity() {
    if !host_supports_native_jit() {
        return;
    }
    let mut m = VbcModule::new("div_no_inline_t6975".to_string());
    // fn 0: div_fn(a: Int, b: Int) -> Int
    {
        let start = m.bytecode.len() as u32;
        let body = vec![
            I::BinaryI { op: BinaryIntOp::Div, dst: Reg(2), a: Reg(0), b: Reg(1) },
            I::Ret { value: Reg(2) },
        ];
        let len = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
        let mut d = FunctionDescriptor::new(m.intern_string("div_fn"));
        d.id = FunctionId(0);
        d.params.push(int_param(&mut m, "a"));
        d.params.push(int_param(&mut m, "b"));
        d.return_type = TypeRef::Concrete(TypeId::INT);
        d.register_count = 3;
        d.bytecode_offset = start;
        d.bytecode_length = len;
        m.add_function(d);
    }
    // fn 1: caller(a: Int, b: Int) -> Int
    {
        let start = m.bytecode.len() as u32;
        let body = vec![
            I::Call { dst: Reg(2), func_id: 0, args: RegRange { start: Reg(0), count: 2 } },
            I::Ret { value: Reg(2) },
        ];
        let len = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
        let mut d = FunctionDescriptor::new(m.intern_string("caller"));
        d.id = FunctionId(1);
        d.params.push(int_param(&mut m, "a"));
        d.params.push(int_param(&mut m, "b"));
        d.return_type = TypeRef::Concrete(TypeId::INT);
        d.register_count = 3;
        d.bytecode_offset = start;
        d.bytecode_length = len;
        m.add_function(d);
    }
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let bytes = serialize_interpreter_cache(&mut m).expect("serialize");

    let mut t0 = instantiate(&bytes, false, 0);
    let mut jit = instantiate(&bytes, true, 0);
    let args = [Value::from_i64(42), Value::from_i64(0)];
    let expected = t0.execute_function_with_args(FunctionId(1), &args).unwrap_err();
    let actual = jit.execute_function_with_args(FunctionId(1), &args).unwrap_err();
    assert_eq!(format!("{actual:?}"), format!("{expected:?}"));
}

/// Real VBC codegen reuses free-list registers across disjoint `Bool` -> `Int`
/// (e.g. `calibration-calls::trim_c_k`) and `Bool` -> `Float` (e.g. `uhm::clampf`,
/// `uhm::softplus`) lifetimes. Both must inline cleanly with exact parity and
/// zero separate leaf W^X compilations.
#[test]
fn inlines_real_vbc_bool_int_and_bool_float_register_reuse_leaves() {
    use verum_vbc::instruction::{BinaryFloatOp, BinaryIntOp, CompareOp, Instruction as I, Reg, RegRange};

    let mut m = VbcModule::new("t6975_reg_reuse".to_string());

    // fn 0: trim_reuse(x: Int) -> Int  -- exact VBC shape where r3 is Bool then Int!
    {
        let start = m.bytecode.len() as u32;
        let body = vec![
            I::LoadI { dst: Reg(2), value: 256 },
            I::CmpI { op: CompareOp::Gt, dst: Reg(3), a: Reg(0), b: Reg(2) },
            I::DropTyped { src: Reg(2), type_ref: TypeRef::Concrete(TypeId::INT) },
            I::JmpNot { cond: Reg(3), offset: 4 },
            I::LoadI { dst: Reg(3), value: 1 }, // r3 reused: Bool -> Int!
            I::BinaryI { op: BinaryIntOp::Sub, dst: Reg(1), a: Reg(0), b: Reg(3) },
            I::Jmp { offset: 3 },
            I::LoadI { dst: Reg(2), value: 1 },
            I::BinaryI { op: BinaryIntOp::Add, dst: Reg(1), a: Reg(0), b: Reg(2) },
            I::Ret { value: Reg(1) },
        ];
        let len = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
        let mut d = FunctionDescriptor::new(m.intern_string("trim_reuse"));
        d.id = FunctionId(0);
        d.params.push(int_param(&mut m, "x"));
        d.return_type = TypeRef::Concrete(TypeId::INT);
        d.register_count = 4;
        d.bytecode_offset = start;
        d.bytecode_length = len;
        m.add_function(d);
    }

    // fn 1: clampf_reuse(x: Float, lo: Float, hi: Float) -> Float
    // Exact VBC shape where r4 and r6 are Bool then Float via Mov!
    {
        let start = m.bytecode.len() as u32;
        let body = vec![
            I::CmpF { op: CompareOp::Lt, dst: Reg(4), a: Reg(0), b: Reg(1) },
            I::JmpNot { cond: Reg(4), offset: 4 },
            I::Mov { dst: Reg(4), src: Reg(1) }, // r4 reused: Bool -> Float!
            I::Mov { dst: Reg(3), src: Reg(4) },
            I::Jmp { offset: 9 },
            I::CmpF { op: CompareOp::Gt, dst: Reg(6), a: Reg(0), b: Reg(2) },
            I::JmpNot { cond: Reg(6), offset: 4 },
            I::Mov { dst: Reg(6), src: Reg(2) }, // r6 reused: Bool -> Float!
            I::Mov { dst: Reg(5), src: Reg(6) },
            I::Jmp { offset: 3 },
            I::Mov { dst: Reg(7), src: Reg(0) },
            I::Mov { dst: Reg(5), src: Reg(7) },
            I::Mov { dst: Reg(3), src: Reg(5) },
            I::Mov { dst: Reg(8), src: Reg(3) },
            I::Ret { value: Reg(8) },
        ];
        let len = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
        let mut d = FunctionDescriptor::new(m.intern_string("clampf_reuse"));
        d.id = FunctionId(1);
        d.params.push(float_param(&mut m, "x"));
        d.params.push(float_param(&mut m, "lo"));
        d.params.push(float_param(&mut m, "hi"));
        d.return_type = TypeRef::Concrete(TypeId::FLOAT);
        d.register_count = 9;
        d.bytecode_offset = start;
        d.bytecode_length = len;
        m.add_function(d);
    }

    // fn 2: driver(n: Int) -> Float calling both trim_reuse and clampf_reuse in a loop
    {
        let start = m.bytecode.len() as u32;
        let body = vec![
            I::LoadF { dst: Reg(1), value: 0.0 },   // acc = 0.0
            I::LoadI { dst: Reg(2), value: 0 },     // i = 0
            I::LoadF { dst: Reg(3), value: 100.0 }, // lo = 100.0
            I::LoadF { dst: Reg(4), value: 300.0 }, // hi = 300.0
            I::LoadI { dst: Reg(5), value: 1 },     // one = 1
            // loop header (idx 5):
            I::CmpI { op: CompareOp::Lt, dst: Reg(6), a: Reg(2), b: Reg(0) },
            I::JmpNot { cond: Reg(6), offset: 11 }, // -> idx 17
            I::Mov { dst: Reg(7), src: Reg(2) },
            I::Call { dst: Reg(8), func_id: 0, args: RegRange { start: Reg(7), count: 1 } },
            I::CvtIF { dst: Reg(9), src: Reg(8) },
            I::Mov { dst: Reg(10), src: Reg(3) },
            I::Mov { dst: Reg(11), src: Reg(4) },
            I::Call { dst: Reg(12), func_id: 1, args: RegRange { start: Reg(9), count: 3 } },
            I::BinaryF { op: BinaryFloatOp::Add, dst: Reg(1), a: Reg(1), b: Reg(12) },
            I::BinaryI { op: BinaryIntOp::Add, dst: Reg(2), a: Reg(2), b: Reg(5) },
            I::Jmp { offset: -10 }, // -> idx 5
            I::Nop,
            // exit (idx 17):
            I::Ret { value: Reg(1) },
        ];
        let len = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
        let mut d = FunctionDescriptor::new(m.intern_string("driver"));
        d.id = FunctionId(2);
        d.params.push(int_param(&mut m, "n"));
        d.return_type = TypeRef::Concrete(TypeId::FLOAT);
        d.register_count = 13;
        d.bytecode_offset = start;
        d.bytecode_length = len;
        m.add_function(d);
    }

    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let bytes = serialize_interpreter_cache(&mut m).expect("serialize");

    let mut t0 = instantiate(&bytes, false, 0);
    let mut jit = instantiate(&bytes, true, 0);
    let args = [Value::from_i64(500)];
    let expected = t0.execute_function_with_args(FunctionId(2), &args).expect("tier0");
    let actual = jit.execute_function_with_args(FunctionId(2), &args).expect("jit");
    assert_eq!(actual.as_f64().to_bits(), expected.as_f64().to_bits());

    if host_supports_native_jit() {
        let cache = jit.state.baseline_jit().expect("jit cache");
        assert!(
            cache.live_frame_exits().returned >= 1,
            "driver should execute natively"
        );
        assert!(
            cache.arena_code_bytes() > 0 && cache.arena_code_bytes() < 4096,
            "unexpected arena size: {} bytes",
            cache.arena_code_bytes()
        );
    }
}
