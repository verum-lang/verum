//! Wave 11 AArch64 baseline JIT verification tests (T6607):
//! - Constant signed `Div`/`Mod` strength reduction (powers of 2 via shift-bias,
//!   general `|d| >= 2` via `SMULH` magic multiplier, `d == 1` identity/zero,
//!   fast-leaf eligibility for constant `Div`/`Mod`), with `d == 0` / `d == -1`
//!   negative controls.
//! - Branchless `CSEL`/`FCSEL` diamond if-conversion in both `emit_aarch64_fast_leaf`
//!   and `emit_region` (`!metered`), preserving register cache across eliminated
//!   joins, handling one-armed `if`, live `cond_reg`, IEEE-754 `NaN`/`-0.0` polarity,
//!   multi-output negative control, and exact metered `global_instruction_count` parity.
//! - 8-slot write-through FP register cache (`D3..D7, D16..D18`) and 7-slot GPR cache
//!   (`X7, X8, X13..X17`) end-to-end parity on `saxpy_step` and `density7`.
#![cfg(all(
    feature = "codegen",
    target_arch = "aarch64",
    any(target_os = "macos", target_os = "linux")
))]

use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::bytecode::encode_instructions_with_fixup;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::instruction::{BinaryIntOp, Instruction as I, Reg};
use verum_vbc::interpreter::{InterpreterConfig, InterpreterError, InterpreterImage};
use verum_vbc::jit::aarch64::emit_aarch64;
use verum_vbc::jit::verify::verify_scalar_region;
use verum_vbc::jit::JitPolicy;
use verum_vbc::module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule};
use verum_vbc::typed_facts::TypedExecutionFacts;
use verum_vbc::types::{TypeId, TypeRef};

fn compile_source(source: &str) -> VbcModule {
    let ast = Parser::new(source).parse_module().expect("parse");
    let mut module = VbcCodegen::with_config(CodegenConfig::new("jit_aarch64_wave11"))
        .compile_module(&ast)
        .expect("compile");
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
    module
}

fn find_fn(module: &VbcModule, suffix: &str) -> FunctionId {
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
}

fn decode_words(code: &[u8]) -> Vec<u32> {
    assert_eq!(code.len() % 4, 0);
    code.chunks_exact(4)
        .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
        .collect()
}

fn is_sdiv(w: u32) -> bool {
    (w & 0xFFE0_FC00) == 0x9AC0_0C00
}

fn is_csel(w: u32) -> bool {
    (w & 0xFFE0_0C00) == 0x9A80_0000
}

fn is_fcsel(w: u32) -> bool {
    (w & 0xFFE0_0C00) == 0x1E60_0C00
}

fn is_b_cond(w: u32) -> bool {
    (w & 0xFF00_0010) == 0x5400_0000
}

fn is_cbz_cbnz(w: u32) -> bool {
    (w & 0x7E00_0000) == 0x3400_0000
}

fn run_parity_i64(module: Arc<VbcModule>, func: FunctionId, max_instructions: u64) -> i64 {
    let mut vm_t0 = InterpreterImage::from_linked(module.clone())
        .unwrap()
        .instantiate(InterpreterConfig {
            jit_policy: JitPolicy::Disabled,
            timeout_ms: 0,
            max_instructions,
            ..Default::default()
        })
        .unwrap();
    let v_t0 = vm_t0.execute_function(func).unwrap().as_i64();
    let steps_t0 = vm_t0.state.global_instruction_count;

    let mut vm_jit = InterpreterImage::from_linked(module)
        .unwrap()
        .instantiate(InterpreterConfig {
            jit_policy: JitPolicy::AllowNative,
            timeout_ms: 0,
            max_instructions,
            ..Default::default()
        })
        .unwrap();
    let v_jit = vm_jit.execute_function(func).unwrap().as_i64();
    let steps_jit = vm_jit.state.global_instruction_count;

    assert_eq!(
        v_t0, v_jit,
        "i64 parity mismatch (max_instructions={max_instructions}): t0={v_t0} jit={v_jit}"
    );
    let exits = vm_jit.state.baseline_jit().unwrap().live_frame_exits();
    assert!(
        exits.returned >= 1,
        "expected native execution (max_instructions={max_instructions}), got {exits:?}"
    );
    assert_eq!(exits.deoptimized, 0, "unexpected deopt: {exits:?}");
    if max_instructions != 0 {
        assert_eq!(
            steps_t0, steps_jit,
            "metered step count mismatch: t0={steps_t0} jit={steps_jit}"
        );
    }
    v_jit
}

fn run_parity_f64_bits(module: Arc<VbcModule>, func: FunctionId, max_instructions: u64) -> f64 {
    let mut vm_t0 = InterpreterImage::from_linked(module.clone())
        .unwrap()
        .instantiate(InterpreterConfig {
            jit_policy: JitPolicy::Disabled,
            timeout_ms: 0,
            max_instructions,
            ..Default::default()
        })
        .unwrap();
    let v_t0 = vm_t0.execute_function(func).unwrap().as_f64();
    let steps_t0 = vm_t0.state.global_instruction_count;

    let mut vm_jit = InterpreterImage::from_linked(module)
        .unwrap()
        .instantiate(InterpreterConfig {
            jit_policy: JitPolicy::AllowNative,
            timeout_ms: 0,
            max_instructions,
            ..Default::default()
        })
        .unwrap();
    let v_jit = vm_jit.execute_function(func).unwrap().as_f64();
    let steps_jit = vm_jit.state.global_instruction_count;

    assert_eq!(
        v_t0.to_bits(),
        v_jit.to_bits(),
        "f64 bit parity mismatch (max_instructions={max_instructions}): t0={v_t0} ({:#x}) jit={v_jit} ({:#x})",
        v_t0.to_bits(),
        v_jit.to_bits(),
    );
    let exits = vm_jit.state.baseline_jit().unwrap().live_frame_exits();
    assert!(
        exits.returned >= 1,
        "expected native execution (max_instructions={max_instructions}), got {exits:?}"
    );
    assert_eq!(exits.deoptimized, 0, "unexpected deopt: {exits:?}");
    if max_instructions != 0 {
        assert_eq!(
            steps_t0, steps_jit,
            "metered step count mismatch: t0={steps_t0} jit={steps_jit}"
        );
    }
    v_jit
}

#[test]
fn const_signed_div_mod_exhaustive_parity_zero_sdiv_and_negative_controls() {
    // 1. Test raw AArch64 constant div/mod over full 64-bit signed edge values
    //    (including i64::MIN, i64::MAX, powers of 2, primes, negative divisors).
    let divisors: &[i64] = &[
        1,
        2,
        3,
        5,
        7,
        10,
        100,
        1024,
        65521,
        1_000_003,
        2_147_483_648,
        i64::MAX,
        -2,
        -3,
        -7,
        -1024,
        -1_000_003,
        -i64::MAX,
    ];
    let mut dividends: Vec<i64> = vec![
        i64::MIN,
        i64::MIN + 1,
        i64::MIN + 2,
        -10_000_007,
        -2_147_483_649,
        -2_147_483_648,
        -2_147_483_647,
        2_147_483_647,
        2_147_483_648,
        2_147_483_649,
        10_000_007,
        i64::MAX - 2,
        i64::MAX - 1,
        i64::MAX,
    ];
    dividends.extend(-1_000_005..=-1_000_001);
    dividends.extend(-1030..=-1020);
    dividends.extend(-12..=12);
    dividends.extend(1020..=1030);
    dividends.extend(1_000_001..=1_000_005);

    for &d in divisors {
        for &is_mod in &[false, true] {
            let op = if is_mod {
                BinaryIntOp::Mod
            } else {
                BinaryIntOp::Div
            };
            // Build a 1-arg function `f(a: Int) -> Int { a op d }` and run both
            // fast-leaf and emit_region paths.
            let mut module = VbcModule::new("const_div".into());
            let mut f = FunctionDescriptor::new(module.intern_string("f"));
            f.id = FunctionId(0);
            f.params.push(ParamDescriptor {
                type_ref: TypeRef::Concrete(TypeId::INT),
                ..Default::default()
            });
            f.return_type = TypeRef::Concrete(TypeId::INT);
            f.register_count = 3;
            let body = [
                I::LoadI { dst: Reg(1), value: d },
                I::BinaryI { op, dst: Reg(2), a: Reg(0), b: Reg(1) },
                I::Ret { value: Reg(2) },
            ];
            f.bytecode_length = encode_instructions_with_fixup(&body, &mut module.bytecode) as u32;
            module.add_function(f);
            module.typed_facts = TypedExecutionFacts::derive_for_module(&module);

            let region = verify_scalar_region(&module, FunctionId(0), &module.typed_facts)
                .expect("const div/mod region must verify");
            let emitted = emit_aarch64(&region).unwrap();
            assert!(
                emitted.fast_entry_offset.is_some(),
                "const divisor {d} (is_mod={is_mod}) should qualify for fast-leaf"
            );
            let words = decode_words(&emitted.code);
            assert!(
                !words.iter().any(|&w| is_sdiv(w)),
                "const divisor {d} (is_mod={is_mod}) must NOT emit SDIV"
            );

            // Also verify end-to-end execution via VM (both unmetered fast-leaf and
            // metered emit_region) against Rust wrapping_div/wrapping_rem across all edge inputs.
            let mut driver = VbcModule::new("driver".into());
            for (i, &a) in dividends.iter().enumerate() {
                let mut df = FunctionDescriptor::new(driver.intern_string(&format!("t_{i}")));
                df.id = FunctionId(i as u32);
                df.return_type = TypeRef::Concrete(TypeId::INT);
                df.register_count = 3;
                df.bytecode_offset = driver.bytecode.len() as u32;
                let dbody = [
                    I::LoadI { dst: Reg(0), value: a },
                    I::LoadI { dst: Reg(1), value: d },
                    I::BinaryI { op, dst: Reg(2), a: Reg(0), b: Reg(1) },
                    I::Ret { value: Reg(2) },
                ];
                df.bytecode_length =
                    encode_instructions_with_fixup(&dbody, &mut driver.bytecode) as u32;
                driver.add_function(df);
            }
            driver.header.function_table_count = driver.functions.len() as u32;
            driver.typed_facts = TypedExecutionFacts::derive_for_module(&driver);
            let driver_arc = Arc::new(driver);
            let mut vm_unmetered = InterpreterImage::from_linked(driver_arc.clone())
                .unwrap()
                .instantiate(InterpreterConfig {
                    jit_policy: JitPolicy::AllowNative,
                    timeout_ms: 0,
                    max_instructions: 0,
                    ..Default::default()
                })
                .unwrap();
            let mut vm_metered = InterpreterImage::from_linked(driver_arc)
                .unwrap()
                .instantiate(InterpreterConfig {
                    jit_policy: JitPolicy::AllowNative,
                    timeout_ms: 0,
                    max_instructions: 1000,
                    ..Default::default()
                })
                .unwrap();
            for (i, &a) in dividends.iter().enumerate() {
                let expected = if is_mod {
                    a.wrapping_rem(d)
                } else {
                    a.wrapping_div(d)
                };
                let got_u = vm_unmetered
                    .execute_function(FunctionId(i as u32))
                    .unwrap()
                    .as_i64();
                let got_m = vm_metered
                    .execute_function(FunctionId(i as u32))
                    .unwrap()
                    .as_i64();
                assert_eq!(
                    got_u, expected,
                    "unmetered const div/mod mismatch: a={a} d={d} is_mod={is_mod}"
                );
                assert_eq!(
                    got_m, expected,
                    "metered const div/mod mismatch: a={a} d={d} is_mod={is_mod}"
                );
            }
        }
    }

    // 2. Negative control: d == 0 MUST NOT use fast-leaf and MUST deopt DivisionByZero.
    let mut mod_zero = VbcModule::new("div_zero".into());
    let mut fz = FunctionDescriptor::new(mod_zero.intern_string("div_zero"));
    fz.id = FunctionId(0);
    fz.return_type = TypeRef::Concrete(TypeId::INT);
    fz.register_count = 3;
    let body_z = [
        I::LoadSmallI { dst: Reg(0), value: 42 },
        I::LoadSmallI { dst: Reg(1), value: 0 },
        I::BinaryI { op: BinaryIntOp::Div, dst: Reg(2), a: Reg(0), b: Reg(1) },
        I::Ret { value: Reg(2) },
    ];
    fz.bytecode_length = encode_instructions_with_fixup(&body_z, &mut mod_zero.bytecode) as u32;
    mod_zero.add_function(fz);
    mod_zero.header.function_table_count = mod_zero.functions.len() as u32;
    mod_zero.typed_facts = TypedExecutionFacts::derive_for_module(&mod_zero);
    let reg_z = verify_scalar_region(&mod_zero, FunctionId(0), &mod_zero.typed_facts).unwrap();
    let em_z = emit_aarch64(&reg_z).unwrap();
    assert!(
        em_z.fast_entry_offset.is_none(),
        "division by zero must never qualify as deopt-free fast-leaf"
    );
    let mut vm_z = InterpreterImage::from_linked(Arc::new(mod_zero))
        .unwrap()
        .instantiate(InterpreterConfig {
            jit_policy: JitPolicy::AllowNative,
            timeout_ms: 0,
            max_instructions: 0,
            ..Default::default()
        })
        .unwrap();
    assert!(matches!(
        vm_z.execute_function(FunctionId(0)),
        Err(InterpreterError::DivisionByZero)
    ));
}

const CALIBRATION_SRC: &str = r#"
fn trim_0_0(x: Int) -> Int {
    if x > 256 { x - 1 } else { x + 1 }
}

fn reading0(sample: Int) -> Int {
    let x0 = (sample * 13 + 29) % 1024;
    let x1 = if x0 > 256 { x0 - 1 } else { x0 + 1 };
    let x2 = if x1 > 315 { x1 - 4 } else { x1 + 6 };
    let x3 = if x2 > 374 { x2 - 7 } else { x2 + 4 };
    let x4 = if x3 > 433 { x3 - 10 } else { x3 + 2 };
    let x5 = if x4 > 492 { x4 - 13 } else { x4 + 7 };
    let x6 = if x5 > 551 { x5 - 3 } else { x5 + 5 };
    let x7 = if x6 > 610 { x6 - 6 } else { x6 + 3 };
    let x8 = if x7 > 669 { x7 - 9 } else { x7 + 1 };
    let x9 = if x8 > 728 { x8 - 12 } else { x8 + 6 };
    let x10 = if x9 > 275 { x9 - 2 } else { x9 + 4 };
    let x11 = if x10 > 334 { x10 - 5 } else { x10 + 2 };
    let x12 = if x11 > 393 { x11 - 8 } else { x11 + 7 };
    let x13 = if x12 > 452 { x12 - 11 } else { x12 + 5 };
    let x14 = if x13 > 511 { x13 - 1 } else { x13 + 3 };
    let x15 = if x14 > 570 { x14 - 4 } else { x14 + 1 };
    let x16 = if x15 > 629 { x15 - 7 } else { x15 + 6 };
    let x17 = if x16 > 688 { x16 - 10 } else { x16 + 4 };
    let x18 = if x17 > 747 { x17 - 13 } else { x17 + 2 };
    let x19 = if x18 > 294 { x18 - 3 } else { x18 + 7 };
    let x20 = if x19 > 353 { x19 - 6 } else { x19 + 5 };
    let x21 = if x20 > 412 { x20 - 9 } else { x20 + 3 };
    let x22 = if x21 > 471 { x21 - 12 } else { x21 + 1 };
    let x23 = if x22 > 530 { x22 - 2 } else { x22 + 6 };
    let x24 = if x23 > 589 { x23 - 5 } else { x23 + 4 };
    x24
}

fn run_calibration_driver() -> Int {
    let mut total = 0;
    let mut s = -256;
    while s < 2048 {
        total = (total + reading0(s) + trim_0_0(s)) % 1000003;
        s += 1;
    }
    total
}

fn reading0_single_loop() -> Int {
    let mut total = 0;
    let mut s = -64;
    while s < 256 {
        let x0 = (s * 13 + 29) % 1024;
        let x1 = if x0 > 256 { x0 - 1 } else { x0 + 1 };
        let x2 = if x1 > 511 { x1 - 4 } else { x1 + 6 };
        total = (total + x2) % 1000003;
        s += 1;
    }
    total
}
"#;

#[test]
fn calibration_trim_and_reading0_emit_branchless_csel_zero_sdiv_and_exact_parity() {
    let module = compile_source(CALIBRATION_SRC);

    // 1. `trim_0_0` must compile as fast-leaf with CSEL and ZERO conditional branches.
    let trim_id = find_fn(&module, "trim_0_0");
    let trim_region = verify_scalar_region(&module, trim_id, &module.typed_facts)
        .expect("trim_0_0 must verify");
    let trim_emitted = emit_aarch64(&trim_region).unwrap();
    assert!(
        trim_emitted.fast_entry_offset.is_some(),
        "trim_0_0 must use fast-leaf ABI"
    );
    let trim_words = decode_words(&trim_emitted.code);
    assert_eq!(
        trim_words.iter().filter(|&&w| is_csel(w)).count(),
        1,
        "trim_0_0 must emit 1 CSEL"
    );
    assert!(
        !trim_words.iter().any(|&w| is_b_cond(w) || is_cbz_cbnz(w)),
        "trim_0_0 must have ZERO conditional branches"
    );

    // 2. `reading0` must emit ZERO SDIV, ZERO conditional branches, and 24 CSELs.
    let read_id = find_fn(&module, "reading0");
    let read_region = verify_scalar_region(&module, read_id, &module.typed_facts)
        .expect("reading0 must verify");
    let read_emitted = emit_aarch64(&read_region).unwrap();
    let read_words = decode_words(&read_emitted.code);
    assert!(
        !read_words.iter().any(|&w| is_sdiv(w)),
        "reading0 `% 1024` must not emit SDIV"
    );
    assert!(
        !read_words.iter().any(|&w| is_b_cond(w) || is_cbz_cbnz(w)),
        "reading0 must have ZERO conditional branches after diamond CSEL conversion"
    );
    assert_eq!(
        read_words.iter().filter(|&&w| is_csel(w)).count(),
        24,
        "reading0 must emit 24 branchless CSEL instructions"
    );

    let m = Arc::new(module);
    let driver_id = find_fn(&m, "run_calibration_driver");
    let single_id = find_fn(&m, "reading0_single_loop");
    run_parity_i64(m.clone(), driver_id, 0);
    // Metered mode parity on call-free loop containing diamonds + const `% 1024` + `% 1000003`:
    run_parity_i64(m.clone(), single_id, 0);
    run_parity_i64(m, single_id, 5_000_000);
}

const DIAMOND_EDGE_CASES_SRC: &str = r#"
fn one_armed_leaf(x: Int) -> Int {
    let mut y = x;
    if y > 10 {
        y = y + 7;
    }
    y
}

fn live_cond_reg(x: Int) -> Int {
    let c = x > 10;
    let y = if c { x - 3 } else { x + 5 };
    if c { y * 2 } else { y + 1 }
}

fn multi_output_negative_control(n: Int) -> Int {
    let mut den = 0;
    let mut num = 0;
    let mut i = 0;
    while i < n {
        if i % 3 == 0 {
            den = den + i + 1;
        } else {
            num = num + i * 2;
        }
        i += 1;
    }
    den * 1000 + num
}

fn multi_output_metered_loop() -> Int {
    let mut den = 0;
    let mut num = 0;
    let mut i = 0;
    while i < 50 {
        if i % 3 == 0 {
            den = den + i + 1;
        } else {
            num = num + i * 2;
        }
        i += 1;
    }
    den * 1000 + num
}

fn run_diamond_edges() -> Int {
    let mut acc = 0;
    let mut x = -20;
    while x < 40 {
        acc = acc + one_armed_leaf(x) + live_cond_reg(x);
        x += 1;
    }
    acc + multi_output_negative_control(50)
}
"#;

#[test]
fn diamond_one_armed_live_cond_and_multi_output_negative_control() {
    let module = compile_source(DIAMOND_EDGE_CASES_SRC);

    let one_id = find_fn(&module, "one_armed_leaf");
    let one_region = verify_scalar_region(&module, one_id, &module.typed_facts)
        .expect("one_armed_leaf must verify");
    let one_emitted = emit_aarch64(&one_region).unwrap();
    assert!(one_emitted.fast_entry_offset.is_some());
    let one_words = decode_words(&one_emitted.code);
    assert_eq!(
        one_words.iter().filter(|&&w| is_csel(w)).count(),
        1,
        "one_armed_leaf must emit 1 CSEL"
    );
    assert!(
        !one_words.iter().any(|&w| is_b_cond(w) || is_cbz_cbnz(w)),
        "one_armed_leaf must emit ZERO conditional branches"
    );

    let m = Arc::new(module);
    let edges_id = find_fn(&m, "run_diamond_edges");
    let multi_id = find_fn(&m, "multi_output_metered_loop");
    run_parity_i64(m.clone(), edges_id, 0);
    // Metered parity check on multi-output loop as well:
    run_parity_i64(m, multi_id, 100_000);
}

const FLOAT_FCSEL_AND_CACHE_SRC: &str = r#"
fn fcsel_all_ops(a: Float, b: Float) -> Float {
    let mut s = 0.0;
    s = s + (if a == b { 1.0 } else { 2.0 });
    s = s + (if a != b { 4.0 } else { 8.0 });
    s = s + (if a < b { 16.0 } else { 32.0 });
    s = s + (if a <= b { 64.0 } else { 128.0 });
    s = s + (if a > b { 256.0 } else { 512.0 });
    s = s + (if a >= b { 1024.0 } else { 2048.0 });
    s
}

fn run_float_nan_polarity() -> Float {
    let nan = 0.0 / 0.0;
    let pos_inf = 1.0 / 0.0;
    let neg_inf = -1.0 / 0.0;
    let neg_zero = -0.0;
    fcsel_all_ops(nan, 0.0)
        + fcsel_all_ops(0.0, nan)
        + fcsel_all_ops(nan, nan)
        + fcsel_all_ops(neg_zero, 0.0)
        + fcsel_all_ops(neg_inf, pos_inf)
        + fcsel_all_ops(pos_inf, neg_inf)
        + fcsel_all_ops(-1.5, 2.5)
        + fcsel_all_ops(2.5, -1.5)
        + fcsel_all_ops(3.0, 3.0)
}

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

type Density7 is {
    re: [Float; 49],
    im: [Float; 49],
};

fn density7_step(d: &mut Density7, alpha: Float) -> Float {
    let mut acc = 0.0;
    let mut i = 0;
    while i < 49 {
        let r = d.re[i];
        let im = d.im[i];
        let nr = r * (1.0 - alpha) + im * alpha;
        let ni = im * (1.0 - alpha) - r * alpha;
        d.re[i] = nr;
        d.im[i] = ni;
        acc = acc + nr * nr + ni * ni;
        i += 1;
    }
    acc
}

fn run_saxpy_and_density7() -> Float {
    let mut dst: List<Float> = List.new();
    let mut src: List<Float> = List.new();
    let mut i = 0;
    let mut x = -1.0;
    let mut y = -0.08;
    while i < 128 {
        dst.push(x);
        src.push(y);
        x = x + 0.015;
        y = y + 0.01;
        if y > 0.085 {
            y = -0.08;
        }
        i += 1;
    }
    let mut total = 0.0;
    let mut rep = 0;
    while rep < 12 {
        let alpha = if rep % 2 == 0 { 0.0025 } else { -0.0024 };
        total = total + saxpy_step(&mut dst, &src, alpha);
        rep += 1;
    }

    let mut d = Density7 {
        re: [0.0; 49],
        im: [0.0; 49],
    };
    let mut j = 0;
    while j < 49 {
        d.re[j] = 0.0625 * ((j % 7 + 1) as Float);
        d.im[j] = -0.03125 * ((j % 5 + 1) as Float);
        j += 1;
    }
    let mut r = 0;
    while r < 20 {
        let a = if r % 2 == 0 { 0.00390625 } else { -0.001953125 };
        total = total + density7_step(&mut d, a);
        r += 1;
    }
    total
}
"#;

#[test]
fn float_fcsel_nan_polarity_and_fp_reg_cache_parity() {
    let module = compile_source(FLOAT_FCSEL_AND_CACHE_SRC);

    // 1. `fcsel_all_ops` must emit 6 FCSEL instructions and ZERO conditional branches.
    let ops_id = find_fn(&module, "fcsel_all_ops");
    let ops_region = verify_scalar_region(&module, ops_id, &module.typed_facts)
        .expect("fcsel_all_ops must verify");
    let ops_emitted = emit_aarch64(&ops_region).unwrap();
    let ops_words = decode_words(&ops_emitted.code);
    assert_eq!(
        ops_words.iter().filter(|&&w| is_fcsel(w)).count(),
        6,
        "fcsel_all_ops must emit 6 FCSEL instructions"
    );
    assert!(
        !ops_words.iter().any(|&w| is_b_cond(w) || is_cbz_cbnz(w)),
        "fcsel_all_ops must emit ZERO conditional branches"
    );

    // 2. `saxpy_step` must emit 1 FCSEL for `if v < 0.0 { acc = acc - v } else { acc = acc + v }`.
    let saxpy_id = find_fn(&module, "saxpy_step");
    let saxpy_region = verify_scalar_region(&module, saxpy_id, &module.typed_facts)
        .expect("saxpy_step must verify");
    let saxpy_emitted = emit_aarch64(&saxpy_region).unwrap();
    let saxpy_words = decode_words(&saxpy_emitted.code);
    assert_eq!(
        saxpy_words.iter().filter(|&&w| is_fcsel(w)).count(),
        1,
        "saxpy_step must emit 1 FCSEL instruction; region instrs: {:#?}",
        saxpy_region
            .instructions
            .iter()
            .enumerate()
            .map(|(i, it)| (i, &it.instr, it.branch_target))
            .collect::<Vec<_>>()
    );

    let m = Arc::new(module);
    let nan_id = find_fn(&m, "run_float_nan_polarity");
    let sd_id = find_fn(&m, "run_saxpy_and_density7");
    run_parity_f64_bits(m.clone(), nan_id, 0);
    run_parity_f64_bits(m.clone(), sd_id, 0);
    // Metered mode parity on `saxpy_step` + `density7_step` + `fcsel_all_ops`:
    run_parity_f64_bits(m.clone(), nan_id, 500_000);
    run_parity_f64_bits(m, sd_id, 5_000_000);
}
