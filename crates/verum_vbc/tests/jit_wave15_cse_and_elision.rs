//! Wave 15 verification suite (T6607):
//! - Deopt-aware dead-store elision (`StoreElisionPlan`) + dirty-slot eviction
//!   spilling + preservation of verified deopt values,
//! - Basic-block value numbering & CSE (`Add`/`Sub`/`Mul`, `GetE`, `GetF`),
//! - Redundant bounds-check elimination + fixed-length immediate bounds checks,
//! - Compact 2-insn AArch64 `UBFX #51,#12` & x86_64 shift-based Float NaN check,
//! - Constant-multiply strength reduction (`* 7` -> `LSL #3; SUB` on AArch64,
//!   3-operand `IMUL r64, r/m64, imm` on x86_64),
//! - Dead-result `CSET`/`SETcc` elimination on fused `CmpI`/`CmpF` branches,
//! - Pure Float fast-leaf ABI (`(D0..D3) -> D0` / `(XMM0..XMM3) -> XMM0`) with
//!   IEEE-754 bit-exactness on normal, `-0.0`, `±Inf`, and `NaN`,
//! - Branchless `CMOVcc` integer diamonds on x86_64 (SysV & Win64) and `CSEL`/
//!   `FCSEL` on AArch64,
//! - Adversarial soundness negative controls (`SetE`/`SetF` CSE invalidation,
//!   12-temp dirty eviction spills, cross-list different-length OOB, live `Cmp`
//!   result across fused branch, polymorphic Float->Int deopt recovery, and
//!   exact metered `max_instructions` step parity).

#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_ast::FileId;
use verum_fast_parser::FastParser;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::interpreter::{InterpreterConfig, InterpreterImage};
use verum_vbc::jit::aarch64::emit_aarch64;
use verum_vbc::jit::verify::{verify_scalar_region_with_callees, CalleeResolution};
use verum_vbc::jit::x86_64::emit_region_for_abi;
use verum_vbc::jit::{
    host_supports_native_jit, CompiledScalarRegion, JitPolicy, NativeExit, X86CallingConv,
};
use verum_vbc::module::{FunctionId, VbcModule};
use verum_vbc::typed_facts::TypedExecutionFacts;
use verum_vbc::value::Value;

fn compile_source(source: &str) -> Arc<VbcModule> {
    let parser = FastParser::new();
    let ast = parser
        .parse_module_str(source, FileId::new(1))
        .expect("parse Verum source");
    let mut module = VbcCodegen::with_config(CodegenConfig::new("jit_wave15"))
        .compile_module(&ast)
        .expect("compile to VBC");
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
    Arc::new(module)
}

fn find_fn(module: &VbcModule, name: &str) -> FunctionId {
    let suffix = format!(".{name}");
    module
        .functions
        .iter()
        .find(|f| {
            module
                .get_string(f.name)
                .is_some_and(|s| s == name || s.ends_with(&suffix))
        })
        .unwrap_or_else(|| panic!("function `{name}` not found"))
        .id
}

fn make_image(module: &VbcModule) -> InterpreterImage {
    let mut cloned = module.clone();
    let bytes = verum_vbc::serialize::serialize_interpreter_cache(&mut cloned)
        .expect("serialize interpreter cache");
    let mut img = InterpreterImage::decode_cache(&bytes).expect("decode image");
    img.prepare_dispatch();
    img
}

const WAVE15_SRC: &str = r#"
type Mat7 is {
    re: [Float; 49],
    im: [Float; 49],
};

// 1. Hot UHM-shaped fixed-array record kernel:
//    - repeated `self.re[idx] * self.re[idx] + self.im[idx] * self.im[idx]` (GetE CSE + fixed_len 49)
//    - repeated `i * 7 + j` (Mul const 7 + BinOp CSE + dead-store elision)
fn mat7_purity_and_diag(m: &Mat7) -> Float {
    let mut i = 0;
    let mut sum = 0.0;
    while i < 7 {
        let mut j = 0;
        while j < 7 {
            let r = m.re[i * 7 + j];
            let r2 = m.re[i * 7 + j];
            let k = m.im[i * 7 + j];
            let k2 = m.im[i * 7 + j];
            sum = sum + r * r2 + k * k2;
            j = j + 1;
        }
        i = i + 1;
    }
    sum
}

fn driver_mat7() -> Float {
    let mut m = Mat7 { re: [0.0; 49], im: [0.0; 49] };
    let mut i = 0;
    while i < 49 {
        m.re[i] = ((i + 1) as Float) * 0.125;
        m.im[i] = ((49 - i) as Float) * 0.0625;
        i = i + 1;
    }
    mat7_purity_and_diag(&m)
}

// 2. Pure Float fast-leaf (`clampf`) + caller loop exercising `(D0..D3)->D0` / `(XMM0..XMM3)->XMM0`.
fn clampf(x: Float, lo: Float, hi: Float) -> Float {
    if x < lo {
        lo
    } else if x > hi {
        hi
    } else {
        x
    }
}

fn loop_calling_clampf(n: Int) -> Float {
    let mut i = 0;
    let mut acc = 0.0;
    while i < n {
        let x = ((i % 23) as Float) * 0.1 - 0.5;
        acc = acc + clampf(x, 0.0, 1.0);
        i = i + 1;
    }
    acc
}

fn call_clampf_edge(mode: Int) -> Float {
    let nan = 0.0 / 0.0;
    let pinf = 1.0 / 0.0;
    let ninf = -1.0 / 0.0;
    if mode == 0 {
        clampf(-0.0, 0.0, 1.0)
    } else if mode == 1 {
        clampf(nan, 0.0, 1.0)
    } else if mode == 2 {
        clampf(pinf, -2.0, 3.5)
    } else if mode == 3 {
        clampf(ninf, -2.0, 3.5)
    } else if mode == 4 {
        clampf(0.5, nan, 1.0)
    } else {
        clampf(0.5, 0.0, nan)
    }
}

// 3. Branchless Int/Bool diamonds (`CSEL` / `CMOVcc`) including self-update & live cond.
fn clamp_int(x: Int, lo: Int, hi: Int) -> Int {
    let a = if x < lo { lo } else { x };
    if a > hi { hi } else { a }
}

fn diamond_loop_inline(n: Int, seed: Int) -> Int {
    let mut i = 0;
    let mut acc = seed;
    while i < n {
        let raw = i * 7 - 50;
        let step = if raw < -20 { -20 } else if raw > 40 { 40 } else { raw };
        let cond = (acc & 1) == 0;
        let delta = if cond { step + 3 } else { -step + 5 };
        acc = acc + delta;
        if cond {
            acc = acc + 1;
        } else {
            acc = acc - 2;
        }
        i = i + 1;
    }
    acc
}

fn diamond_loop(n: Int, seed: Int) -> Int {
    let mut i = 0;
    let mut acc = seed;
    while i < n {
        let step = clamp_int(i * 7 - 50, -20, 40);
        let cond = (acc & 1) == 0;
        let delta = if cond { step + 3 } else { -step + 5 };
        acc = acc + delta;
        if cond {
            acc = acc + 1;
        } else {
            acc = acc - 2;
        }
        i = i + 1;
    }
    acc
}

// 4. Negative control: SetE between two GetEs MUST invalidate GetE CSE.
fn sete_invalidates_gete_cse(xs: &mut List<Float>, i: Int) -> Float {
    let a = xs[i];
    xs[i] = a + 5.25;
    let b = xs[i];
    a * 10.0 + b
}

fn driver_sete_cse() -> Float {
    let mut xs: List<Float> = List.new();
    xs.push(1.5);
    xs.push(2.5);
    xs.push(3.5);
    sete_invalidates_gete_cse(&mut xs, 1) + xs[1]
}

// 5. Negative control: SetF between two GetFs MUST invalidate GetF CSE.
type PairF is {
    x: Float,
    y: Float,
};

fn setf_invalidates_getf_cse(p: &mut PairF) -> Float {
    let a = p.x;
    p.x = a + 7.5;
    let b = p.x;
    let c = p.y;
    let d = p.y;
    a * 100.0 + b * 10.0 + c + d
}

fn driver_setf_cse() -> Float {
    let mut p = PairF { x: 2.0, y: 4.25 };
    setf_invalidates_getf_cse(&mut p) + p.x
}

// 6. Negative control: 12 simultaneous live dirty Int + Float temps exceeding
//    every cache capacity (AArch64 7/8, x86_64 SysV 5/8, Win64 5/4), forcing
//    dirty-slot spill-on-eviction.
fn high_pressure_dirty_spills(x: Int, f: Float) -> Float {
    let i0 = x + 1;
    let i1 = i0 * 3 + 2;
    let i2 = i1 - x;
    let i3 = i2 + i0 * 7;
    let i4 = i3 - i1;
    let i5 = i4 + i2 * 5;
    let i6 = i5 - i3;
    let i7 = i6 + i4 * 2;
    let i8 = i7 - i5;
    let i9 = i8 + i6;
    let i10 = i9 - i7;
    let i11 = i10 + i8;
    let isum = i0 + i1 + i2 + i3 + i4 + i5 + i6 + i7 + i8 + i9 + i10 + i11;

    let f0 = f + 0.5;
    let f1 = f0 * 1.25 - f;
    let f2 = f1 + f0 * 0.5;
    let f3 = f2 - f1 * 0.25;
    let f4 = f3 + f2 * 0.75;
    let f5 = f4 - f3 * 0.5;
    let f6 = f5 + f4 * 0.125;
    let f7 = f6 - f5 * 0.25;
    let f8 = f7 + f6 * 0.5;
    let f9 = f8 - f7 * 0.75;
    let f10 = f9 + f8 * 0.25;
    let f11 = f10 - f9 * 0.5;
    let fsum = f0 + f1 + f2 + f3 + f4 + f5 + f6 + f7 + f8 + f9 + f10 + f11;
    fsum + (isum as Float) * 0.001
}

fn driver_high_pressure(n: Int) -> Float {
    let mut i = 0;
    let mut acc = 0.0;
    while i < n {
        acc = acc + high_pressure_dirty_spills(i + 3, (i as Float) * 0.25 + 1.0);
        i = i + 1;
    }
    acc
}

// 7. Negative control: two dynamic Lists of DIFFERENT lengths; accessing both at
//    same index `i` MUST NOT deduplicate bounds check across different dynamic views.
fn two_dynamic_lists_read(a: &List<Float>, b: &List<Float>, i: Int) -> Float {
    a[i] + b[i]
}

fn driver_two_lists_in_bounds() -> Float {
    let mut a: List<Float> = List.new();
    let mut b: List<Float> = List.new();
    let mut k = 0;
    while k < 10 {
        a.push((k as Float) + 1.0);
        k = k + 1;
    }
    b.push(10.0);
    b.push(20.0);
    b.push(30.0);
    two_dynamic_lists_read(&a, &b, 2)
}

fn driver_two_lists_oob() -> Float {
    let mut a: List<Float> = List.new();
    let mut b: List<Float> = List.new();
    let mut k = 0;
    while k < 10 {
        a.push((k as Float) + 1.0);
        k = k + 1;
    }
    b.push(10.0);
    b.push(20.0);
    b.push(30.0);
    // `a[5]` is in bounds, `b[5]` is OUT OF BOUNDS -> must deopt cleanly!
    two_dynamic_lists_read(&a, &b, 5)
}

// 8. Negative control: live CmpI/CmpF result used AFTER fused branch.
fn live_cmp_after_branch(a: Int, b: Int, fa: Float, fb: Float) -> Int {
    let ci = a < b;
    let x = if ci { a * 7 + 1 } else { b * 7 + 2 };
    let y = if ci { x + 100 } else { x - 100 };
    let cf = fa < fb;
    let z = if cf { y + 10 } else { y - 10 };
    if cf { z + 1 } else { z - 1 }
}

// 9. Negative control: polymorphic temp reuse (Float then Int) + mid-loop deopt
//    (div-by-zero) + OSR clean exit.
fn poly_temp_deopt_loop(n: Int, trigger: Int) -> Float {
    let mut i = 0;
    let mut acc = 1.5;
    while i < n {
        let t1 = (i as Float) * 1.375 + acc;
        let t2 = t1 * 0.5 - 0.25;
        let idx = i * 7 + 3;
        let denom = trigger - i;
        let q = idx / denom;
        acc = t2 + (q as Float) * 0.01;
        i = i + 1;
    }
    acc
}

fn osr_poly_temp_loop(n: Int) -> Float {
    let mut xs: List<Float> = List.new();
    let mut k = 0;
    while k < n {
        xs.push((k as Float) * 0.25 + 1.0);
        k = k + 1;
    }
    let mut i = 0;
    let mut sum = 0.0;
    while i < n {
        let v1 = xs[i];
        let v2 = xs[i];
        let scale = ((i * 7 + 1) % 11) as Float;
        sum = sum + v1 * v2 + scale * 0.01;
        i = i + 1;
    }
    sum
}
"#;

#[test]
fn aarch64_and_x86_64_wave15_encoding_and_density_invariants() {
    let module = compile_source(WAVE15_SRC);

    // 1. Inspect `mat7_purity_and_diag` on AArch64 and x86_64 (SysV & Win64):
    let mat7_id = find_fn(&module, "mat7_purity_and_diag");
    let mat7_region = verify_scalar_region_with_callees(
        &module,
        mat7_id,
        &module.typed_facts,
        false,
        &mut |_| CalleeResolution::Unavailable,
    )
    .expect("mat7_purity_and_diag must verify");

    let arm = emit_aarch64(&mat7_region).unwrap();
    let words: Vec<u32> = arm
        .code
        .chunks_exact(4)
        .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
        .collect();

    // Must use 2-insn `UBFX X12, X11, #51, #12` (0xD373_F96C) instead of `MOVZ X9, #0x7FF8, LSL #48`.
    let ubfx_count = words.iter().filter(|&&w| w == 0xD373_F96C).count();
    let old_7ff8_count = words.iter().filter(|&&w| w == 0xD2EF_FF09).count();
    assert!(
        ubfx_count >= 2 && old_7ff8_count == 0,
        "expected UBFX #51,#12 (count={ubfx_count}) and zero MOVZ #0x7FF8 (count={old_7ff8_count})"
    );

    // `m.re[i*7+j]` read twice and `m.im[i*7+j]` read twice -> GetE CSE MUST fold to <= 2 scaled loads!
    let scaled_loads = words
        .iter()
        .filter(|&&w| (w & 0xFFE0_FC00) == 0xF860_7800)
        .count();
    assert_eq!(
        scaled_loads, 2,
        "expected GetE CSE to deduplicate 4 array reads down to 2 scaled loads, got {scaled_loads}"
    );

    // Fixed-length 49 array bounds check MUST emit `CMP Xn, #49` (0xF100_C41F mask on imm12=49)
    // and deduplicate `m.im` against `m.re` down to 1 single bounds compare!
    let cmp_imm_49 = words
        .iter()
        .filter(|&&w| (w & 0xFFFF_FC1F) == (0xF100_001F | (49 << 10)))
        .count();
    assert_eq!(
        cmp_imm_49, 1,
        "expected 1 deduplicated immediate `CMP Xn, #49` for [Float; 49], got {cmp_imm_49}"
    );

    // `* 7` MUST strength-reduce to `LSL X12, Xn, #3` (`0xD37D_F00C` masked for Rn) with zero `MUL`!
    let lsl_3_count = words
        .iter()
        .filter(|&&w| (w & 0xFFFF_FC1F) == (0xD37D_F000 | 12))
        .count();
    let mul_count = words
        .iter()
        .filter(|&&w| (w & 0xFFE0_FC00) == 0x9B00_7C00)
        .count();
    assert!(
        lsl_3_count >= 1 && mul_count == 0,
        "expected `* 7` strength reduction to LSL #3 + SUB (lsl3={lsl_3_count}, mul={mul_count})"
    );

    // x86_64 SysV & Win64 on `mat7_purity_and_diag`: zero `movabs 0x7FF8_0000_0000_0000`,
    // uses `imul r64, r/m64, imm8` (`6B ... 07`).
    let mask_7ff8 = 0x7FF8_0000_0000_0000u64.to_le_bytes();
    for abi in [X86CallingConv::SysV, X86CallingConv::Win64] {
        let x86 = emit_region_for_abi(&mat7_region, false, abi);
        assert!(
            !x86.code.as_slice().windows(8).any(|w| w == mask_7ff8),
            "{abi:?}: expected compact shift NaN check with zero movabs 0x7FF8..."
        );
        let has_imul_7 = x86
            .code
            .as_slice()
            .windows(4)
            .any(|w| (w[0] & 0xF8) == 0x48 && w[1] == 0x6B && w[3] == 7);
        assert!(
            has_imul_7,
            "{abi:?}: expected 3-operand `imul r64, r/m64, 7` encoding"
        );
    }

    // 2. Pure Float fast-leaf (`clampf`): must emit `fast_entry_offset` on AArch64, SysV, and Win64!
    let clampf_id = find_fn(&module, "clampf");
    let clampf_region = verify_scalar_region_with_callees(
        &module,
        clampf_id,
        &module.typed_facts,
        false,
        &mut |_| CalleeResolution::Unavailable,
    )
    .expect("clampf must verify");
    let clampf_arm = emit_aarch64(&clampf_region).unwrap();
    assert!(
        clampf_arm.fast_entry_offset.is_some(),
        "AArch64 clampf must emit Float fast_entry_offset"
    );
    let clampf_words: Vec<u32> = clampf_arm
        .code
        .chunks_exact(4)
        .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
        .collect();
    let has_fcsel = clampf_words
        .iter()
        .any(|&w| (w & 0xFFE0_0C00) == 0x1E60_0C00);
    assert!(has_fcsel, "AArch64 Float fast-leaf clampf should emit FCSEL");
    for abi in [X86CallingConv::SysV, X86CallingConv::Win64] {
        let x86 = emit_region_for_abi(&clampf_region, false, abi);
        assert!(
            x86.fast_entry_offset.is_some(),
            "{abi:?} clampf must emit Float fast_entry_offset"
        );
    }

    // 3. x86_64 branchless `CMOVcc` diamond emission on `clamp_int` & `diamond_loop_inline`:
    for name in ["clamp_int", "diamond_loop_inline"] {
        let fid = find_fn(&module, name);
        let reg = verify_scalar_region_with_callees(
            &module,
            fid,
            &module.typed_facts,
            false,
            &mut |_| CalleeResolution::Unavailable,
        )
        .unwrap_or_else(|e| panic!("{name} must verify: {e:?}"));
        for abi in [X86CallingConv::SysV, X86CallingConv::Win64] {
            let x86 = emit_region_for_abi(&reg, false, abi);
            let has_cmov = x86
                .code
                .as_slice()
                .windows(3)
                .any(|w| (w[0] & 0xF8) == 0x48 && w[1] == 0x0F && (w[2] & 0xF0) == 0x40);
            assert!(
                has_cmov,
                "{name} ({abi:?}) expected branchless CMOVcc diamond encoding"
            );
        }
    }
}

#[test]
fn wave15_live_parity_and_adversarial_negative_controls() {
    if !host_supports_native_jit() {
        return;
    }
    let module = compile_source(WAVE15_SRC);

    let run_case = |name: &str, args: &[Value], max_instructions: u64| {
        let fid = find_fn(&module, name);
        let mut vm_t0 = make_image(&module)
            .instantiate(InterpreterConfig {
                jit_policy: JitPolicy::Disabled,
                timeout_ms: 0,
                max_instructions,
                ..Default::default()
            })
            .unwrap();
        let r_t0 = vm_t0.execute_function_with_args(fid, args);

        let mut vm_jit = make_image(&module)
            .instantiate(InterpreterConfig {
                jit_policy: JitPolicy::AllowNative,
                timeout_ms: 0,
                max_instructions,
                ..Default::default()
            })
            .unwrap();
        let r_jit = vm_jit.execute_function_with_args(fid, args);
        (
            r_t0,
            vm_t0.state.global_instruction_count,
            r_jit,
            vm_jit.state.global_instruction_count,
        )
    };

    let assert_val_eq = |label: &str, t0: Value, jit: Value| {
        if t0.is_float() && jit.is_float() {
            let a = t0.as_f64();
            let b = jit.as_f64();
            if a.is_nan() && b.is_nan() {
                return;
            }
            assert_eq!(
                a.to_bits(),
                b.to_bits(),
                "{label}: float bits mismatch T0={a:?} ({:#018x}) vs JIT={b:?} ({:#018x})",
                a.to_bits(),
                b.to_bits()
            );
        } else {
            assert_eq!(t0, jit, "{label}: value mismatch T0={t0:?} vs JIT={jit:?}");
        }
    };

    // 1. Mat7 purity + fixed-len 49 + GetE CSE + `* 7` + UBFX:
    let (r0, _, r1, _) = run_case("driver_mat7", &[], 0);
    assert_val_eq("driver_mat7", r0.unwrap(), r1.unwrap());

    // 2. Float fast-leaf `clampf` inside hot loop + all IEEE-754 edge cases:
    let (r0, _, r1, _) = run_case("loop_calling_clampf", &[Value::from_i64(500)], 0);
    assert_val_eq("loop_calling_clampf", r0.unwrap(), r1.unwrap());
    for mode in 0..=5 {
        let (r0, _, r1, _) = run_case("call_clampf_edge", &[Value::from_i64(mode)], 0);
        assert_val_eq(&format!("call_clampf_edge({mode})"), r0.unwrap(), r1.unwrap());
    }

    // 3. Branchless Int diamonds (`clamp_int`, `diamond_loop`) unmetered & metered:
    for (x, lo, hi) in [(-5, 0, 10), (5, 0, 10), (25, 0, 10), (i64::MIN / 4, -100, 100)] {
        let (r0, _, r1, _) = run_case(
            "clamp_int",
            &[Value::from_i64(x), Value::from_i64(lo), Value::from_i64(hi)],
            0,
        );
        assert_val_eq(&format!("clamp_int({x},{lo},{hi})"), r0.unwrap(), r1.unwrap());
    }
    let (r0, _, r1, _) = run_case("diamond_loop", &[Value::from_i64(250), Value::from_i64(13)], 0);
    assert_val_eq("diamond_loop", r0.unwrap(), r1.unwrap());
    // Metered step parity on diamond_loop:
    let (r0, c0, r1, c1) = run_case(
        "diamond_loop",
        &[Value::from_i64(40), Value::from_i64(7)],
        50_000,
    );
    assert_val_eq("diamond_loop(metered)", r0.unwrap(), r1.unwrap());
    assert_eq!(c0, c1, "diamond_loop metered retired step parity");

    // 4. Negative control: SetE MUST invalidate GetE CSE:
    let (r0, _, r1, _) = run_case("driver_sete_cse", &[], 0);
    assert_val_eq("driver_sete_cse", r0.unwrap(), r1.unwrap());

    // 5. Negative control: SetF MUST invalidate GetF CSE:
    let (r0, _, r1, _) = run_case("driver_setf_cse", &[], 0);
    assert_val_eq("driver_setf_cse", r0.unwrap(), r1.unwrap());

    // 6. Negative control: 12 simultaneous live dirty Int/Float temps forcing eviction spills:
    let (r0, _, r1, _) = run_case("driver_high_pressure", &[Value::from_i64(100)], 0);
    assert_val_eq("driver_high_pressure", r0.unwrap(), r1.unwrap());

    // 7. Negative control: two dynamic Lists of different lengths (in-bounds & OOB):
    let (r0, _, r1, _) = run_case("driver_two_lists_in_bounds", &[], 0);
    assert_val_eq("driver_two_lists_in_bounds", r0.unwrap(), r1.unwrap());
    let (r0, _, r1, _) = run_case("driver_two_lists_oob", &[], 0);
    assert!(
        r0.is_err() && r1.is_err(),
        "driver_two_lists_oob must fail on OOB in both T0 ({r0:?}) and JIT ({r1:?})"
    );

    // 8. Negative control: live CmpI/CmpF result after fused branch:
    for (a, b, fa, fb) in [
        (3, 9, 1.0, 2.0),
        (9, 3, 2.0, 1.0),
        (5, 5, 1.5, 1.5),
        (1, 2, f64::NAN, 1.0),
    ] {
        let (r0, _, r1, _) = run_case(
            "live_cmp_after_branch",
            &[
                Value::from_i64(a),
                Value::from_i64(b),
                Value::from_f64(fa),
                Value::from_f64(fb),
            ],
            0,
        );
        assert_val_eq("live_cmp_after_branch", r0.unwrap(), r1.unwrap());
    }

    // 9. Negative control: polymorphic Float/Int temps + mid-loop div-by-zero deopt + OSR exit:
    let (r0, _, r1, _) = run_case(
        "poly_temp_deopt_loop",
        &[Value::from_i64(50), Value::from_i64(25)],
        0,
    );
    assert!(
        r0.is_err() && r1.is_err(),
        "poly_temp_deopt_loop must error on div-by-zero in both T0 ({r0:?}) and JIT ({r1:?})"
    );
    let (r0, _, r1, _) = run_case(
        "poly_temp_deopt_loop",
        &[Value::from_i64(50), Value::from_i64(999)],
        0,
    );
    assert_val_eq("poly_temp_deopt_loop(ok)", r0.unwrap(), r1.unwrap());

    let (r0, _, r1, _) = run_case("osr_poly_temp_loop", &[Value::from_i64(200)], 0);
    assert_val_eq("osr_poly_temp_loop", r0.unwrap(), r1.unwrap());
    let (r0, c0, r1, c1) = run_case("osr_poly_temp_loop", &[Value::from_i64(60)], 200_000);
    assert_val_eq("osr_poly_temp_loop(metered)", r0.unwrap(), r1.unwrap());
    assert_eq!(c0, c1, "osr_poly_temp_loop metered step parity");

    // 10. Direct native mid-loop fuel-exhaustion deopt on `poly_temp_deopt_loop`:
    let poly_id = find_fn(&module, "poly_temp_deopt_loop");
    let compiled = CompiledScalarRegion::compile(
        JitPolicy::AllowNative,
        &module,
        poly_id,
        &module.typed_facts,
    )
    .expect("compile poly_temp_deopt_loop");
    let exit = compiled
        .execute(&[200, 999], 17)
        .expect("execute with tiny fuel");
    let (vbc_pc, regs) = match exit {
        NativeExit::FuelExhausted { vbc_pc, regs } => (vbc_pc, regs),
        other => panic!("expected FuelExhausted deopt on tiny fuel, got {other:?}"),
    };
    let resumed = verum_vbc::jit::resume_in_tier0(
        Arc::clone(&module),
        poly_id,
        vbc_pc,
        &regs,
    )
    .expect("resume in Tier-0 after mid-loop fuel deopt");
    let (r_ref, _, _, _) = run_case(
        "poly_temp_deopt_loop",
        &[Value::from_i64(200), Value::from_i64(999)],
        0,
    );
    assert_val_eq("poly_temp_deopt_loop(fuel_resume)", r_ref.unwrap(), resumed);
}
