//! Wave 16 verification suite (T6607):
//! - Cold deopt-stub state materialization (`DeoptFlushState` / `X86DeoptFlushState`):
//!   straight-line guards (`GetE`, `SetE`, `GetF`, `SetF`, `Div`, `Mod`) elide
//!   hot-path write-through stores and flush dirty cached GPRs, cached FPs, and
//!   lazy constants ONLY when a guard actually triggers (including under dirty
//!   eviction pressure and after single-predecessor diamond joins),
//! - O(1) epoch-based `RegCache::clear()` + O(N) `StoreElisionPlan` + 1-pass DAG
//!   liveness without stale cross-block constant/VN/FP-constant leaks,
//! - AArch64 1-instruction FP immediates (`MOVI Dd, #0`, `FMOV Dd, #imm8`
//!   exhaustively verified across all 256 encodings, `FCMP Dn, #0.0`) + cross-arch
//!   basic-block FP-constant reuse + x86_64 `XORPD`,
//! - Branchless x86_64 Float diamonds (`R10`/`R11` + `CMOVcc` + `ucomisd`/`cmpsd`)
//!   across all 4 Int/Float cmp×value combinations on BOTH SysV AMD64 & Win64,
//!   preserving exact `-0.0`, `+0.0`, `±Inf`, and `NaN` bit patterns,
//! - Zero-stack register-only x86_64 Float fast leaf (`XMM0..XMM3` + `RCX/RDX/R8/R9`)
//!   on BOTH SysV AMD64 & Win64,
//! - Exact metered `max_instructions` step parity across cold deopt guards.

#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_ast::FileId;
use verum_fast_parser::FastParser;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::instruction::{Instruction, Reg};
use verum_vbc::interpreter::{InterpreterConfig, InterpreterImage};
use verum_vbc::jit::aarch64::emit_aarch64;
use verum_vbc::jit::verify::{verify_scalar_region_with_callees, CalleeResolution};
use verum_vbc::jit::x86_64::emit_region_for_abi;
use verum_vbc::jit::{
    host_supports_native_jit, CompiledScalarRegion, JitPolicy, NativeExit, X86CallingConv,
};
use verum_common::List;
use verum_vbc::module::{FunctionDescriptor, FunctionId, VbcModule};
use verum_vbc::typed_facts::TypedExecutionFacts;
use verum_vbc::types::{TypeId, TypeRef};
use verum_vbc::value::Value;

fn compile_source(source: &str) -> Arc<VbcModule> {
    let parser = FastParser::new();
    let ast = parser
        .parse_module_str(source, FileId::new(1))
        .expect("parse Verum source");
    let mut module = VbcCodegen::with_config(CodegenConfig::new("jit_wave16"))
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

fn serialize_image(module: &VbcModule) -> List<u8> {
    let mut cloned = module.clone();
    verum_vbc::serialize::serialize_interpreter_cache(&mut cloned)
        .expect("serialize interpreter cache")
}

fn instantiate_from_bytes(bytes: &[u8], cfg: InterpreterConfig) -> verum_vbc::interpreter::Interpreter {
    let mut img = InterpreterImage::decode_cache(bytes).expect("decode image");
    img.prepare_dispatch();
    img.instantiate(cfg).expect("instantiate interpreter")
}

fn run_both(
    image_bytes: &[u8],
    fn_id: FunctionId,
    args: &[Value],
) -> (Result<Value, String>, Result<Value, String>) {
    let mut cfg_t0 = InterpreterConfig::default();
    cfg_t0.jit_policy = JitPolicy::Disabled;
    cfg_t0.timeout_ms = 0;
    let mut interp_t0 = instantiate_from_bytes(image_bytes, cfg_t0);
    let r_t0 = interp_t0
        .execute_function_with_args(fn_id, args)
        .map_err(|e| format!("{e:?}"));

    let mut cfg_jit = InterpreterConfig::default();
    cfg_jit.jit_policy = JitPolicy::AllowNative;
    cfg_jit.timeout_ms = 0;
    let mut interp_jit = instantiate_from_bytes(image_bytes, cfg_jit);
    let r_jit = interp_jit
        .execute_function_with_args(fn_id, args)
        .map_err(|e| format!("{e:?}"));

    (r_t0, r_jit)
}

fn assert_value_bit_exact(a: Value, b: Value, label: &str) {
    assert_eq!(
        a.bits(),
        b.bits(),
        "{label}: bit mismatch (tier0={a:?} 0x{:016x}, jit={b:?} 0x{:016x})",
        a.bits(),
        b.bits()
    );
}

const WAVE16_SRC: &str = r#"
type PairRec is {
    x: Float,
    y: Int,
    flag: Bool,
};

// 1. Cold deopt-stub materialization on GetE OOB:
//    dirty GPRs, dirty FPs, and dirty lazy Int/Float constants all live across GetE!
fn cold_deopt_gete_dirty_state(xs: &List<Float>, idx: Int, a: Int, x: Float) -> Float {
    let c_int = 42;
    let c_zero = 0.0;
    let d1 = a + 7;
    let d2 = d1 * 3 - c_int;
    let f1 = x * 1.5 + 0.25;
    let f2 = f1 + 2.0 + c_zero;
    let v = xs[idx];
    v + f2 + (d2 as Float) + (c_int as Float)
}

fn driver_cold_gete(idx: Int) -> Float {
    let mut xs: List<Float> = List.new();
    xs.push(1.25);
    xs.push(2.5);
    xs.push(3.75);
    xs.push(5.0);
    cold_deopt_gete_dirty_state(&xs, idx, 10, 4.0)
}

// 2. Cold deopt-stub materialization under BOTH dirty-eviction pressure (10 Int + 10 Float)
//    AND Div/Mod by zero!
fn cold_deopt_div_mod_pressure(a: Int, d: Int, x: Float, use_mod: Int) -> Int {
    let k1 = 17;
    let k2 = 99;
    let i0 = a + 1;
    let i1 = i0 + 2;
    let i2 = i1 + 3;
    let i3 = i2 + 4;
    let i4 = i3 + 5;
    let i5 = i4 + 6;
    let i6 = i5 + 7;
    let i7 = i6 + 8;
    let i8 = i7 + 9;
    let i9 = i8 + 10;
    let f0 = x + 0.5;
    let f1 = f0 * 1.5;
    let f2 = f1 + 0.25;
    let f3 = f2 - 0.125;
    let f4 = f3 + f0;
    let f5 = f4 * 0.5;
    let f6 = f5 + f1;
    let f7 = f6 - f2;
    let f8 = f7 + f3;
    let f9 = f8 + f4;
    let q = if use_mod == 0 {
        i9 / d
    } else {
        i9 % d
    };
    let fsum = (f0 + f1 + f2 + f3 + f4 + f5 + f6 + f7 + f8 + f9) as Int;
    q + i0 + i1 + i2 + i3 + i4 + i5 + i6 + i7 + i8 + k1 + k2 + fsum
}

// 3. Cold deopt on SetE NaN / Int48 overflow / OOB with dirty state live.
fn cold_deopt_sete_float(xs: &mut List<Float>, idx: Int, v: Float, a: Int) -> Float {
    let c = 13;
    let d = a * 5 + c;
    let f = (d as Float) * 0.25 + 1.5;
    xs[idx] = v;
    f + (d as Float) + xs[0]
}

fn driver_sete_float(mode: Int) -> Float {
    let mut xs: List<Float> = List.new();
    xs.push(1.5);
    xs.push(2.5);
    if mode == 0 {
        cold_deopt_sete_float(&mut xs, 1, 7.25, 4) + xs[1]
    } else if mode == 1 {
        let nan = 0.0 / 0.0;
        let r = cold_deopt_sete_float(&mut xs, 1, nan, 4);
        let is_nan = xs[1] != xs[1];
        if is_nan { r + 1000.0 } else { r }
    } else {
        cold_deopt_sete_float(&mut xs, 9, 3.0, 4)
    }
}

fn cold_deopt_sete_int(xs: &mut List<Int>, idx: Int, v: Int, a: Int) -> Int {
    let c = 29;
    let d = a * 3 + c;
    let e = d + 11;
    xs[idx] = v;
    d + e + c + xs[0]
}

fn driver_sete_int(mode: Int) -> Int {
    let mut xs: List<Int> = List.new();
    xs.push(10);
    xs.push(20);
    if mode == 0 {
        cold_deopt_sete_int(&mut xs, 1, 12345, 7) + xs[1]
    } else {
        // 1 << 50 overflows 48-bit inline NaN-box integer, triggering SetE deopt!
        let big = 1 << 50;
        cold_deopt_sete_int(&mut xs, 1, big, 7) + (xs[1] >> 40)
    }
}

// 4. Cold deopt on GetF/SetF NaN and Int48 overflow with dirty state live.
fn cold_deopt_getf_setf(p: &mut PairRec, v_f: Float, v_i: Int, a: Int) -> Float {
    let k = 77;
    let d = a * 7 + k;
    let f = (d as Float) * 0.5;
    let old_x = p.x;
    let old_y = p.y;
    p.x = v_f;
    p.y = v_i;
    let tag_sum = if p.flag { 1.0 } else { 0.0 };
    old_x + (old_y as Float) + f + (d as Float) + (k as Float) + tag_sum
}

fn driver_getf_setf(mode: Int) -> Float {
    if mode == 0 {
        let mut p = PairRec { x: 3.5, y: 12, flag: true };
        cold_deopt_getf_setf(&mut p, 8.25, 44, 5) + p.x + (p.y as Float)
    } else if mode == 1 {
        // Trigger GetF Float NaN deopt with dirty d/f/k live!
        let mut p = PairRec { x: 0.0 / 0.0, y: 12, flag: true };
        let r = cold_deopt_getf_setf(&mut p, 4.5, 9, 5);
        if r != r { p.x + (p.y as Float) + 500.0 } else { r }
    } else if mode == 2 {
        // Trigger SetF Float NaN deopt with dirty d/f/k/old_x/old_y live!
        let mut p = PairRec { x: 2.0, y: 12, flag: false };
        let r = cold_deopt_getf_setf(&mut p, 0.0 / 0.0, 9, 5);
        let written_nan = p.x != p.x;
        if written_nan { r + (p.y as Float) + 700.0 } else { r }
    } else {
        // Trigger SetF Int 48-bit overflow deopt with dirty state live!
        let mut p = PairRec { x: 2.0, y: 12, flag: true };
        let big = 1 << 50;
        let r = cold_deopt_getf_setf(&mut p, 6.5, big, 5);
        r + p.x + ((p.y >> 40) as Float)
    }
}

// 5. Cold deopt right after a single-predecessor diamond join (dirty out_reg!).
fn cold_deopt_after_diamond(xs: &List<Float>, idx: Int, x: Float, flag: Int) -> Float {
    let sel = if flag > 0 { x * 2.0 + 1.0 } else { -x * 0.5 + 3.0 };
    let v = xs[idx];
    sel + v
}

fn driver_diamond_deopt(idx: Int, flag: Int) -> Float {
    let mut xs: List<Float> = List.new();
    xs.push(10.0);
    xs.push(20.0);
    cold_deopt_after_diamond(&xs, idx, 6.0, flag)
}

// 6. Pure Float fast-leafs (`clampf`, `minf`, `maxf`) for zero-stack x86_64 + AArch64 FCSEL.
fn clampf(x: Float, lo: Float, hi: Float) -> Float {
    if x < lo {
        lo
    } else if x > hi {
        hi
    } else {
        x
    }
}

fn minf(a: Float, b: Float) -> Float {
    if a < b { a } else { b }
}

fn maxf(a: Float, b: Float) -> Float {
    if a > b { a } else { b }
}

// 7. All 4 diamond combinations (Int/Float cmp × Int/Float val) + Eq/Ne (x86 CMPSD)
//    + live cond across join + depth-2 Float expressions + signed -0.0 preservation.
fn float_diamonds_all_modes(mode: Int, a: Float, b: Float, k: Int) -> Float {
    if mode == 0 {
        // Float Lt -> Float depth-2 BinaryLeft / UnaryDepth1
        if a < b { a * 2.0 + 1.0 } else { -(b * 0.5) }
    } else if mode == 1 {
        // Float Le -> Float BinaryRight
        if a <= b { 10.0 - a * 0.5 } else { b + 3.25 }
    } else if mode == 2 {
        // Float Gt -> Float leaf (preserves -0.0 vs +0.0!)
        if a > b { a } else { b }
    } else if mode == 3 {
        // Float Ge -> Float with live cond
        let cond = a >= b;
        let v = if cond { a + 1.0 } else { b - 1.0 };
        if cond { v * 2.0 } else { v * 3.0 }
    } else if mode == 4 {
        // Float Eq -> Float (exercises x86_64 CMPSD EQ!)
        if a == b { a + 100.0 } else { b - 100.0 }
    } else if mode == 5 {
        // Float Ne -> Float with live cond (exercises x86_64 CMPSD NEQ!)
        let ne = a != b;
        let v = if ne { a * 3.0 } else { b * 5.0 };
        if ne { v + 7.0 } else { v - 7.0 }
    } else if mode == 6 {
        // Int cmp -> Float value
        if k > 0 { a * 1.5 + 0.5 } else { b * 0.25 - 1.0 }
    } else {
        // Float cmp -> Int value (including Eq/Ne on Float)
        let r1 = if a == b { 11 } else { 22 };
        let r2 = if a != b { 33 } else { 44 };
        let r3 = if a < 0.0 { 100 } else { 200 };
        (r1 + r2 + r3) as Float
    }
}

// 8. AArch64 FCMP #0.0 & FP-const reuse (including both +0.0 and -0.0 and NaN).
fn fcmp_zero_and_reuse(x: Float) -> Float {
    let z = 0.0;
    let c1 = 0.123456789012345;
    let c2 = 0.123456789012345;
    let c3 = 0.123456789012345;
    let mut acc = 0.0;
    if x == z { acc = acc + 1.0; }
    if x != z { acc = acc + 2.0; }
    if x < z { acc = acc + 4.0; }
    if x <= z { acc = acc + 8.0; }
    if x > z { acc = acc + 16.0; }
    if x >= z { acc = acc + 32.0; }
    if z < x { acc = acc + 64.0; }
    if z <= x { acc = acc + 128.0; }
    if z > x { acc = acc + 256.0; }
    if z >= x { acc = acc + 512.0; }
    acc + c1 + c2 + c3
}

// 9. Loop calling float fast-leaf + inline float diamond (saxpy_step shape).
fn saxpy_diamond_loop(xs: &mut List<Float>, ys: &List<Float>, n: Int, alpha: Float) -> Float {
    let mut i = 0;
    let mut sum = 0.0;
    while i < n {
        let x = xs[i];
        let y = ys[i];
        let z = if x > 0.0 { x * alpha + y } else { y - x * 0.5 };
        let c = clampf(z, -10.0, 10.0);
        xs[i] = c;
        sum = sum + c;
        i = i + 1;
    }
    sum
}

fn driver_saxpy_diamond(n: Int) -> Float {
    let mut xs: List<Float> = List.new();
    let mut ys: List<Float> = List.new();
    let mut i = 0;
    while i < n {
        xs.push(((i % 11) as Float) - 5.0);
        ys.push(((i % 7) as Float) * 0.25);
        i = i + 1;
    }
    saxpy_diamond_loop(&mut xs, &ys, n, 1.75) + xs[0] + xs[n - 1]
}

// 10. Many calls + blocks exercising epoch-based O(1) RegCache::clear() with zero stale leaks.
fn leaf_inc(x: Int) -> Int {
    x + 3
}

fn many_calls_and_blocks(seed: Int) -> Int {
    let a = 10;
    let mut s = leaf_inc(seed + a);
    if s > 5 { s = s + 1; } else { s = s - 1; }
    s = leaf_inc(s);
    let b = 20;
    if (s & 1) == 0 { s = s + b; } else { s = s - b; }
    s = leaf_inc(s);
    s = leaf_inc(s);
    if s > 0 { s = s + 7; } else { s = s - 7; }
    s = leaf_inc(s);
    s = leaf_inc(s);
    if (s & 2) == 0 { s = s + 13; } else { s = s + 29; }
    s = leaf_inc(s);
    s = leaf_inc(s);
    s = leaf_inc(s);
    s = leaf_inc(s);
    s + a + b
}
"#;

#[test]
fn wave16_cold_deopt_materializes_dirty_regs_and_consts_exact() {
    let module = compile_source(WAVE16_SRC);
    let image = serialize_image(&module);

    // 1a. GetE in-bounds & OOB (verifies dirty GPRs + FPs + lazy consts on cold deopt!).
    let f_gete = find_fn(&module, "driver_cold_gete");
    for idx in [0i64, 3, -1, 4, 99] {
        let (r0, rj) = run_both(&image, f_gete, &[Value::from_i64(idx)]);
        match (r0, rj) {
            (Ok(v0), Ok(vj)) => assert_value_bit_exact(v0, vj, &format!("driver_cold_gete({idx})")),
            (Err(_), Err(_)) => {} // both cleanly raised index-out-of-bounds error
            (a, b) => panic!("driver_cold_gete({idx}) mismatch: tier0={a:?}, jit={b:?}"),
        }
    }

    // 1b. Div/Mod by zero AND non-zero under 10-GPR + 10-FP dirty eviction pressure.
    let f_div = find_fn(&module, "cold_deopt_div_mod_pressure");
    for use_mod in [0i64, 1] {
        for d in [3i64, -1, 0] {
            let args = [
                Value::from_i64(100),
                Value::from_i64(d),
                Value::from_f64(2.5),
                Value::from_i64(use_mod),
            ];
            let (r0, rj) = run_both(&image, f_div, &args);
            match (r0, rj) {
                (Ok(v0), Ok(vj)) => {
                    assert_value_bit_exact(v0, vj, &format!("div_mod(d={d}, mod={use_mod})"))
                }
                (Err(_), Err(_)) => assert_eq!(d, 0),
                (a, b) => panic!("div_mod(d={d}, mod={use_mod}) mismatch: tier0={a:?}, jit={b:?}"),
            }
        }
    }

    // 1c. SetE Float (normal, NaN deopt, OOB deopt) & SetE Int (normal, Int48 overflow deopt).
    let f_sete_f = find_fn(&module, "driver_sete_float");
    for mode in [0i64, 1, 2] {
        let (r0, rj) = run_both(&image, f_sete_f, &[Value::from_i64(mode)]);
        match (r0, rj) {
            (Ok(v0), Ok(vj)) => assert_value_bit_exact(v0, vj, &format!("driver_sete_float({mode})")),
            (Err(_), Err(_)) => assert_eq!(mode, 2),
            (a, b) => panic!("driver_sete_float({mode}) mismatch: tier0={a:?}, jit={b:?}"),
        }
    }
    let f_sete_i = find_fn(&module, "driver_sete_int");
    for mode in [0i64, 1] {
        let (r0, rj) = run_both(&image, f_sete_i, &[Value::from_i64(mode)]);
        assert_value_bit_exact(
            r0.expect("t0 sete_int"),
            rj.expect("jit sete_int"),
            &format!("driver_sete_int({mode})"),
        );
    }

    // 1d. GetF/SetF Float NaN + Int48 overflow deopt recovery.
    let f_rec = find_fn(&module, "driver_getf_setf");
    for mode in [0i64, 1, 2, 3] {
        let (r0, rj) = run_both(&image, f_rec, &[Value::from_i64(mode)]);
        assert_value_bit_exact(
            r0.expect("t0 getf_setf"),
            rj.expect("jit getf_setf"),
            &format!("driver_getf_setf({mode})"),
        );
    }

    // 1e. Cold deopt right after single-predecessor diamond join.
    let f_diam_deopt = find_fn(&module, "driver_diamond_deopt");
    for flag in [1i64, 0] {
        for idx in [0i64, 1, 7] {
            let (r0, rj) = run_both(
                &image,
                f_diam_deopt,
                &[Value::from_i64(idx), Value::from_i64(flag)],
            );
            match (r0, rj) {
                (Ok(v0), Ok(vj)) => assert_value_bit_exact(
                    v0,
                    vj,
                    &format!("driver_diamond_deopt({idx}, {flag})"),
                ),
                (Err(_), Err(_)) => assert_eq!(idx, 7),
                (a, b) => panic!("driver_diamond_deopt({idx}, {flag}): t0={a:?}, jit={b:?}"),
            }
        }
    }
}

#[test]
fn wave16_cold_deopt_direct_register_window_inspection() {
    if !host_supports_native_jit() {
        return;
    }
    // Directly invoke a compiled region whose `Div` triggers `DivisionByZero`
    // after writing dirty cached GPRs and dirty lazy constants, and assert the
    // raw `regs[]` window was populated bit-for-bit by the cold deopt stub!
    let src = r#"
fn div_with_dirty_state(a: Int, b: Int) -> Int {
    let k = 777;
    let t1 = a * 3 + 11;
    let t2 = t1 + k;
    let q = t2 / b;
    q + t1 + t2 + k
}
"#;
    let module = compile_source(src);
    let fn_id = find_fn(&module, "div_with_dirty_state");
    let region = verify_scalar_region_with_callees(
        &module,
        fn_id,
        &module.typed_facts,
        false,
        &mut |_| CalleeResolution::Unavailable,
    )
    .expect("verify div_with_dirty_state");
    let compiled = CompiledScalarRegion::compile(
        JitPolicy::AllowNative,
        &module,
        fn_id,
        &module.typed_facts,
    )
    .expect("compile div_with_dirty_state");

    // Normal call (b = 5):
    let exit = compiled.execute(&[20, 5], 1000).expect("execute normal");
    let t1 = 20 * 3 + 11; // 71
    let t2 = t1 + 777; // 848
    assert_eq!(
        exit,
        NativeExit::Returned {
            value: t2 / 5 + t1 + t2 + 777,
            remaining_fuel: 1000,
        }
    );

    // Deopt call (b = 0): verify every live scalar at the Div PC was materialized
    // into `regs[]` by the cold deopt stub (despite zero hot-path stores!).
    let exit = compiled.execute(&[20, 0], 1000).expect("execute div0");
    let NativeExit::DivisionByZero { vbc_pc, regs } = exit else {
        panic!("expected DivisionByZero deopt, got {exit:?}");
    };
    let sidx = *region.pc_to_index.get(&vbc_pc).expect("valid deopt pc");
    let mut saw_777 = false;
    let mut saw_71 = false;
    let mut saw_848 = false;
    for (r, kind) in region.instructions[sidx].in_slot_kinds.iter().enumerate() {
        if kind.is_live_value() {
            if regs[r] == 777 {
                saw_777 = true;
            }
            if regs[r] == 71 {
                saw_71 = true;
            }
            if regs[r] == 848 {
                saw_848 = true;
            }
        }
    }
    assert!(
        saw_777 && saw_71 && saw_848,
        "expected materialized k=777, t1=71, t2=848 in regs={regs:?}"
    );
}

#[test]
fn wave16_float_diamonds_and_fcmp_zero_bit_exact_parity() {
    let module = compile_source(WAVE16_SRC);
    let image = serialize_image(&module);

    let f_diam = find_fn(&module, "float_diamonds_all_modes");
    let test_vals = [
        -3.5f64,
        -0.0f64,
        0.0f64,
        0.5f64,
        3.5f64,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::NAN,
    ];
    for mode in 0..8i64 {
        for &a in &test_vals {
            for &b in &[-0.0f64, 0.0f64, 3.5f64, f64::NAN] {
                for k in [-1i64, 0, 5] {
                    let args = [
                        Value::from_i64(mode),
                        Value::from_f64(a),
                        Value::from_f64(b),
                        Value::from_i64(k),
                    ];
                    let (r0, rj) = run_both(&image, f_diam, &args);
                    let v0 = r0.expect("t0 diamond");
                    let vj = rj.expect("jit diamond");
                    if v0.is_float() && v0.as_f64().is_nan() {
                        assert!(
                            vj.is_float() && vj.as_f64().is_nan(),
                            "mode={mode} a={a} b={b}: expected NaN, got {vj:?}"
                        );
                    } else {
                        assert_value_bit_exact(
                            v0,
                            vj,
                            &format!("float_diamond(mode={mode}, a={a:?}, b={b:?}, k={k})"),
                        );
                    }
                }
            }
        }
    }

    // Check `clampf`, `minf`, `maxf` edge cases including `-0.0`, `±Inf`, `NaN`.
    for name in ["minf", "maxf"] {
        let fid = find_fn(&module, name);
        for &a in &test_vals {
            for &b in &test_vals {
                let (r0, rj) = run_both(&image, fid, &[Value::from_f64(a), Value::from_f64(b)]);
                let v0 = r0.expect("t0");
                let vj = rj.expect("jit");
                if v0.is_float() && v0.as_f64().is_nan() {
                    assert!(vj.is_float() && vj.as_f64().is_nan());
                } else {
                    assert_value_bit_exact(v0, vj, &format!("{name}({a:?}, {b:?})"));
                }
            }
        }
    }
    let f_clamp = find_fn(&module, "clampf");
    for &x in &test_vals {
        let (r0, rj) = run_both(
            &image,
            f_clamp,
            &[Value::from_f64(x), Value::from_f64(0.0), Value::from_f64(1.0)],
        );
        let v0 = r0.expect("t0 clampf");
        let vj = rj.expect("jit clampf");
        if v0.is_float() && v0.as_f64().is_nan() {
            assert!(vj.is_float() && vj.as_f64().is_nan());
        } else {
            assert_value_bit_exact(v0, vj, &format!("clampf({x:?}, 0.0, 1.0)"));
        }
    }

    // Check `fcmp_zero_and_reuse` across +0.0, -0.0, ±1.5, ±Inf, NaN.
    let f_zero = find_fn(&module, "fcmp_zero_and_reuse");
    for &x in &test_vals {
        let (r0, rj) = run_both(&image, f_zero, &[Value::from_f64(x)]);
        assert_value_bit_exact(
            r0.expect("t0 fcmp_zero"),
            rj.expect("jit fcmp_zero"),
            &format!("fcmp_zero_and_reuse({x:?})"),
        );
    }

    // Check looped saxpy_diamond + many_calls_and_blocks (epoch clear).
    let f_saxpy = find_fn(&module, "driver_saxpy_diamond");
    let (r0, rj) = run_both(&image, f_saxpy, &[Value::from_i64(64)]);
    assert_value_bit_exact(r0.expect("t0 saxpy"), rj.expect("jit saxpy"), "driver_saxpy_diamond");

    let f_many = find_fn(&module, "many_calls_and_blocks");
    for seed in [-100i64, -1, 0, 1, 7, 42] {
        let (r0, rj) = run_both(&image, f_many, &[Value::from_i64(seed)]);
        assert_value_bit_exact(
            r0.expect("t0 many_calls"),
            rj.expect("jit many_calls"),
            &format!("many_calls_and_blocks({seed})"),
        );
    }
}

#[test]
fn wave16_aarch64_fmov_imm8_exhaustive_256_and_fcmp_zero_encodings() {
    // Verify ALL 256 AArch64 `FMOV Dd, #imm8` values emit 1-instruction `FMOV`
    // (`0x1E60_1000 | (imm8 << 13) | dd`), `+0.0` emits `MOVI Dd, #0` (`0x2F00_E400`),
    // and `-0.0` preserves its exact negative zero sign bit `0x8000_0000_0000_0000`!
    for imm8 in 0..=255u8 {
        let sign = u64::from((imm8 >> 7) & 1);
        let b = (imm8 >> 6) & 1;
        let cd = u64::from((imm8 >> 4) & 3);
        let frac4 = u64::from(imm8 & 0xF);
        let exp: u64 = if b == 0 { 1024 + cd } else { 1020 + cd };
        let expected_bits: u64 = (sign << 63) | (exp << 52) | (frac4 << 48);
        let val = f64::from_bits(expected_bits);

        let mut m = VbcModule::new("fmov_imm8_test".to_string());
        let name_id = m.intern_string("f");
        let bc_start = m.bytecode.len() as u32;
        verum_vbc::bytecode::encode_instruction(
            &Instruction::LoadF {
                dst: Reg(0),
                value: val,
            },
            &mut m.bytecode,
        );
        verum_vbc::bytecode::encode_instruction(
            &Instruction::Ret { value: Reg(0) },
            &mut m.bytecode,
        );
        let bc_len = m.bytecode.len() as u32 - bc_start;
        let mut desc = FunctionDescriptor::new(name_id);
        desc.id = FunctionId(0);
        desc.bytecode_offset = bc_start;
        desc.bytecode_length = bc_len;
        desc.register_count = 1;
        desc.return_type = TypeRef::Concrete(TypeId::FLOAT);
        m.add_function(desc);
        m.typed_facts = TypedExecutionFacts::derive_for_module(&m);

        let region = verify_scalar_region_with_callees(
            &m,
            FunctionId(0),
            &m.typed_facts,
            false,
            &mut |_| CalleeResolution::Unavailable,
        )
        .expect("verify LoadF imm8");
        let emitted = emit_aarch64(&region).expect("emit aarch64");
        let words: Vec<u32> = emitted
            .code
            .chunks_exact(4)
            .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
            .collect();
        let expected_fmov = 0x1E60_1000u32 | (u32::from(imm8) << 13);
        assert!(
            words.contains(&expected_fmov),
            "imm8=0x{imm8:02x} (val={val}, bits=0x{expected_bits:016x}) did not emit FMOV D0, #imm8 (expected 0x{expected_fmov:08x}, words={words:08x?})"
        );

        #[cfg(target_arch = "aarch64")]
        if host_supports_native_jit() {
            let compiled = CompiledScalarRegion::compile(
                JitPolicy::AllowNative,
                &m,
                FunctionId(0),
                &m.typed_facts,
            )
            .expect("compile imm8");
            let exit = compiled.execute(&[], 100).expect("execute imm8");
            assert_eq!(
                exit,
                NativeExit::Returned {
                    value: expected_bits as i64,
                    remaining_fuel: 100,
                },
                "hardware mismatch for FMOV imm8=0x{imm8:02x}"
            );
        }
    }

    // Verify `+0.0` emits `MOVI D0, #0` (`0x2F00_E400`) and `-0.0` preserves sign bit!
    for (val, expect_movi) in [(0.0f64, true), (-0.0f64, false)] {
        let mut m = VbcModule::new("fmov_zero_test".to_string());
        let name_id = m.intern_string("f");
        let bc_start = m.bytecode.len() as u32;
        verum_vbc::bytecode::encode_instruction(
            &Instruction::LoadF {
                dst: Reg(0),
                value: val,
            },
            &mut m.bytecode,
        );
        verum_vbc::bytecode::encode_instruction(
            &Instruction::Ret { value: Reg(0) },
            &mut m.bytecode,
        );
        let bc_len = m.bytecode.len() as u32 - bc_start;
        let mut desc = FunctionDescriptor::new(name_id);
        desc.id = FunctionId(0);
        desc.bytecode_offset = bc_start;
        desc.bytecode_length = bc_len;
        desc.register_count = 1;
        desc.return_type = TypeRef::Concrete(TypeId::FLOAT);
        m.add_function(desc);
        m.typed_facts = TypedExecutionFacts::derive_for_module(&m);

        let region = verify_scalar_region_with_callees(
            &m,
            FunctionId(0),
            &m.typed_facts,
            false,
            &mut |_| CalleeResolution::Unavailable,
        )
        .expect("verify LoadF zero");
        let emitted = emit_aarch64(&region).expect("emit aarch64");
        let words: Vec<u32> = emitted
            .code
            .chunks_exact(4)
            .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
            .collect();
        // Exclude the unreachable 2-word fall-off-end safety return (`MOVI D0, #0; RET`).
        let body_words = &words[..words.len().saturating_sub(2)];
        assert_eq!(
            body_words.contains(&0x2F00_E400),
            expect_movi,
            "val={val:?} MOVI D0,#0 presence mismatch: body_words={body_words:08x?}"
        );
        if host_supports_native_jit() {
            let compiled = CompiledScalarRegion::compile(
                JitPolicy::AllowNative,
                &m,
                FunctionId(0),
                &m.typed_facts,
            )
            .expect("compile zero");
            let exit = compiled.execute(&[], 100).expect("execute zero");
            assert_eq!(
                exit,
                NativeExit::Returned {
                    value: val.to_bits() as i64,
                    remaining_fuel: 100,
                }
            );
        }
    }

    // Verify `fcmp_zero_and_reuse` emits `FCMP Dn, #0.0` on AArch64.
    let module = compile_source(WAVE16_SRC);
    let f_zero = find_fn(&module, "fcmp_zero_and_reuse");
    let region = verify_scalar_region_with_callees(
        &module,
        f_zero,
        &module.typed_facts,
        false,
        &mut |_| CalleeResolution::Unavailable,
    )
    .expect("verify fcmp_zero_and_reuse");
    let emitted = emit_aarch64(&region).expect("emit aarch64 fcmp_zero_and_reuse");
    let fcmp_zero_count = emitted
        .code
        .chunks_exact(4)
        .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
        .filter(|&w| (w & 0xFFFF_FC1F) == 0x1E60_2008)
        .count();
    assert!(
        fcmp_zero_count >= 6,
        "expected >= 6 `FCMP Dn, #0.0` instructions in fcmp_zero_and_reuse, got {fcmp_zero_count}"
    );
}

#[test]
fn wave16_x86_64_float_cmovcc_and_zero_stack_leaf_sysv_and_win64() {
    let module = compile_source(WAVE16_SRC);

    // 1. `clampf`, `minf`, `maxf` MUST emit zero-stack Float fast leaf + `CMOVcc` on SysV & Win64!
    for name in ["clampf", "minf", "maxf"] {
        let fid = find_fn(&module, name);
        let region = verify_scalar_region_with_callees(
            &module,
            fid,
            &module.typed_facts,
            false,
            &mut |_| CalleeResolution::Unavailable,
        )
        .unwrap_or_else(|e| panic!("verify {name}: {e:?}"));
        for abi in [X86CallingConv::SysV, X86CallingConv::Win64] {
            let emitted = emit_region_for_abi(&region, false, abi);
            let fast_off = emitted
                .fast_entry_offset
                .unwrap_or_else(|| panic!("{name} ({abi:?}) must emit fast_entry_offset"));
            let fast_body = &emitted.code.as_slice()[fast_off..];
            // Zero-stack fast leaf MUST NOT emit `sub rsp, imm8` (`48 83 EC`)!
            let has_sub_rsp = fast_body.windows(3).any(|w| w == [0x48, 0x83, 0xEC]);
            assert!(
                !has_sub_rsp,
                "{name} ({abi:?}) should be zero-stack (no `sub rsp`), body={fast_body:02x?}"
            );
            // Must contain branchless `CMOVcc` (`0F 40..=4F`)!
            let has_cmov = fast_body
                .windows(2)
                .any(|w| w[0] == 0x0F && (0x40..=0x4F).contains(&w[1]));
            assert!(
                has_cmov,
                "{name} ({abi:?}) should emit branchless CMOVcc Float diamond"
            );
        }
    }

    // 2. `float_diamonds_all_modes` MUST emit `CMPSD` (`0F C2`) + `CMOVcc` on BOTH SysV & Win64!
    let f_diam = find_fn(&module, "float_diamonds_all_modes");
    let region = verify_scalar_region_with_callees(
        &module,
        f_diam,
        &module.typed_facts,
        false,
        &mut |_| CalleeResolution::Unavailable,
    )
    .expect("verify float_diamonds_all_modes");
    for abi in [X86CallingConv::SysV, X86CallingConv::Win64] {
        let emitted = emit_region_for_abi(&region, false, abi);
        let code = emitted.code.as_slice();
        let has_cmpsd = code.windows(2).any(|w| w[0] == 0x0F && w[1] == 0xC2);
        let cmov_count = code
            .windows(2)
            .filter(|w| w[0] == 0x0F && (0x40..=0x4F).contains(&w[1]))
            .count();
        assert!(
            has_cmpsd,
            "float_diamonds_all_modes ({abi:?}) should emit CMPSD for Eq/Ne"
        );
        assert!(
            cmov_count >= 5,
            "float_diamonds_all_modes ({abi:?}) should emit >= 5 CMOVcc, got {cmov_count}"
        );
    }

    // 3. `fcmp_zero_and_reuse` MUST emit `XORPD` (`66 ... 0F 57`) for `+0.0` on SysV & Win64!
    let f_zero = find_fn(&module, "fcmp_zero_and_reuse");
    let region_z = verify_scalar_region_with_callees(
        &module,
        f_zero,
        &module.typed_facts,
        false,
        &mut |_| CalleeResolution::Unavailable,
    )
    .expect("verify fcmp_zero_and_reuse");
    for abi in [X86CallingConv::SysV, X86CallingConv::Win64] {
        let emitted = emit_region_for_abi(&region_z, false, abi);
        let has_xorpd = emitted
            .code
            .as_slice()
            .windows(2)
            .any(|w| w[0] == 0x0F && w[1] == 0x57);
        assert!(
            has_xorpd,
            "fcmp_zero_and_reuse ({abi:?}) should emit XORPD for +0.0"
        );
    }
}

#[test]
fn wave16_metered_step_parity_across_cold_deopt_and_loops() {
    let module = compile_source(WAVE16_SRC);
    let image_bytes = serialize_image(&module);

    for (fn_name, args) in [
        ("driver_cold_gete", vec![Value::from_i64(2)]),
        ("driver_cold_gete", vec![Value::from_i64(99)]),
        ("driver_sete_float", vec![Value::from_i64(1)]),
        ("driver_getf_setf", vec![Value::from_i64(2)]),
        ("driver_saxpy_diamond", vec![Value::from_i64(20)]),
    ] {
        let fid = find_fn(&module, fn_name);
        for limit in [10u64, 30, 80, 250, 10_000] {
            let mut cfg_t0 = InterpreterConfig::default();
            cfg_t0.jit_policy = JitPolicy::Disabled;
            cfg_t0.timeout_ms = 0;
            cfg_t0.max_instructions = limit;
            let mut i_t0 = instantiate_from_bytes(&image_bytes, cfg_t0);
            let r_t0 = i_t0.execute_function_with_args(fid, &args);

            let mut cfg_jit = InterpreterConfig::default();
            cfg_jit.jit_policy = JitPolicy::AllowNative;
            cfg_jit.timeout_ms = 0;
            cfg_jit.max_instructions = limit;
            let mut i_jit = instantiate_from_bytes(&image_bytes, cfg_jit);
            let r_jit = i_jit.execute_function_with_args(fid, &args);

            match (&r_t0, &r_jit) {
                (Ok(v0), Ok(vj)) => {
                    assert_value_bit_exact(*v0, *vj, &format!("{fn_name} limit={limit}"));
                }
                (Err(e0), Err(ej)) => {
                    assert_eq!(
                        std::mem::discriminant(e0),
                        std::mem::discriminant(ej),
                        "{fn_name} limit={limit}: error kind mismatch t0={e0:?} jit={ej:?}"
                    );
                }
                _ => panic!("{fn_name} limit={limit}: outcome mismatch t0={r_t0:?} jit={r_jit:?}"),
            }
        }
    }
}
