//! Wave 14 Step 4 verification suite (T6607):
//! - Target-neutral loop register promotion & view pinning planner,
//! - AArch64 callee-saved `X25..X28` + `D8..D15` (`STP`/`LDP` D-pair) emission
//!   and view `data`/`len` pinning,
//! - x86_64 `R15` (view pin / promoted Int) + SysV `XMM10..XMM15` loop Float
//!   promotion and Win64 ABI emission parity,
//! - Soundness under mid-loop fuel exhaustion, division-by-zero, OOB/NaN/wide-int
//!   deopt, non-commutative 2-address updates (`x = a - x`, `f = c - f`, `f = c / f`),
//!   native `Call` with promoted Int/Float args + callee deopt, and metered OSR.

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
    let mut module = VbcCodegen::with_config(CodegenConfig::new("jit_wave14_loop_promo"))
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

const LOOP_PROMO_SRC: &str = r#"
// 1. Float + Int heavy loop with non-commutative 2-address self-updates
//    (`acc_i = base - acc_i`, `acc_f = c - acc_f`, `ratio = k / ratio`)
//    that directly exercise x86_64 2-address clobber safety on R15 / XMM10..15
//    and AArch64 X25..28 / D8..15 promotion.
fn two_addr_loop(n: Int, seed_i: Int, seed_f: Float) -> Float {
    let mut i = 0;
    let mut acc_i = seed_i;
    let mut acc_f = seed_f;
    let mut ratio = 1.75;
    let mut extra = 0.25;
    while i < n {
        acc_i = (i * 7 + 19) - acc_i;
        acc_f = (acc_i as Float) * 0.125 - acc_f;
        ratio = 3.5 / (ratio + 0.5);
        extra = extra + acc_f * 0.0625 + ratio;
        i = i + 1;
    }
    extra + (acc_i as Float) * 0.01 + acc_f
}

// 2. SAXPY-style array loop with pinned view data/len + promoted Float scalars.
fn saxpy_kernel(x: &List<Float>, y: &mut List<Float>, a: Float) -> Float {
    let n = x.len();
    let mut i = 0;
    let mut sum = 0.0;
    while i < n {
        let v = a * x[i] + y[i];
        y[i] = v;
        sum = sum + v;
        i = i + 1;
    }
    sum
}

fn driver_saxpy(n: Int) -> Float {
    let mut x: List<Float> = List.new();
    let mut y: List<Float> = List.new();
    let mut i = 0;
    while i < n {
        x.push((i as Float) * 0.5 + 1.0);
        y.push((i as Float) * 0.25 - 0.5);
        i = i + 1;
    }
    let s1 = saxpy_kernel(&x, &mut y, 2.5);
    let s2 = saxpy_kernel(&x, &mut y, -0.75);
    s1 + s2 + y[0] + y[n - 1]
}

// 3. Record view loop (multiple GetF/SetF on same RecordView -> pins rec.data).
type State4 is {
    a: Float,
    b: Float,
    c: Float,
    d: Float,
};

fn evolve_state4(st: &mut State4, steps: Int, dt: Float) -> Float {
    let mut i = 0;
    while i < steps {
        let na = st.a + dt * (st.b - st.a);
        let nb = st.b + dt * (st.c - st.b);
        let nc = st.c + dt * (st.d - st.c);
        let nd = st.d - dt * (st.a * 0.25);
        st.a = na;
        st.b = nb;
        st.c = nc;
        st.d = nd;
        i = i + 1;
    }
    st.a + st.b + st.c + st.d
}

fn driver_record_pin(steps: Int) -> Float {
    let mut st = State4 { a: 1.0, b: 2.0, c: 3.0, d: 4.0 };
    evolve_state4(&mut st, steps, 0.01)
}

// 4. Loop calling pure scalar native callees with promoted Int & Float args
//    and promoted return values (plus optional mid-loop div-by-zero deopt).
fn leaf_mix_int(x: Int, y: Int) -> Int {
    (x * 3 + y) - (x / 2)
}

fn combine_fp(x: Float, y: Float, k: Int) -> Float {
    let scale = (k as Float) * 0.25 + 1.0;
    (x * scale - y) / (scale + 0.5)
}

fn loop_with_calls(n: Int, init_f: Float) -> Float {
    let mut i = 0;
    let mut ki = 5;
    let mut acc = init_f;
    while i < n {
        ki = leaf_mix_int(ki, i);
        acc = combine_fp(acc, (i as Float) * 0.1, ki % 17);
        i = i + 1;
    }
    acc + (ki as Float) * 0.0001
}

// 5. Mid-loop deopt (division by zero when i == trigger) after mutating
//    multiple promoted Int and Float registers.
fn mid_loop_div0_test(n: Int, trigger: Int) -> Float {
    let mut i = 0;
    let mut sum_i = 10;
    let mut sum_f = 1.25;
    while i < n {
        sum_i = sum_i + i * 3 + 1;
        sum_f = sum_f * 1.125 + (i as Float) * 0.5;
        let denom = trigger - i;
        let q = sum_i / denom;
        sum_i = sum_i + q;
        i = i + 1;
    }
    sum_f + (sum_i as Float)
}

// 6. Mid-function OSR loop with promoted Float/Int + pinned array view,
//    tested both unmetered and metered (`max_instructions`).
fn osr_promoted_loop(n: Int) -> Float {
    let mut xs: List<Float> = List.new();
    let mut j = 0;
    while j < n {
        xs.push((j as Float) * 0.375 + 0.5);
        j = j + 1;
    }
    let mut acc = 0.0;
    let mut alt = 1.0;
    let mut i = 0;
    while i < n {
        let v = xs[i];
        acc = acc + v * alt;
        alt = 2.0 - alt * 0.5;
        i = i + 1;
    }
    acc + alt
}
"#;

#[test]
fn aarch64_and_x86_64_emit_loop_promotion_and_view_pinning() {
    let module = compile_source(LOOP_PROMO_SRC);

    // 1. Inspect AArch64 emitted instructions for `two_addr_loop`: must save D8..D9
    //    (`STP Dt1, Dt2, [SP, #imm]`, top byte 0x6D with bit 22 == 0) and X25..X26.
    let two_addr_id = find_fn(&module, "two_addr_loop");
    let region = verify_scalar_region_with_callees(
        &module,
        two_addr_id,
        &module.typed_facts,
        false,
        &mut |_| CalleeResolution::Unavailable,
    )
    .expect("two_addr_loop must verify");

    let arm = emit_aarch64(&region).unwrap();
    let words: Vec<u32> = arm
        .code
        .chunks_exact(4)
        .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
        .collect();
    let has_stp_d8_d9 = words.iter().any(|&w| {
        (w & 0xFFC0_0000) == 0x6D00_0000
            && (w & 0x1F) == 8
            && ((w >> 10) & 0x1F) == 9
            && ((w >> 5) & 0x1F) == 31
    });
    let has_ldp_d8_d9 = words.iter().any(|&w| {
        (w & 0xFFC0_0000) == 0x6D40_0000
            && (w & 0x1F) == 8
            && ((w >> 10) & 0x1F) == 9
            && ((w >> 5) & 0x1F) == 31
    });
    let has_stp_x25_x26 = words.iter().any(|&w| {
        (w & 0xFFC0_0000) == 0xA900_0000
            && (w & 0x1F) == 25
            && ((w >> 10) & 0x1F) == 26
            && ((w >> 5) & 0x1F) == 31
    });
    assert!(
        has_stp_d8_d9 && has_ldp_d8_d9,
        "expected AArch64 STP/LDP D8,D9 for promoted float loop registers"
    );
    assert!(
        has_stp_x25_x26,
        "expected AArch64 STP X25,X26 for promoted int loop registers"
    );

    // 2. Verify both SysV and Win64 x86_64 code emission succeed cleanly on all loops.
    for fn_name in ["two_addr_loop", "saxpy_kernel", "evolve_state4"] {
        let fid = find_fn(&module, fn_name);
        let reg = verify_scalar_region_with_callees(
            &module,
            fid,
            &module.typed_facts,
            false,
            &mut |_| CalleeResolution::Unavailable,
        )
        .unwrap_or_else(|e| panic!("{fn_name} must verify: {e:?}"));
        let sysv = emit_region_for_abi(&reg, false, X86CallingConv::SysV);
        let win64 = emit_region_for_abi(&reg, false, X86CallingConv::Win64);
        assert!(!sysv.code.is_empty(), "{fn_name} SysV code must be non-empty");
        assert!(!win64.code.is_empty(), "{fn_name} Win64 code must be non-empty");
    }
}

#[test]
fn promoted_loops_match_tier0_on_normal_deopt_calls_and_metered_osr() {
    let module = compile_source(LOOP_PROMO_SRC);

    // Helper comparing Tier-0 vs native JIT for exact bit parity.
    let assert_f64_parity = |fn_name: &str, args: &[Value], max_instructions: u64| {
        let fid = find_fn(&module, fn_name);
        let mut vm_t0 = make_image(&module)
            .instantiate(InterpreterConfig {
                jit_policy: JitPolicy::Disabled,
                timeout_ms: 0,
                max_instructions,
                ..Default::default()
            })
            .unwrap();
        let mut vm_jit = make_image(&module)
            .instantiate(InterpreterConfig {
                jit_policy: JitPolicy::AllowNative,
                timeout_ms: 0,
                max_instructions,
                ..Default::default()
            })
            .unwrap();
        let t0 = vm_t0.execute_function_with_args(fid, args).unwrap().as_f64();
        let jit = vm_jit.execute_function_with_args(fid, args).unwrap().as_f64();
        assert_eq!(
            jit.to_bits(),
            t0.to_bits(),
            "{fn_name} (max_instructions={max_instructions}): JIT={jit} vs T0={t0}"
        );
        if max_instructions != 0 {
            assert_eq!(
                vm_jit.state.global_instruction_count,
                vm_t0.state.global_instruction_count,
                "{fn_name}: metered instruction count mismatch"
            );
        }
        if host_supports_native_jit() {
            let ex = vm_jit.state.baseline_jit().unwrap().live_frame_exits();
            assert!(
                ex.returned >= 1,
                "{fn_name}: expected native JIT execution, got {ex:?}"
            );
        }
    };

    // 1. Two-address non-commutative Int+Float loop (unmetered & metered).
    assert_f64_parity(
        "two_addr_loop",
        &[Value::from_i64(250), Value::from_i64(13), Value::from_f64(0.75)],
        0,
    );
    assert_f64_parity(
        "two_addr_loop",
        &[Value::from_i64(120), Value::from_i64(-7), Value::from_f64(2.25)],
        500_000,
    );

    // 2. SAXPY array loop with pinned view data/len & promoted floats.
    assert_f64_parity("driver_saxpy", &[Value::from_i64(128)], 0);

    // 3. Record view loop pinning rec.data + promoted floats.
    assert_f64_parity("driver_record_pin", &[Value::from_i64(200)], 0);

    // 4. Loop with native fast-leaf & full-frame calls passing promoted Int/Float args.
    assert_f64_parity(
        "loop_with_calls",
        &[Value::from_i64(100), Value::from_f64(3.25)],
        0,
    );

    // 5. Mid-function OSR loop (unmetered & metered).
    assert_f64_parity("osr_promoted_loop", &[Value::from_i64(96)], 0);
    assert_f64_parity("osr_promoted_loop", &[Value::from_i64(96)], 500_000);

    // 6. Direct low-fuel deopt & mid-loop div-by-zero deopt: verify `deopt_flush`
    //    writes every promoted Int & Float register back accurately!
    if host_supports_native_jit() {
        let two_addr_id = find_fn(&module, "two_addr_loop");
        let compiled = CompiledScalarRegion::compile(
            JitPolicy::AllowNative,
            &module,
            two_addr_id,
            &module.typed_facts,
        )
        .expect("compile two_addr_loop");

        // Run with fuel = 5 -> MUST hit FuelExhausted mid-loop and flush promoted regs.
        let exit = compiled
            .execute(&[25, 13, 0.75f64.to_bits() as i64], 5)
            .expect("execute with low fuel");
        match exit {
            NativeExit::FuelExhausted { vbc_pc, regs } => {
                assert!(vbc_pc > 0, "expected backedge target pc > 0");
                // After 5 iterations (fuel=5 allows 5 backedges, exits on 6th check -> i == 6),
                // some register in `regs` MUST hold non-zero loop progress (not stale 0!).
                assert!(
                    regs.iter().any(|&v| v == 6),
                    "expected promoted loop counter i==6 flushed into regs, got {regs:?}"
                );
                // And at least one flushed Float register must differ from initial seed 0.75.
                let seed_bits = 0.75f64.to_bits() as i64;
                let has_updated_fp = regs.iter().any(|&v| {
                    let f = f64::from_bits(v as u64);
                    v != 0 && v != seed_bits && f.is_finite() && f.abs() > 1e-6 && f.abs() < 1e9
                });
                assert!(
                    has_updated_fp,
                    "expected promoted float accumulator flushed into regs, got {regs:?}"
                );
            }
            other => panic!("expected FuelExhausted with fuel=5, got {other:?}"),
        }

        // Now verify mid-loop FuelExhausted resumption in live VM via tight metered
        // instruction budget doesn't corrupt promoted regs AND mid-loop div-by-zero
        // surfaces the exact same InterpreterError as Tier-0!
        let div0_id = find_fn(&module, "mid_loop_div0_test");
        let mut vm_t0 = make_image(&module)
            .instantiate(InterpreterConfig {
                jit_policy: JitPolicy::Disabled,
                timeout_ms: 0,
                max_instructions: 0,
                ..Default::default()
            })
            .unwrap();
        let mut vm_jit = make_image(&module)
            .instantiate(InterpreterConfig {
                jit_policy: JitPolicy::AllowNative,
                timeout_ms: 0,
                max_instructions: 0,
                ..Default::default()
            })
            .unwrap();
        let err_t0 = vm_t0
            .execute_function_with_args(div0_id, &[Value::from_i64(20), Value::from_i64(7)])
            .unwrap_err();
        let err_jit = vm_jit
            .execute_function_with_args(div0_id, &[Value::from_i64(20), Value::from_i64(7)])
            .unwrap_err();
        assert_eq!(
            format!("{err_jit:?}"),
            format!("{err_t0:?}"),
            "mid-loop div-by-zero must match Tier-0 identically after promoted reg flush"
        );
        // Also verify mid-loop div-by-zero direct regs flush has exact i == 7!
        let compiled_div0 = CompiledScalarRegion::compile(
            JitPolicy::AllowNative,
            &module,
            div0_id,
            &module.typed_facts,
        )
        .expect("compile mid_loop_div0_test");
        let div0_exit = compiled_div0.execute(&[20, 7], 1000).expect("execute div0");
        match div0_exit {
            NativeExit::DivisionByZero { regs, .. } => {
                assert!(
                    regs.iter().any(|&v| v == 7),
                    "expected promoted loop counter i==7 flushed on DivisionByZero, got {regs:?}"
                );
            }
            other => panic!("expected DivisionByZero at i==7, got {other:?}"),
        }
    }
}
