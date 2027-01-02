//! Wave 12 baseline JIT & OSR tests (T6607):
//! - Whole-function and OSR AArch64 lowering for `MathExtended::{ExpF64, LogF64}`
//!   via pure-Rust IEEE-754 trampolines (both unmetered and metered parity)
//! - OSR pure-scalar native callees (`softplus`, `clampf`) and `GetF` on verified
//!   parameter `RecordView`s (derived `RecordFieldArray` views for `Density7.sigma`,
//!   `Density7.copy`, `Density7.multiply`, and `Density7.from_cholesky` 5/5 loops)
//! - Negative controls: impure/allocating callees rejected from OSR; exact
//!   metered instruction counts; zero heap leaks under repeated calls.
#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::interpreter::{InterpreterConfig, InterpreterImage};
use verum_vbc::jit::verify::{
    CalleeResolution, VerifiedNativeCall, verify_osr_loop_regions_with_callees,
    verify_scalar_region,
};
use verum_vbc::jit::{JitCache, JitPolicy};
use verum_vbc::module::{FunctionId, VbcModule};
use verum_vbc::typed_facts::TypedExecutionFacts;
use verum_vbc::value::Value;

fn compile_source(source: &str) -> VbcModule {
    let ast = Parser::new(source).parse_module().expect("parse");
    let mut module = VbcCodegen::with_config(CodegenConfig::new("jit_wave12"))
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

const UHM_DENSITY7_SRC: &str = r#"
const EPS: Float = 1e-15;

fn clampf(x: Float, lo: Float, hi: Float) -> Float {
    if x < lo { lo } else if x > hi { hi } else { x }
}

fn softplus(x: Float) -> Float {
    if x > 20.0 { x } else { (1.0 + x.exp()).ln() }
}

fn impure_helper(x: Float) -> Float {
    let tmp = [x; 4];
    tmp[0] + 1.0
}

type Density7 is {
    re: [Float; 49],
    im: [Float; 49],
};

implement Density7 {
    public fn from_cholesky(params: &[Float; 49]) -> Density7 {
        let mut l_re = [0.0; 49];
        let mut l_im = [0.0; 49];
        for i in 0..7 {
            l_re[i * 7 + i] = softplus(params[i]);
        }
        let mut idx = 7;
        for i in 1..7 {
            for j in 0..i {
                l_re[i * 7 + j] = params[idx];
                l_im[i * 7 + j] = params[idx + 21];
                idx = idx + 1;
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
                    let b_im = 0.0 - l_im[j * 7 + k];
                    s_re = s_re + (a_re * b_re - a_im * b_im);
                    s_im = s_im + (a_re * b_im + a_im * b_re);
                }
                g_re[i * 7 + j] = s_re;
                g_im[i * 7 + j] = s_im;
            }
        }
        let mut tr = 0.0;
        for i in 0..7 {
            tr = tr + g_re[i * 7 + i];
        }
        let inv = if tr > EPS { 1.0 / tr } else { 1.0 / 7.0 };
        let mut re = [0.0; 49];
        let mut im = [0.0; 49];
        for x in 0..49 {
            re[x] = g_re[x] * inv;
            im[x] = g_im[x] * inv;
        }
        Density7 { re: re, im: im }
    }

    public fn sigma(&self) -> [Float; 7] {
        let mut s = [0.0; 7];
        for k in 0..7 {
            s[k] = clampf(1.0 - 7.0 * self.re[k * 7 + k], 0.0, 1.0);
        }
        s
    }

    public fn copy(&self) -> Density7 {
        let mut re = [0.0; 49];
        let mut im = [0.0; 49];
        for x in 0..49 {
            re[x] = self.re[x];
            im[x] = self.im[x];
        }
        Density7 { re: re, im: im }
    }

    public fn multiply(&self, other: &Density7) -> Density7 {
        let mut re = [0.0; 49];
        let mut im = [0.0; 49];
        for i in 0..7 {
            for j in 0..7 {
                let mut sr = 0.0;
                let mut si = 0.0;
                for k in 0..7 {
                    let ar = self.re[i * 7 + k];
                    let ai = self.im[i * 7 + k];
                    let br = other.re[k * 7 + j];
                    let bi = other.im[k * 7 + j];
                    sr = sr + (ar * br - ai * bi);
                    si = si + (ar * bi + ai * br);
                }
                re[i * 7 + j] = sr;
                im[i * 7 + j] = si;
            }
        }
        Density7 { re: re, im: im }
    }
}

fn loop_with_impure_call(n: Int) -> Float {
    let mut xs = [0.0; 8];
    let mut acc = 0.0;
    for i in 0..n {
        acc = acc + impure_helper(xs[i]);
    }
    acc
}

fn driver(iters: Int) -> Float {
    let mut params = [0.0; 49];
    let mut rng_state = 42;
    let mut acc = 0.0;
    let mut step = 0;
    while step < iters {
        for x in 0..49 {
            rng_state = (rng_state * 1103515245 + 12345) % 2147483648;
            params[x] = (rng_state.to_f64() / 2147483648.0) * 2.0 - 1.0;
        }
        let d = Density7.from_cholesky(&params);
        let c = d.copy();
        let prod = d.multiply(&c);
        let s = prod.sigma();
        for k in 0..7 {
            acc = acc + s[k];
        }
        step = step + 1;
    }
    acc
}
"#;

#[test]
fn softplus_compiles_whole_function_with_exp_ln_and_exact_metered_parity() {
    let module = Arc::new(compile_source(UHM_DENSITY7_SRC));
    let sp_id = find_fn(&module, "softplus");

    // 1. Whole-function verification succeeds for softplus (uses ExpF64 + LogF64).
    let region = verify_scalar_region(&module, sp_id, &module.typed_facts)
        .expect("softplus must verify for native baseline JIT");
    assert!(!region.has_calls);

    // 2. Bit-exact parity across edge values in BOTH unmetered and metered modes.
    for metered in [false, true] {
        let img_t0 = InterpreterImage::from_linked(module.clone()).expect("img t0");
        let img_jit = InterpreterImage::from_linked(module.clone()).expect("img jit");
        let mut cfg_t0 = InterpreterConfig::default();
        cfg_t0.jit_policy = JitPolicy::Disabled;
        cfg_t0.timeout_ms = 0;
        if metered {
            cfg_t0.max_instructions = 100_000;
        }
        let mut cfg_jit = cfg_t0.clone();
        cfg_jit.jit_policy = JitPolicy::AllowNative;

        let mut vm_t0 = img_t0.instantiate(cfg_t0).expect("vm t0");
        let mut vm_jit = img_jit.instantiate(cfg_jit).expect("vm jit");

        for x in [
            -50.0f64,
            -1.0,
            0.0,
            0.5,
            19.99,
            20.0,
            20.01,
            100.0,
            f64::NEG_INFINITY,
            f64::INFINITY,
            f64::NAN,
        ] {
            let v0 = vm_t0
                .execute_function_with_args(sp_id, &[Value::from_f64(x)])
                .expect("tier0 softplus");
            let vj = vm_jit
                .execute_function_with_args(sp_id, &[Value::from_f64(x)])
                .expect("jit softplus");
            if x.is_nan() {
                assert!(vj.as_f64().is_nan(), "NaN mismatch (metered={metered})");
            } else {
                assert_eq!(
                    vj.as_f64().to_bits(),
                    v0.as_f64().to_bits(),
                    "softplus({x}) bit mismatch (metered={metered}): jit={} t0={}",
                    vj.as_f64(),
                    v0.as_f64()
                );
            }
        }
        if metered {
            assert_eq!(
                vm_jit.state.global_instruction_count,
                vm_t0.state.global_instruction_count,
                "metered softplus instruction count must match Tier-0 exactly"
            );
        }
        #[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
        {
            let exits = vm_jit.state.baseline_jit().expect("jit").live_frame_exits();
            assert!(
                exits.returned >= 10,
                "expected native softplus returns (metered={metered}), got {exits:?}"
            );
            assert_eq!(
                exits.deoptimized, 0,
                "expected zero deopts in softplus (metered={metered}), got {exits:?}"
            );
        }
    }
}

#[test]
fn density7_osr_admits_all_five_from_cholesky_loops_sigma_copy_multiply_and_zero_leaks() {
    let module = Arc::new(compile_source(UHM_DENSITY7_SRC));
    let fc_id = find_fn(&module, "from_cholesky");
    let sigma_id = find_fn(&module, "sigma");
    let copy_id = find_fn(&module, "copy");
    let mul_id = find_fn(&module, "multiply");
    let sp_id = find_fn(&module, "softplus");
    let clamp_id = find_fn(&module, "clampf");
    let driver_id = find_fn(&module, "driver");

    // Verify all OSR loops statically with mock native resolutions for pure callees.
    let resolve_pure = |cid: FunctionId| -> CalleeResolution {
        if cid == sp_id || cid == clamp_id {
            let desc = module.get_function(cid).unwrap();
            return CalleeResolution::Native(VerifiedNativeCall {
                entry_ptr: 0x1000,
                fast_entry_ptr: None,
                callee_func_id: cid,
                callee_is_bridged_tagged: false,
                callee_is_bridged_ref_owner: false,
                callee_reg_count: desc.register_count,
                callee_return_kind: verum_vbc::jit::verify::ScalarSlotKind::Float,
                callee_has_backedge: false,
                callee_max_segment_steps: 16,
                callee_view_params: [None; verum_vbc::jit::verify::MAX_JIT_VIEWS],
                callee_view_count: 0,
            });
        }
        CalleeResolution::Unavailable
    };

    let fc_loops =
        verify_osr_loop_regions_with_callees(&module, fc_id, &module.typed_facts, &mut |cid| {
            resolve_pure(cid)
        });
    assert_eq!(
        fc_loops.len(),
        5,
        "from_cholesky must verify ALL 5 OSR loops (including Loop 1 calling softplus), got {}",
        fc_loops.len()
    );

    let sigma_loops = verify_osr_loop_regions_with_callees(
        &module,
        sigma_id,
        &module.typed_facts,
        &mut |cid| resolve_pure(cid),
    );
    assert_eq!(
        sigma_loops.len(),
        1,
        "sigma must verify 1 OSR loop (RecordView GetF + native clampf), got {}",
        sigma_loops.len()
    );

    let copy_loops = verify_osr_loop_regions_with_callees(
        &module,
        copy_id,
        &module.typed_facts,
        &mut |cid| resolve_pure(cid),
    );
    assert_eq!(
        copy_loops.len(),
        1,
        "copy must verify 1 OSR loop (RecordView GetF self.re/self.im), got {}",
        copy_loops.len()
    );

    let mul_loops = verify_osr_loop_regions_with_callees(
        &module,
        mul_id,
        &module.typed_facts,
        &mut |cid| resolve_pure(cid),
    );
    assert_eq!(
        mul_loops.len(),
        1,
        "multiply must verify 1 OSR loop (8 views: self, other, re, im + 4 derived fields), got {}",
        mul_loops.len()
    );

    // End-to-end live execution parity (Tier-0 vs Baseline JIT) + zero-leak census.
    let img_t0 = InterpreterImage::from_linked(module.clone()).expect("img t0");
    let img_jit = InterpreterImage::from_linked(module.clone()).expect("img jit");

    let mut cfg_t0 = InterpreterConfig::default();
    cfg_t0.jit_policy = JitPolicy::Disabled;
    cfg_t0.timeout_ms = 0;
    let mut cfg_jit = InterpreterConfig::default();
    cfg_jit.jit_policy = JitPolicy::AllowNative;
    cfg_jit.timeout_ms = 0;

    let mut vm_t0 = img_t0.instantiate(cfg_t0).expect("vm t0");
    let mut vm_jit = img_jit.instantiate(cfg_jit).expect("vm jit");

    let res_t0 = vm_t0
        .execute_function_with_args(driver_id, &[Value::from_i64(25)])
        .expect("tier0 driver");
    let res_jit = vm_jit
        .execute_function_with_args(driver_id, &[Value::from_i64(25)])
        .expect("jit driver");
    assert_eq!(
        res_jit.as_f64().to_bits(),
        res_t0.as_f64().to_bits(),
        "driver bit-exact parity failed: jit={} t0={}",
        res_jit.as_f64(),
        res_t0.as_f64()
    );

    #[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
    {
        let exits = vm_jit.state.baseline_jit().expect("jit").live_frame_exits();
        assert!(
            exits.returned >= 25 * 8,
            "expected all OSR loops (from_cholesky x5, copy x1, multiply x1, sigma x1, rng x1) to execute natively, got {exits:?}"
        );
        #[cfg(feature = "dispatch_samples")]
        let osr_diag = format!(
            "{:?}",
            vm_jit
                .state
                .baseline_jit()
                .expect("jit")
                .osr_samples()
                .rows()
                .map(|r| (
                    module
                        .get_function(r.function_id)
                        .and_then(|f| module.get_string(f.name))
                        .unwrap_or("?"),
                    r.entry_pc,
                    r.exit_pc,
                    r.exits
                ))
                .collect::<Vec<_>>()
        );
        #[cfg(not(feature = "dispatch_samples"))]
        let osr_diag = String::new();
        assert_eq!(
            exits.deoptimized, 0,
            "expected zero unexpected OSR deopts, got {exits:?}; osr={osr_diag}"
        );
    }

    // Repeated calls without resetting VM must never retain more heap storage
    // than Tier-0 (native whole-function `from_cholesky`/`sigma` deterministically
    // reclaims private `[Float; 49]` temporaries via `jit_rt_drop_scalar_list`,
    // so JIT object count is strictly <= Tier-0) and must leave zero CBGR leaks.
    let t0_live_25 = vm_t0.state.heap.object_count();
    let jit_live_25 = vm_jit.state.heap.object_count();
    assert!(
        jit_live_25 <= t0_live_25,
        "JIT heap object count must not exceed Tier-0 after 25 iters: jit={jit_live_25} t0={t0_live_25}"
    );
    assert_eq!(vm_jit.state.cbgr_allocations.len(), 0);
    let res_t0_2 = vm_t0
        .execute_function_with_args(driver_id, &[Value::from_i64(25)])
        .expect("tier0 driver repeat");
    let res_jit_2 = vm_jit
        .execute_function_with_args(driver_id, &[Value::from_i64(25)])
        .expect("jit driver repeat");
    assert_eq!(res_jit_2.as_f64().to_bits(), res_t0_2.as_f64().to_bits());
    assert!(
        vm_jit.state.heap.object_count() <= vm_t0.state.heap.object_count(),
        "repeated OSR executions must not retain more heap objects than Tier-0: jit={} t0={}",
        vm_jit.state.heap.object_count(),
        vm_t0.state.heap.object_count(),
    );
    assert_eq!(vm_jit.state.cbgr_allocations.len(), 0);
}

#[test]
fn osr_negative_controls_reject_impure_callee_and_preserve_metered_exactness() {
    let module = Arc::new(compile_source(UHM_DENSITY7_SRC));
    let impure_loop_id = find_fn(&module, "loop_with_impure_call");
    let driver_id = find_fn(&module, "driver");

    // 1. OSR loop calling an allocating function must fail closed even via JitCache.
    let mut cache = JitCache::new(&module, module.functions.len());
    assert!(cache.get_or_compile(&module, impure_loop_id).is_none());
    let desc = module.get_function(impure_loop_id).unwrap();
    let start = desc.bytecode_offset as usize;
    let end = start + desc.bytecode_length as usize;
    let mut offset = 0usize;
    while offset < end - start {
        let pc = offset as u32;
        let _ = verum_vbc::bytecode::decode_instruction(&module.bytecode[start..end], &mut offset)
            .unwrap();
        assert!(
            cache.get_or_compile_osr_loop(&module, impure_loop_id, pc).is_none(),
            "OSR loop calling allocating helper must fail closed at pc={pc}"
        );
    }

    // 2. Metered driver execution matches Tier-0 global_instruction_count exactly.
    let img_t0 = InterpreterImage::from_linked(module.clone()).expect("img t0");
    let img_jit = InterpreterImage::from_linked(module.clone()).expect("img jit");
    let mut cfg_t0 = InterpreterConfig::default();
    cfg_t0.jit_policy = JitPolicy::Disabled;
    cfg_t0.timeout_ms = 0;
    cfg_t0.max_instructions = 5_000_000;
    let mut cfg_jit = cfg_t0.clone();
    cfg_jit.jit_policy = JitPolicy::AllowNative;

    let mut vm_t0 = img_t0.instantiate(cfg_t0).expect("vm t0");
    let mut vm_jit = img_jit.instantiate(cfg_jit).expect("vm jit");

    let r0 = vm_t0
        .execute_function_with_args(driver_id, &[Value::from_i64(4)])
        .expect("metered t0");
    let rj = vm_jit
        .execute_function_with_args(driver_id, &[Value::from_i64(4)])
        .expect("metered jit");
    assert_eq!(rj.as_f64().to_bits(), r0.as_f64().to_bits());
    assert_eq!(
        vm_jit.state.global_instruction_count,
        vm_t0.state.global_instruction_count,
        "metered OSR + native softplus instruction count must match Tier-0 exactly"
    );
}
