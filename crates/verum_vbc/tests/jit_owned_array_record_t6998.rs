//! Wave 5C-3B verification suite (T6998): whole-function native baseline JIT
//! lowering for frame-local owned scalar arrays (`NewList`, inline fast-path
//! `ListPush` + `jit_rt_list_push_grow`, `CloneTyped([Scalar; N])`,
//! `DropTyped([Scalar; N])`) and concrete owned records (`New`, `SetF`),
//! including `Locals` return-handoff bounded-heap reclamation across loops on
//! AArch64 and x86_64 (SysV AMD64 & Microsoft Win64).
#![cfg(feature = "codegen")]

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use verum_fast_parser::Parser;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::interpreter::{InterpreterConfig, InterpreterError, InterpreterImage};
use verum_vbc::jit::aarch64::emit_aarch64;
use verum_vbc::jit::verify::{
    CalleeResolution, ViewKind, verify_scalar_region_with_callees,
};
use verum_vbc::jit::x86_64::emit_region_for_abi;
use verum_vbc::jit::{JitPolicy, X86CallingConv, host_supports_native_jit};
use verum_vbc::module::{FunctionId, VbcModule};
use verum_vbc::serialize::serialize_interpreter_cache;
use verum_vbc::typed_facts::TypedExecutionFacts;
use verum_vbc::value::Value;

fn compile(owner: &str, source: &str) -> Result<VbcModule, String> {
    let ast = Parser::new(source)
        .parse_module()
        .map_err(|e| format!("{e:?}"))?;
    VbcCodegen::with_config(CodegenConfig::new(owner))
        .compile_module(&ast)
        .map_err(|e| format!("{e:?}"))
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
        .unwrap_or_else(|| panic!("function {suffix} not found"))
        .id
}

const UHM_KERNEL_SOURCE: &str = r#"
module uhm_test;

type Density7 is {
    re: [Float; 49],
    im: [Float; 49],
};

fn clamp_f64(x: Float, lo: Float, hi: Float) -> Float {
    if x < lo {
        lo
    } else if x > hi {
        hi
    } else {
        x
    }
}

fn soft_pos(x: Float) -> Float {
    let y = 1.0 + x * 0.25;
    if y < 0.05 { 0.05 } else { y * y }
}

implement Density7 {
    fn from_cholesky(params: &[Float; 49]) -> Density7 {
        let mut l_re = [0.0; 49];
        let mut l_im = [0.0; 49];
        for i in 0..7 {
            l_re[i * 7 + i] = soft_pos(params[i]);
        }
        let mut idx = 7;
        for i in 1..7 {
            for j in 0..i {
                l_re[i * 7 + j] = params[idx];
                l_im[i * 7 + j] = params[idx + 21];
                idx = idx + 1;
            }
        }
        let mut rho_re = [0.0; 49];
        let mut rho_im = [0.0; 49];
        for i in 0..7 {
            for j in 0..7 {
                let mut sr = 0.0;
                let mut si = 0.0;
                for k in 0..7 {
                    let ar = l_re[i * 7 + k];
                    let ai = l_im[i * 7 + k];
                    let br = l_re[j * 7 + k];
                    let bi = l_im[j * 7 + k];
                    sr = sr + ar * br + ai * bi;
                    si = si + ai * br - ar * bi;
                }
                rho_re[i * 7 + j] = sr;
                rho_im[i * 7 + j] = si;
            }
        }
        let mut tr = 0.0;
        for i in 0..7 {
            tr = tr + rho_re[i * 7 + i];
        }
        let inv = 1.0 / tr;
        for k in 0..49 {
            rho_re[k] = rho_re[k] * inv;
            rho_im[k] = rho_im[k] * inv;
        }
        Density7 { re: rho_re, im: rho_im }
    }

    fn sigma(&self) -> [Float; 7] {
        let mut s = [0.0; 7];
        for i in 0..7 {
            s[i] = clamp_f64(1.0 - 7.0 * self.re[i * 7 + i], 0.0, 1.0);
        }
        s
    }
}

public fn run_uhm_kernel(n: Int) -> Float {
    let mut params = [0.0; 49];
    let mut acc = 0.0;
    let mut step = 0;
    while step < n {
        let s = (step % 17) as Float;
        for k in 0..49 {
            params[k] = ((k as Float) * 0.031 + s * 0.07) - 0.5;
        }
        let rho = Density7.from_cholesky(&params);
        let sig = rho.sigma();
        for i in 0..7 {
            acc = acc + sig[i];
        }
        step = step + 1;
    }
    acc
}
"#;

#[test]
fn uhm_sigma_and_from_cholesky_verify_emit_cross_arch_and_run_natively_with_zero_leaks() {
    let mut module = compile("uhm_test", UHM_KERNEL_SOURCE).expect("compile uhm kernel");
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);

    let clamp_id = find_fn(&module, "clamp_f64");
    let soft_id = find_fn(&module, "soft_pos");
    let sigma_id = find_fn(&module, "Density7.sigma");
    let chol_id = find_fn(&module, "Density7.from_cholesky");
    let driver_id = find_fn(&module, "run_uhm_kernel");

    // 1. Verify BOTH `Density7.sigma` and `Density7.from_cholesky` compile as
    //    whole-function native JIT regions with `ViewKind::LocalOwned` slots.
    let resolve = |cid: FunctionId| {
        if cid == clamp_id || cid == soft_id {
            let desc = module.get_function(cid).unwrap();
            CalleeResolution::Native(verum_vbc::jit::verify::VerifiedNativeCall {
                entry_ptr: 0x1000,
                fast_entry_ptr: None,
                callee_func_id: cid,
                callee_is_bridged_tagged: false,
                callee_reg_count: desc.register_count,
                callee_return_kind: verum_vbc::jit::verify::ScalarSlotKind::Float,
                callee_has_backedge: false,
                callee_max_segment_steps: 16,
                callee_view_params: [None; verum_vbc::jit::verify::MAX_JIT_VIEWS],
                callee_view_count: 0,
            })
        } else {
            CalleeResolution::Unavailable
        }
    };
    let sigma_region = verify_scalar_region_with_callees(
        &module,
        sigma_id,
        &module.typed_facts,
        false,
        &mut |cid| resolve(cid),
    )
    .expect("Density7.sigma must verify as whole-function native JIT region");
    assert!(sigma_region.returns_tagged_value);
    assert!(sigma_region.has_runtime_ops);
    assert!(
        sigma_region
            .view_params
            .iter()
            .any(|vp| matches!(vp.kind, ViewKind::LocalOwned { .. })),
        "Density7.sigma must allocate a LocalOwned view"
    );

    let chol_region = verify_scalar_region_with_callees(
        &module,
        chol_id,
        &module.typed_facts,
        false,
        &mut |cid| resolve(cid),
    )
    .expect("Density7.from_cholesky must verify as whole-function native JIT region");
    assert!(chol_region.returns_tagged_value);
    assert!(chol_region.has_runtime_ops);
    let local_views = chol_region
        .view_params
        .iter()
        .filter(|vp| matches!(vp.kind, ViewKind::LocalOwned { .. }))
        .count();
    assert_eq!(
        local_views, 4,
        "Density7.from_cholesky must allocate 4 LocalOwned views (l_re, l_im, rho_re, rho_im)"
    );

    // 2. Cross-architecture codegen check (AArch64 + x86_64 SysV & Win64, unmetered).
    for (name, region) in [
        ("Density7.sigma", &sigma_region),
        ("Density7.from_cholesky", &chol_region),
    ] {
        let arm = emit_aarch64(region)
            .unwrap_or_else(|e| panic!("emit AArch64 {name} failed: {e:?}"));
        assert!(!arm.code.is_empty());
        let sysv = emit_region_for_abi(region, false, X86CallingConv::SysV);
        assert!(!sysv.code.is_empty());
        let win64 = emit_region_for_abi(region, false, X86CallingConv::Win64);
        assert!(!win64.code.is_empty());
    }

    if !host_supports_native_jit() {
        return;
    }

    // 3. Live VEX1 execution parity (Tier-0 vs JIT unmetered vs JIT metered)
    //    plus bounded-heap zero-leak verification across 256 iterations!
    let bytes = serialize_interpreter_cache(&mut module).expect("serialize VEX1");
    let make_vm = |policy: JitPolicy, max_ins: u64| {
        let mut img = InterpreterImage::decode_cache(&bytes).expect("decode VEX1");
        img.prepare_dispatch();
        let mut cfg = InterpreterConfig::default();
        cfg.jit_policy = policy;
        cfg.max_instructions = max_ins;
        cfg.timeout_ms = 0;
        img.instantiate(cfg).expect("instantiate VM")
    };

    let mut t0 = make_vm(JitPolicy::Disabled, 0);
    let mut jit = make_vm(JitPolicy::AllowNative, 0);
    let mut jit_metered = make_vm(JitPolicy::AllowNative, 5_000_000);

    let n_small = 32i64;
    let v_t0 = t0
        .execute_function_with_args(driver_id, &[Value::from_i64(n_small)])
        .expect("tier0 run_uhm_kernel")
        .as_f64();
    let v_jit = jit
        .execute_function_with_args(driver_id, &[Value::from_i64(n_small)])
        .expect("jit run_uhm_kernel")
        .as_f64();
    let v_met = jit_metered
        .execute_function_with_args(driver_id, &[Value::from_i64(n_small)])
        .expect("metered jit run_uhm_kernel")
        .as_f64();
    assert_eq!(
        v_jit.to_bits(),
        v_t0.to_bits(),
        "unmetered JIT must match Tier-0 bit-for-bit: jit={v_jit} t0={v_t0}"
    );
    assert_eq!(
        v_met.to_bits(),
        v_t0.to_bits(),
        "metered JIT must match Tier-0 bit-for-bit: met={v_met} t0={v_t0}"
    );

    let cache = jit.state.baseline_jit().expect("jit cache");
    assert!(
        cache.live_frame_exits().returned >= (n_small as u64) * 2,
        "expected both Density7.from_cholesky and Density7.sigma to execute natively every iteration, got {:?}",
        cache.live_frame_exits()
    );
    assert!(
        cache.runtime_bridge_stats().relocations >= (n_small as u64) * 8,
        "expected 2 slab grows per 49-element LocalOwned array (8/iter), got {:?}",
        cache.runtime_bridge_stats()
    );
    assert_eq!(cache.runtime_bridge_stats().errors, 0);

    // Bounded heap check: 32 iterations vs 256 iterations on fresh VMs must keep
    // object count flat (zero linear leak in either internal local drops or
    // returned record/array caller handoffs!).
    let mut jit_big = make_vm(JitPolicy::AllowNative, 0);
    let v_big_jit = jit_big
        .execute_function_with_args(driver_id, &[Value::from_i64(256)])
        .expect("jit 256 iters")
        .as_f64();
    let mut t0_big = make_vm(JitPolicy::Disabled, 0);
    let v_big_t0 = t0_big
        .execute_function_with_args(driver_id, &[Value::from_i64(256)])
        .expect("tier0 256 iters")
        .as_f64();
    assert_eq!(v_big_jit.to_bits(), v_big_t0.to_bits());
    assert!(
        jit_big.state.heap.object_count() <= jit.state.heap.object_count() + 8,
        "heap must stay bounded across 8x more iterations: 32-iter objs={}, 256-iter objs={}, t0-256 objs={}",
        jit.state.heap.object_count(),
        jit_big.state.heap.object_count(),
        t0_big.state.heap.object_count(),
    );

    // Repeated calls without VM reset must not grow heap or CBGR tables.
    let base_objs = jit.state.heap.object_count();
    let base_bytes = jit.state.heap.allocated();
    for iter in 0..4 {
        let out = jit
            .execute_function_with_args(driver_id, &[Value::from_i64(n_small)])
            .expect("repeat jit")
            .as_f64();
        assert_eq!(out.to_bits(), v_t0.to_bits());
        assert_eq!(
            (jit.state.heap.object_count(), jit.state.heap.allocated()),
            (base_objs, base_bytes),
            "iter={iter}: repeated whole-function native execution leaked heap storage"
        );
        assert_eq!(jit.state.cbgr_allocations.len(), 0);
    }
}

#[test]
fn owned_int_array_wide_int_nan_and_negative_controls_match_tier0() {
    let source = r#"
module owned_neg;

type PairArr is {
    vals: [Int; 24],
    scale: Float,
};

fn build_int_pair(base: Int, scale: Float) -> PairArr {
    let mut xs = [0; 24];
    let mut i = 0;
    while i < 24 {
        xs[i] = base + i * 7;
        i = i + 1;
    }
    PairArr { vals: xs, scale: scale }
}

fn build_nan_array(x: Float) -> [Float; 20] {
    let mut fs = [x; 20];
    fs[19] = 3.5;
    fs
}

public fn exercise_pair(base: Int, scale: Float) -> Int {
    let p = build_int_pair(base, scale);
    let mut sum = 0;
    let mut i = 0;
    while i < 24 {
        sum = sum + p.vals[i];
        i = i + 1;
    }
    sum
}

public fn exercise_nan(x: Float) -> Float {
    let a = build_nan_array(x);
    a[19]
}
"#;

    let mut module = compile("owned_neg", source).expect("compile owned_neg");
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);

    let pair_fn = find_fn(&module, "build_int_pair");
    let nan_fn = find_fn(&module, "build_nan_array");
    let ex_pair = find_fn(&module, "exercise_pair");
    let ex_nan = find_fn(&module, "exercise_nan");

    // 1. Verify `[Int; 24]` local-elem inference restart (`Float -> Int`) and
    //    `[Float; 20]` return both verify and emit across ARM64 + x86_64 SysV/Win64.
    let pair_region = verify_scalar_region_with_callees(
        &module,
        pair_fn,
        &module.typed_facts,
        false,
        &mut |_| CalleeResolution::Unavailable,
    )
    .expect("build_int_pair must infer LocalOwned Int element kind");
    assert!(pair_region.view_params.iter().any(|vp| {
        matches!(
            vp.kind,
            ViewKind::LocalOwned {
                elem: verum_vbc::jit::verify::ArrayElemKind::Int
            }
        )
    }));
    let nan_region = verify_scalar_region_with_callees(
        &module,
        nan_fn,
        &module.typed_facts,
        false,
        &mut |_| CalleeResolution::Unavailable,
    )
    .expect("build_nan_array must verify");

    for region in [&pair_region, &nan_region] {
        assert!(!emit_aarch64(region).unwrap().code.is_empty());
        assert!(!emit_region_for_abi(region, false, X86CallingConv::SysV).code.is_empty());
        assert!(!emit_region_for_abi(region, false, X86CallingConv::Win64).code.is_empty());
    }

    if !host_supports_native_jit() {
        return;
    }

    let bytes = serialize_interpreter_cache(&mut module).expect("serialize VEX1");
    let make_vm = |policy: JitPolicy| {
        let mut img = InterpreterImage::decode_cache(&bytes).expect("decode VEX1");
        img.prepare_dispatch();
        let mut cfg = InterpreterConfig::default();
        cfg.jit_policy = policy;
        cfg.max_instructions = 0;
        cfg.timeout_ms = 0;
        img.instantiate(cfg).expect("instantiate VM")
    };

    // 2. Wide >48-bit Int (forces boxed integer slow-path in ListPush/SetE) & NaN push parity.
    let wide_base = 1i64 << 52;
    let mut t0 = make_vm(JitPolicy::Disabled);
    let mut jit = make_vm(JitPolicy::AllowNative);
    let p_t0 = t0
        .execute_function_with_args(
            ex_pair,
            &[Value::try_from_i64(wide_base).unwrap(), Value::from_f64(2.5)],
        )
        .expect("tier0 wide pair")
        .try_as_i64()
        .unwrap();
    let p_jit = jit
        .execute_function_with_args(
            ex_pair,
            &[Value::try_from_i64(wide_base).unwrap(), Value::from_f64(2.5)],
        )
        .expect("jit wide pair")
        .try_as_i64()
        .unwrap();
    assert_eq!(p_jit, p_t0, "wide boxed Int local array must match Tier-0");

    let n_t0 = t0
        .execute_function_with_args(ex_nan, &[Value::from_f64(f64::NAN)])
        .expect("tier0 nan array")
        .as_f64();
    let n_jit = jit
        .execute_function_with_args(ex_nan, &[Value::from_f64(f64::NAN)])
        .expect("jit nan array")
        .as_f64();
    assert_eq!(n_jit.to_bits(), n_t0.to_bits(), "NaN push slow-path must match Tier-0");

    // 3. Negative control: tight `max_allocation_bytes` rejects `CloneTyped([Int; 24])`
    //    via Tier-0 fallback with identical error message.
    let run_copy_limit = |policy: JitPolicy| {
        let mut vm = make_vm(policy);
        vm.state.config.typed_copy_limits.max_allocation_bytes = 64;
        vm.execute_function_with_args(ex_pair, &[Value::from_i64(5), Value::from_f64(1.0)])
            .expect_err("expected copy allocation limit error")
    };
    let e_t0 = run_copy_limit(JitPolicy::Disabled);
    let e_jit = run_copy_limit(JitPolicy::AllowNative);
    assert_eq!(format!("{e_jit}"), format!("{e_t0}"));

    // 4. Negative control: `cancel_flag = true` aborts cleanly via pre-effect guard.
    let mut vm_cancel = make_vm(JitPolicy::AllowNative);
    let flag = Arc::new(AtomicBool::new(true));
    vm_cancel.state.config.cancel_flag = Some(flag.clone());
    let cancel_err = vm_cancel
        .execute_function_with_args(ex_pair, &[Value::from_i64(1), Value::from_f64(1.0)])
        .expect_err("expected cancellation error");
    assert!(
        matches!(cancel_err, InterpreterError::InstructionLimitExceeded { .. }),
        "unexpected cancel error: {cancel_err:?}"
    );
    assert!(flag.load(Ordering::Relaxed));

    // 5. Negative control: `typed_copy_limits.max_work = 0` rejects `CloneTyped`/`DropTyped`
    //    via Tier-0 fallback with exact parity.
    let run_zero_work = |policy: JitPolicy| {
        let mut vm = make_vm(policy);
        vm.state.config.typed_copy_limits.max_work = 0;
        vm.execute_function_with_args(ex_pair, &[Value::from_i64(1), Value::from_f64(1.0)])
            .expect_err("expected zero-work budget error")
    };
    let z_t0 = run_zero_work(JitPolicy::Disabled);
    let z_jit = run_zero_work(JitPolicy::AllowNative);
    assert_eq!(format!("{z_jit}"), format!("{z_t0}"));

    // 6. Negative control: tight metered `max_instructions` aborts deterministically
    //    with `InstructionLimitExceeded` matching Tier-0.
    let run_budget_stop = |policy: JitPolicy| {
        let mut img = InterpreterImage::decode_cache(&bytes).expect("decode VEX1");
        img.prepare_dispatch();
        let mut cfg = InterpreterConfig::default();
        cfg.jit_policy = policy;
        cfg.max_instructions = 40;
        cfg.timeout_ms = 0;
        let mut vm = img.instantiate(cfg).expect("instantiate VM");
        vm.execute_function_with_args(ex_pair, &[Value::from_i64(1), Value::from_f64(1.0)])
            .expect_err("expected instruction limit error")
    };
    let m_t0 = run_budget_stop(JitPolicy::Disabled);
    let m_jit = run_budget_stop(JitPolicy::AllowNative);
    assert!(matches!(m_t0, InterpreterError::InstructionLimitExceeded { .. }));
    assert!(matches!(m_jit, InterpreterError::InstructionLimitExceeded { .. }));
}
