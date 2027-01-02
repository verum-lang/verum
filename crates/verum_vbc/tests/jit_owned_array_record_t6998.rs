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
                callee_is_bridged_ref_owner: false,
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
    assert_eq!(
        cache.runtime_bridge_stats().relocations,
        0,
        "statically sized [0.0; 49] arrays must pre-allocate capacity_hint=49 with zero slab grows, got {:?}",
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

    // 2b. Unhinted (`capacity_hint = 0`) LocalOwned array exercises `jit_rt_list_push_grow`
    //     + pinned-view reload (`16 -> 32 -> 64`, 2 slab relocations) with zero leaks.
    {
        use verum_vbc::bytecode::encode_instructions_with_fixup;
        use verum_vbc::instruction::{BinaryIntOp, CompareOp, Instruction as I, Reg, UnaryIntOp};
        use verum_vbc::module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule};
        use verum_vbc::types::{TypeId, TypeRef};

        let mut grow_mod = VbcModule::new("unhinted_grow".into());
        let mut f = FunctionDescriptor::new(grow_mod.intern_string("grow_sum"));
        f.id = FunctionId(0);
        f.register_count = 8;
        f.return_type = TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::INT)),
            length: 1,
        };
        f.params.push(ParamDescriptor {
            name: grow_mod.intern_string("n"),
            type_ref: TypeRef::Concrete(TypeId::INT),
            ..Default::default()
        });
        // r0 = n, r1 = temp list (capacity_hint=0 -> grows 16->32->64), r2 = i,
        // r3 = cond, r4 = val, r5 = sum, r6 = elem, r7 = returned [Int; 1]
        let instrs = [
            I::NewList { dst: Reg(1), capacity_hint: 0 },
            I::LoadI { dst: Reg(2), value: 0 },
            I::CmpI { op: CompareOp::Lt, dst: Reg(3), a: Reg(2), b: Reg(0) },
            I::JmpNot { cond: Reg(3), offset: 6 },
            I::LoadI { dst: Reg(4), value: 3 },
            I::BinaryI { op: BinaryIntOp::Mul, dst: Reg(4), a: Reg(2), b: Reg(4) },
            I::ListPush { list: Reg(1), val: Reg(4) },
            I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(2), src: Reg(2) },
            I::Jmp { offset: -6 },
            I::LoadI { dst: Reg(5), value: 0 },
            I::LoadI { dst: Reg(2), value: 0 },
            I::CmpI { op: CompareOp::Lt, dst: Reg(3), a: Reg(2), b: Reg(0) },
            I::JmpNot { cond: Reg(3), offset: 5 },
            I::GetE { dst: Reg(6), arr: Reg(1), idx: Reg(2) },
            I::BinaryI { op: BinaryIntOp::Add, dst: Reg(5), a: Reg(5), b: Reg(6) },
            I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(2), src: Reg(2) },
            I::Jmp { offset: -5 },
            I::DropTyped {
                src: Reg(1),
                type_ref: TypeRef::Array {
                    element: Box::new(TypeRef::Concrete(TypeId::INT)),
                    length: 49,
                },
            },
            I::NewList { dst: Reg(7), capacity_hint: 1 },
            I::ListPush { list: Reg(7), val: Reg(5) },
            I::Ret { value: Reg(7) },
        ];
        f.bytecode_offset = 0;
        f.bytecode_length = encode_instructions_with_fixup(&instrs, &mut grow_mod.bytecode) as u32;
        grow_mod.add_function(f);

        // FunctionId(1): caller `driver(n) -> Int` calling `grow_sum(n)` and reading slot 0.
        let mut drv = FunctionDescriptor::new(grow_mod.intern_string("driver"));
        drv.id = FunctionId(1);
        drv.register_count = 4;
        drv.return_type = TypeRef::Concrete(TypeId::INT);
        drv.params.push(ParamDescriptor {
            name: grow_mod.intern_string("n"),
            type_ref: TypeRef::Concrete(TypeId::INT),
            ..Default::default()
        });
        let drv_instrs = [
            I::Call {
                dst: Reg(1),
                func_id: 0,
                args: verum_vbc::instruction::RegRange::new(Reg(0), 1),
            },
            I::LoadI { dst: Reg(2), value: 0 },
            I::GetE { dst: Reg(3), arr: Reg(1), idx: Reg(2) },
            I::DropTyped {
                src: Reg(1),
                type_ref: TypeRef::Array {
                    element: Box::new(TypeRef::Concrete(TypeId::INT)),
                    length: 1,
                },
            },
            I::Ret { value: Reg(3) },
        ];
        drv.bytecode_offset = grow_mod.bytecode.len() as u32;
        drv.bytecode_length =
            encode_instructions_with_fixup(&drv_instrs, &mut grow_mod.bytecode) as u32;
        grow_mod.add_function(drv);
        grow_mod.header.function_table_count = 2;
        grow_mod.typed_facts = TypedExecutionFacts::derive_for_module(&grow_mod);

        let grow_region = verify_scalar_region_with_callees(
            &grow_mod,
            FunctionId(0),
            &grow_mod.typed_facts,
            false,
            &mut |_| CalleeResolution::Unavailable,
        )
        .expect("grow_sum must verify");
        assert!(!emit_aarch64(&grow_region).unwrap().code.is_empty());
        assert!(!emit_region_for_abi(&grow_region, false, X86CallingConv::SysV).code.is_empty());
        assert!(!emit_region_for_abi(&grow_region, false, X86CallingConv::Win64).code.is_empty());

        let grow_bytes = serialize_interpreter_cache(&mut grow_mod).expect("serialize grow_sum");
        let make_grow_vm = |policy: JitPolicy| {
            let mut img = InterpreterImage::decode_cache(&grow_bytes).expect("decode grow_sum");
            img.prepare_dispatch();
            let mut cfg = InterpreterConfig::default();
            cfg.jit_policy = policy;
            cfg.max_instructions = 0;
            cfg.timeout_ms = 0;
            img.instantiate(cfg).expect("instantiate grow VM")
        };
        let mut g_t0 = make_grow_vm(JitPolicy::Disabled);
        let mut g_jit = make_grow_vm(JitPolicy::AllowNative);
        let expected = g_t0
            .execute_function_with_args(FunctionId(1), &[Value::from_i64(49)])
            .expect("t0 grow_sum")
            .try_as_i64()
            .unwrap();
        let actual = g_jit
            .execute_function_with_args(FunctionId(1), &[Value::from_i64(49)])
            .expect("jit grow_sum")
            .try_as_i64()
            .unwrap();
        assert_eq!(actual, expected, "unhinted ListPush grow + pinned-view reload parity");
        assert_eq!(
            g_jit.state.baseline_jit().unwrap().runtime_bridge_stats().relocations,
            2,
            "49 pushes from capacity_hint=0 (16->32->64) must exercise 2 slab relocations"
        );
        assert_eq!(
            g_jit.state.heap.object_count(),
            2,
            "temporary 49-element LocalOwned array must free cleanly on DropTyped (leaving only returned [Int; 1])"
        );
        assert!(
            g_jit.state.heap.object_count() <= g_t0.state.heap.object_count(),
            "native grow_sum must not leak beyond Tier-0: jit={} t0={}",
            g_jit.state.heap.object_count(),
            g_t0.state.heap.object_count()
        );
    }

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

#[test]
fn uhm_outer_loop_osr_runs_natively_with_cold_branch_zero_leaks_and_negative_controls() {
    let source = r#"
module uhm_outer_osr;

type Density7 is {
    re: [Float; 49],
    im: [Float; 49],
};

fn clampf(x: Float, lo: Float, hi: Float) -> Float {
    if x < lo { lo } else if x > hi { hi } else { x }
}

fn softplus_approx(x: Float) -> Float {
    let y = 1.0 + x * 0.25;
    if y < 0.05 { 0.05 } else { y * y }
}

implement Density7 {
    fn from_cholesky(params: &[Float; 49]) -> Density7 {
        let mut l_re = [0.0; 49];
        let mut l_im = [0.0; 49];
        for i in 0..7 {
            l_re[i * 7 + i] = softplus_approx(params[i]);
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
                g_re[i * 7 + j] = sr;
                g_im[i * 7 + j] = si;
            }
        }
        let mut tr = 0.0;
        for i in 0..7 {
            tr = tr + g_re[i * 7 + i];
        }
        let inv = 1.0 / tr;
        for x in 0..49 {
            g_re[x] = g_re[x] * inv;
            g_im[x] = g_im[x] * inv;
        }
        Density7 { re: g_re, im: g_im }
    }

    fn purity(&self) -> Float {
        let mut p = 0.0;
        for x in 0..49 {
            p = p + self.re[x] * self.re[x] + self.im[x] * self.im[x];
        }
        p
    }

    fn trace(&self) -> Float {
        let mut t = 0.0;
        for i in 0..7 {
            t = t + self.re[i * 7 + i];
        }
        t
    }

    fn is_hermitian(&self) -> Bool {
        for i in 0..7 {
            for j in 0..7 {
                if (self.re[i * 7 + j] - self.re[j * 7 + i]).abs() > 1e-9 {
                    return false;
                }
                if (self.im[i * 7 + j] + self.im[j * 7 + i]).abs() > 1e-9 {
                    return false;
                }
            }
        }
        true
    }

    fn sigma(&self) -> [Float; 7] {
        let mut s = [0.0; 7];
        for k in 0..7 {
            s[k] = clampf(1.0 - 7.0 * self.re[k * 7 + k], 0.0, 1.0);
        }
        s
    }

    fn copy(&self) -> Density7 {
        let mut re = [0.0; 49];
        let mut im = [0.0; 49];
        for x in 0..49 {
            re[x] = self.re[x];
            im[x] = self.im[x];
        }
        Density7 { re: re, im: im }
    }
}

public fn run_uhm_outer(n_states: Int, cold_cutoff: Int) -> Float {
    let mut rng_state = 20260710;
    let mut sum_p = 0.0;
    let mut sum_sig = 0.0;
    let mut fails = 0;

    for t in 0..n_states {
        let mut params = [0.0; 49];
        for x in 0..49 {
            rng_state = (1103515245 * rng_state + 12345) % 2147483648;
            params[x] = (rng_state as Float) / 2147483648.0 * 2.0 - 1.0;
        }
        let rho = Density7.from_cholesky(&params);
        let p = rho.purity();
        let s = rho.sigma();

        if (rho.trace() - 1.0).abs() > 1e-9 {
            fails = fails + 1;
        }
        if !rho.is_hermitian() {
            fails = fails + 1;
        }
        for k in 0..7 {
            if s[k] < -1e-12 || s[k] > 1.0 + 1e-12 {
                fails = fails + 1;
            }
        }

        if t < cold_cutoff {
            let cyc = rho.copy();
            sum_p = sum_p + cyc.purity() * 0.001;
        }

        sum_p = sum_p + p;
        for k in 0..7 {
            sum_sig = sum_sig + s[k];
        }
    }
    if fails != 0 {
        -1.0
    } else {
        sum_p + sum_sig
    }
}
"#;

    let mut module = compile("uhm_outer_osr", source).expect("compile uhm_outer_osr");
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
    let driver_id = find_fn(&module, "run_uhm_outer");

    // Cross-architecture verification: verify the outer OSR loop region and ensure
    // AArch64, x86-64 SysV, and x86-64 Win64 backends all emit machine code cleanly.
    {
        let clamp_id = find_fn(&module, "clampf");
        let soft_id = find_fn(&module, "softplus_approx");
        let resolve_clamp = |cid: FunctionId| {
            if cid == clamp_id || cid == soft_id {
                let desc = module.get_function(cid).unwrap();
                CalleeResolution::Native(verum_vbc::jit::verify::VerifiedNativeCall {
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
                })
            } else {
                CalleeResolution::Unavailable
            }
        };
        let mut callee_regions = verum_common::Map::new();
        for name in ["from_cholesky", "purity", "trace", "is_hermitian", "sigma"] {
            let cid = find_fn(&module, name);
            let reg = verify_scalar_region_with_callees(
                &module,
                cid,
                &module.typed_facts,
                false,
                &mut |sub| resolve_clamp(sub),
            )
            .unwrap_or_else(|e| panic!("expected callee {name} to verify natively: {e:?}"));
            callee_regions.insert(cid, reg);
        }
        let regions = verum_vbc::jit::verify::verify_osr_loop_regions_with_callees(
            &module,
            driver_id,
            &module.typed_facts,
            &mut |cid| {
                if let Some(reg) = callee_regions.get(&cid) {
                    let mut view_arr = [None; verum_vbc::jit::verify::MAX_JIT_VIEWS];
                    for (i, vp) in reg.view_params.iter().enumerate() {
                        if i < view_arr.len() {
                            view_arr[i] = Some(*vp);
                        }
                    }
                    let ret_kind = if reg.returns_tagged_value {
                        match module.functions[cid.0 as usize].return_type {
                            verum_vbc::types::TypeRef::Concrete(tid)
                                if tid.0 >= verum_vbc::types::TypeId::FIRST_USER =>
                            {
                                let fc = module
                                    .get_type(tid)
                                    .map(|td| td.fields.len() as u16)
                                    .unwrap_or(0);
                                verum_vbc::jit::verify::ScalarSlotKind::OwnedRecord {
                                    type_id: tid,
                                    field_count: fc,
                                }
                            }
                            _ => verum_vbc::jit::verify::ScalarSlotKind::ArrayView {
                                view_idx: 0,
                                param_idx: verum_vbc::jit::verify::LOCAL_OWNED_VIEW_PARAM,
                                source_field: None,
                                elem: verum_vbc::jit::verify::ArrayElemKind::Float,
                                writable: true,
                            },
                        }
                    } else {
                        match reg.return_rep {
                            verum_vbc::typed_facts::ValueRep::UnboxedF64 => {
                                verum_vbc::jit::verify::ScalarSlotKind::Float
                            }
                            verum_vbc::typed_facts::ValueRep::UnboxedBool => {
                                verum_vbc::jit::verify::ScalarSlotKind::Bool
                            }
                            _ => verum_vbc::jit::verify::ScalarSlotKind::Int,
                        }
                    };
                    return CalleeResolution::Native(verum_vbc::jit::verify::VerifiedNativeCall {
                        entry_ptr: 0x2000,
                        fast_entry_ptr: None,
                        callee_func_id: cid,
                        callee_is_bridged_tagged: false,
                        callee_is_bridged_ref_owner: true,
                        callee_reg_count: reg.frame_reg_count,
                        callee_return_kind: ret_kind,
                        callee_has_backedge: reg.has_backedge,
                        callee_max_segment_steps: 64,
                        callee_view_params: view_arr,
                        callee_view_count: reg.view_params.len() as u8,
                    });
                }
                CalleeResolution::Unavailable
            },
        );
        let outer = regions
            .iter()
            .find(|r| r.region.instructions.iter().any(|it| it.ref_call.is_some()))
            .expect("expected outer OSR loop with VerifiedRefCall sites");
        let a64 = emit_aarch64(&outer.region).expect("aarch64 emit for outer OSR loop");
        let sysv = emit_region_for_abi(&outer.region, false, X86CallingConv::SysV);
        let win64 = emit_region_for_abi(&outer.region, false, X86CallingConv::Win64);
        assert!(!a64.code.is_empty());
        assert!(!sysv.code.is_empty());
        assert!(!win64.code.is_empty());
    }

    if !host_supports_native_jit() {
        return;
    }

    let bytes = serialize_interpreter_cache(&mut module).expect("serialize VEX1");
    let make_vm = |policy: JitPolicy, max_insns: u64| {
        let mut img = InterpreterImage::decode_cache(&bytes).expect("decode VEX1");
        img.prepare_dispatch();
        let mut cfg = InterpreterConfig::default();
        cfg.jit_policy = policy;
        cfg.max_instructions = max_insns;
        cfg.timeout_ms = 0;
        img.instantiate(cfg).expect("instantiate VM")
    };

    // 1. Hot-only run (cold_cutoff = 0): outer loop executes 100% natively in OSR
    //    with zero deopts, bit-for-bit parity, and flat bounded heap across 32 vs 256 states.
    let mut t0_small = make_vm(JitPolicy::Disabled, 0);
    let mut jit_small = make_vm(JitPolicy::AllowNative, 0);
    let v_t0 = t0_small
        .execute_function_with_args(driver_id, &[Value::from_i64(32), Value::from_i64(0)])
        .expect("t0 hot 32")
        .as_f64();
    let v_jit = jit_small
        .execute_function_with_args(driver_id, &[Value::from_i64(32), Value::from_i64(0)])
        .expect("jit hot 32")
        .as_f64();
    assert_eq!(v_jit.to_bits(), v_t0.to_bits(), "outer OSR hot parity");
    let cache = jit_small.state.baseline_jit().expect("jit cache");
    assert_eq!(
        cache.live_frame_exits().deoptimized,
        0,
        "expected 0 deopts on hot-only outer OSR loop, got {:?}",
        cache.live_frame_exits()
    );
    assert_eq!(
        cache.live_frame_exits().returned,
        1,
        "expected outer loop OSR to execute all 32 states in ONE native exit, got {:?}",
        cache.live_frame_exits()
    );
    assert!(
        cache.runtime_bridge_stats().native_continuations >= 32 * 5,
        "expected native bridged ref-owner calls inside outer OSR, got {:?}",
        cache.runtime_bridge_stats()
    );
    assert_eq!(cache.runtime_bridge_stats().errors, 0);

    // Bounded heap: 32 vs 256 iterations stay flat (zero per-iteration leak!).
    let mut jit_big = make_vm(JitPolicy::AllowNative, 0);
    let v_big = jit_big
        .execute_function_with_args(driver_id, &[Value::from_i64(256), Value::from_i64(0)])
        .expect("jit hot 256")
        .as_f64();
    let mut t0_big = make_vm(JitPolicy::Disabled, 0);
    let v_big_t0 = t0_big
        .execute_function_with_args(driver_id, &[Value::from_i64(256), Value::from_i64(0)])
        .expect("t0 hot 256")
        .as_f64();
    assert_eq!(v_big.to_bits(), v_big_t0.to_bits());
    assert_eq!(
        jit_big.state.heap.object_count(),
        jit_small.state.heap.object_count(),
        "outer OSR loop must reclaim params/rho/sigma deterministically every iteration (32={}, 256={})",
        jit_small.state.heap.object_count(),
        jit_big.state.heap.object_count()
    );

    // Repeated calls without VM reset must not grow heap or CBGR tables.
    let base_objs = jit_small.state.heap.object_count();
    let base_bytes = jit_small.state.heap.allocated();
    for iter in 0..4 {
        let out = jit_small
            .execute_function_with_args(driver_id, &[Value::from_i64(32), Value::from_i64(0)])
            .expect("repeat hot outer OSR")
            .as_f64();
        assert_eq!(out.to_bits(), v_t0.to_bits());
        assert_eq!(
            (jit_small.state.heap.object_count(), jit_small.state.heap.allocated()),
            (base_objs, base_bytes),
            "iter={iter}: repeated outer OSR leaked heap storage"
        );
        assert_eq!(jit_small.state.cbgr_allocations.len(), 0);
    }

    // 2. Cold branch deopt (`cold_cutoff = 5` out of 40): first 5 iterations deopt
    //    cleanly into Tier-0 for `rho.copy()`, remaining 35 stay 100% native!
    let mut t0_cold = make_vm(JitPolicy::Disabled, 0);
    let mut jit_cold = make_vm(JitPolicy::AllowNative, 0);
    let c_t0 = t0_cold
        .execute_function_with_args(driver_id, &[Value::from_i64(40), Value::from_i64(5)])
        .expect("t0 cold 40")
        .as_f64();
    let c_jit = jit_cold
        .execute_function_with_args(driver_id, &[Value::from_i64(40), Value::from_i64(5)])
        .expect("jit cold 40")
        .as_f64();
    assert_eq!(c_jit.to_bits(), c_t0.to_bits(), "outer OSR with cold deopt parity");

    // 3. Negative controls: cancel_flag, max_work = 0, and tight max_instructions.
    let mut vm_cancel = make_vm(JitPolicy::AllowNative, 0);
    vm_cancel.state.config.cancel_flag = Some(Arc::new(AtomicBool::new(true)));
    assert!(matches!(
        vm_cancel.execute_function_with_args(driver_id, &[Value::from_i64(10), Value::from_i64(0)]),
        Err(InterpreterError::InstructionLimitExceeded { .. })
    ));

    let run_zero_work = |policy: JitPolicy| {
        let mut vm = make_vm(policy, 0);
        vm.state.config.typed_copy_limits.max_work = 0;
        vm.execute_function_with_args(driver_id, &[Value::from_i64(10), Value::from_i64(0)])
            .expect_err("expected zero-work error")
    };
    assert_eq!(
        format!("{}", run_zero_work(JitPolicy::AllowNative)),
        format!("{}", run_zero_work(JitPolicy::Disabled))
    );

    let mut vm_metered = make_vm(JitPolicy::AllowNative, 500);
    assert!(matches!(
        vm_metered.execute_function_with_args(driver_id, &[Value::from_i64(10), Value::from_i64(0)]),
        Err(InterpreterError::InstructionLimitExceeded { .. })
    ));
}
