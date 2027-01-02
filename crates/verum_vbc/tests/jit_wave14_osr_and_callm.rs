//! Wave 14 cross-platform JIT Step 3 verification suite (T6607):
//! - `Len`-headed OSR loops (`while i < xs.len()`) entering native OSR directly
//!   before `scalar_run::run_indexed`,
//! - `scalar_run` yielding at verified OSR headers so iteration 0 runs natively,
//! - Mid-function OSR loops natively calling verified read-only view-taking
//!   callees (`&Record` with auto-derived `RecordFieldArray` `call_view_map`),
//! - Zero-frame direct native `CallM` and writable `&mut` view callees with
//!   lazy deopt frame materialization (proving writes before a mid-callee fault
//!   are NEVER replayed on deopt).

#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_ast::FileId;
use verum_fast_parser::FastParser;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::interpreter::{InterpreterConfig, InterpreterImage};
use verum_vbc::jit::verify::{verify_osr_loop_regions_with_callees, CalleeResolution};
use verum_vbc::jit::{host_supports_native_jit, JitCache, JitPolicy};
use verum_vbc::module::{FunctionId, VbcModule};
use verum_vbc::typed_facts::TypedExecutionFacts;
use verum_vbc::value::Value;

fn compile_source(source: &str) -> Arc<VbcModule> {
    let parser = FastParser::new();
    let ast = parser
        .parse_module_str(source, FileId::new(1))
        .expect("parse Verum source");
    let mut module = VbcCodegen::with_config(CodegenConfig::new("jit_wave14_osr_callm"))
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

const WAVE14_STEP3_SRC: &str = r#"
type VecBox is {
    data: [Float; 8],
    scale: Float,
};

implement VecBox {
    public fn make(seed: Float) -> VecBox {
        let mut d = [0.0; 8];
        for i in 0..8 {
            d[i] = seed + (i as Float) * 0.25;
        }
        VecBox { data: d, scale: 1.5 }
    }

    public fn weighted_sum(&self) -> Float {
        let mut acc = 0.0;
        for i in 0..8 {
            acc = acc + self.data[i] * self.scale;
        }
        acc
    }

    public fn bump_mut(&mut self, delta: Float) -> Float {
        let mut acc = 0.0;
        for i in 0..8 {
            let v = self.data[i] + delta;
            self.data[i] = v;
            acc = acc + v;
        }
        acc
    }
}

// 1. Len-headed OSR loop inside an allocating function (`while i < xs.len()`).
fn sum_len_headed_osr(n: Int) -> Float {
    let mut xs: List<Float> = List.new();
    let mut j = 0;
    while j < n {
        xs.push((j as Float) * 0.5 + 1.0);
        j = j + 1;
    }
    let mut acc = 0.0;
    let mut i = 0;
    while i < xs.len() {
        acc = acc + xs[i] * 2.0;
        i = i + 1;
    }
    acc
}

fn weighted_sum_free(vb: &VecBox) -> Float {
    let mut acc = 0.0;
    for i in 0..8 {
        acc = acc + vb.data[i] * vb.scale;
    }
    acc
}

// 2. OSR loop calling a read-only `&Record` view-taking callee.
fn osr_calling_view_callee(vb: &VecBox, reps: Int) -> Float {
    // Force an allocation before the loop so the whole function is NOT pure_no_alloc
    // and the inner loop executes specifically through mid-function OSR.
    let mut scratch: List<Int> = List.new();
    scratch.push(reps);
    let mut total = 0.0;
    let mut r = 0;
    while r < reps {
        total = total + weighted_sum_free(vb);
        r = r + 1;
    }
    total + (scratch[0] as Float) * 0.001
}

fn driver_osr_view_callee(reps: Int) -> Float {
    let vb = VecBox.make(0.5);
    osr_calling_view_callee(&vb, reps)
}

// 3. Direct CallM (both &self and &mut self) from an outer allocating loop.
fn driver_direct_callm_mut(reps: Int) -> Float {
    let mut vb = VecBox.make(1.0);
    let mut acc = 0.0;
    let mut i = 0;
    while i < reps {
        acc = acc + vb.bump_mut(0.125);
        acc = acc + vb.weighted_sum();
        i = i + 1;
    }
    acc
}

// 4. Writable `&mut List<Int>` callee that writes early indices then triggers
//    an out-of-bounds/box-int deopt (large 50-bit int at index 4) mid-loop.
//    Lazy deopt materialization MUST resume at index 4 without replaying writes
//    to indices 0..3!
fn mutate_then_deopt_wide(xs: &mut List<Int>, n: Int) -> Int {
    let mut i = 0;
    while i < n {
        if i == 4 {
            // Exceeds 48-bit inline int -> triggers SetE deopt in native JIT!
            xs[i] = 1000000000000000;
        } else {
            xs[i] = xs[i] + 100;
        }
        i = i + 1;
    }
    xs[0] + xs[1] + xs[2] + xs[3]
}

fn driver_writable_deopt_no_replay() -> Int {
    let mut xs: List<Int> = List.new();
    let mut i = 0;
    while i < 6 {
        xs.push(i + 1);
        i = i + 1;
    }
    let head_sum = mutate_then_deopt_wide(&mut xs, 6);
    // If indices 0..3 were replayed on deopt, each would be +200 instead of +100!
    head_sum * 10 + xs[5]
}
"#;

#[test]
fn len_headed_osr_and_osr_view_callee_verify_and_match_tier0() {
    let module = compile_source(WAVE14_STEP3_SRC);

    // Verify Len-headed OSR loop statically.
    let len_fn = find_fn(&module, "sum_len_headed_osr");
    let len_loops =
        verify_osr_loop_regions_with_callees(&module, len_fn, &module.typed_facts, &mut |_| {
            CalleeResolution::Unavailable
        });
    assert!(
        !len_loops.is_empty(),
        "expected Len-headed loop in sum_len_headed_osr to verify for OSR"
    );

    // Run Len-headed OSR both unmetered and metered.
    for max_instructions in [0u64, 500_000] {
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
        let v_t0 = vm_t0
            .execute_function_with_args(len_fn, &[Value::from_i64(64)])
            .unwrap()
            .as_f64();
        let v_jit = vm_jit
            .execute_function_with_args(len_fn, &[Value::from_i64(64)])
            .unwrap()
            .as_f64();
        assert_eq!(v_jit.to_bits(), v_t0.to_bits(), "len-headed OSR parity");
        if max_instructions != 0 {
            assert_eq!(
                vm_jit.state.global_instruction_count,
                vm_t0.state.global_instruction_count,
                "len-headed OSR metered step parity"
            );
        }
        if host_supports_native_jit() {
            let ex = vm_jit.state.baseline_jit().unwrap().live_frame_exits();
            assert!(ex.returned >= 1, "expected native Len-headed OSR exit, got {ex:?}");
            assert_eq!(ex.deoptimized, 0, "unexpected deopt in Len-headed OSR: {ex:?}");
        }
    }

    // Verify OSR loop calling read-only `&Record` view callee via JitCache.
    let osr_view_fn = find_fn(&module, "osr_calling_view_callee");
    let driver_view_fn = find_fn(&module, "driver_osr_view_callee");
    if host_supports_native_jit() {
        let mut cache = JitCache::new(&module, module.functions.len());
        let wsum_id = find_fn(&module, "weighted_sum_free");
        assert!(
            cache.get_or_compile(&module, wsum_id).is_some(),
            "weighted_sum_free must compile natively"
        );
        let loops = verify_osr_loop_regions_with_callees(
            &module,
            osr_view_fn,
            &module.typed_facts,
            &mut |cid| {
                if cid == wsum_id {
                    let e = cache.get_or_compile(&module, cid).unwrap();
                    let mut arr = [None; verum_vbc::jit::verify::MAX_JIT_VIEWS];
                    for (i, &vp) in e.view_params().iter().enumerate() {
                        arr[i] = Some(vp);
                    }
                    return CalleeResolution::Native(verum_vbc::jit::verify::VerifiedNativeCall {
                        entry_ptr: e.entry_ptr(),
                        fast_entry_ptr: e.fast_entry_ptr(),
                        callee_func_id: cid,
                        callee_is_bridged_tagged: false,
                        callee_is_bridged_ref_owner: false,
                        callee_reg_count: e.register_count(),
                        callee_return_kind: e.return_slot_kind(),
                        callee_has_backedge: e.has_backedge(),
                        callee_max_segment_steps: 64,
                        callee_view_params: arr,
                        callee_view_count: e.view_params().len() as u8,
                    });
                }
                CalleeResolution::Unavailable
            },
        );
        assert!(
            loops.iter().any(|lp| lp
                .region
                .instructions
                .iter()
                .any(|i| i.call_view_map.is_some())),
            "expected OSR loop in osr_calling_view_callee to admit view-forwarding Call"
        );
    }

    let mut vm_t0 = make_image(&module)
        .instantiate(InterpreterConfig {
            jit_policy: JitPolicy::Disabled,
            timeout_ms: 0,
            ..Default::default()
        })
        .unwrap();
    let mut vm_jit = make_image(&module)
        .instantiate(InterpreterConfig {
            jit_policy: JitPolicy::AllowNative,
            timeout_ms: 0,
            ..Default::default()
        })
        .unwrap();
    let v_t0 = vm_t0
        .execute_function_with_args(driver_view_fn, &[Value::from_i64(25)])
        .unwrap()
        .as_f64();
    let v_jit = vm_jit
        .execute_function_with_args(driver_view_fn, &[Value::from_i64(25)])
        .unwrap()
        .as_f64();
    assert_eq!(v_jit.to_bits(), v_t0.to_bits(), "OSR view-callee parity");
    if host_supports_native_jit() {
        let ex = vm_jit.state.baseline_jit().unwrap().live_frame_exits();
        assert!(ex.returned >= 2, "expected native OSR + VecBox.make OSR, got {ex:?}");
        assert_eq!(ex.deoptimized, 0, "unexpected deopt in OSR view-callee: {ex:?}");
    }
}

#[test]
fn direct_callm_and_writable_view_lazy_deopt_never_replay_writes() {
    let module = compile_source(WAVE14_STEP3_SRC);

    // 1. Direct CallM (&mut self + &self) runs cleanly with zero frame push/pop on normal return.
    let callm_fn = find_fn(&module, "driver_direct_callm_mut");
    let mut vm_t0 = make_image(&module)
        .instantiate(InterpreterConfig {
            jit_policy: JitPolicy::Disabled,
            timeout_ms: 0,
            ..Default::default()
        })
        .unwrap();
    let mut vm_jit = make_image(&module)
        .instantiate(InterpreterConfig {
            jit_policy: JitPolicy::AllowNative,
            timeout_ms: 0,
            ..Default::default()
        })
        .unwrap();
    let v_t0 = vm_t0
        .execute_function_with_args(callm_fn, &[Value::from_i64(30)])
        .unwrap()
        .as_f64();
    let v_jit = vm_jit
        .execute_function_with_args(callm_fn, &[Value::from_i64(30)])
        .unwrap()
        .as_f64();
    assert_eq!(v_jit.to_bits(), v_t0.to_bits(), "direct CallM mut parity");
    if host_supports_native_jit() {
        let ex = vm_jit.state.baseline_jit().unwrap().live_frame_exits();
        assert!(
            ex.returned >= 60,
            "expected >= 60 native CallM returns (30x bump_mut + 30x weighted_sum), got {ex:?}"
        );
        assert_eq!(ex.deoptimized, 0);
    }

    // 2. Writable direct call deopting mid-loop (wide 50-bit int at index 4)
    //    must lazily materialize the callee frame at index 4 and NEVER replay
    //    writes to indices 0..3!
    let deopt_fn = find_fn(&module, "driver_writable_deopt_no_replay");
    let mut vm_t0 = make_image(&module)
        .instantiate(InterpreterConfig {
            jit_policy: JitPolicy::Disabled,
            timeout_ms: 0,
            ..Default::default()
        })
        .unwrap();
    let mut vm_jit = make_image(&module)
        .instantiate(InterpreterConfig {
            jit_policy: JitPolicy::AllowNative,
            timeout_ms: 0,
            ..Default::default()
        })
        .unwrap();
    let r_t0 = vm_t0.execute_function(deopt_fn).unwrap().as_i64();
    let r_jit = vm_jit.execute_function(deopt_fn).unwrap().as_i64();
    // Expected: xs = [101, 102, 103, 104, 1e15, 106], head_sum = 410, result = 410*10 + 106 = 4206.
    assert_eq!(r_t0, 4206);
    assert_eq!(
        r_jit, r_t0,
        "writable direct-call lazy deopt MUST NOT replay earlier writes (got {r_jit}, expected {r_t0})"
    );
    if host_supports_native_jit() {
        let ex = vm_jit.state.baseline_jit().unwrap().live_frame_exits();
        assert!(
            ex.deoptimized >= 1,
            "expected lazy deopt on 50-bit SetE write, got {ex:?}"
        );
    }
}
