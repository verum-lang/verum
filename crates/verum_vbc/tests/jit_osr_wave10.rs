//! Wave 10 baseline JIT & OSR verification tests (T6604, T6607):
//! - Full-function conservative liveness in `verify_osr_loop_regions` restores all
//!   4 pure loops in `Density7.from_cholesky` (including parameter-seeded `CloneTyped`
//!   copy loops and nested loops with dead multi-typed temporaries) without relaxing
//!   T6895 live-out preservation.
//! - Verified 2-instruction zero-arg scalar constant getters (`EPS`, `FANO_CONTRACTION`)
//!   fold directly into constant loads with exact metered step accounting (+2 callee steps).
//! - Direct `Float.exp()` / `Float.ln()` lowering to `MathExtended::{ExpF64, LogF64}`
//!   with negative control preserving user-defined methods of the same names.
#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::bytecode::decode_instructions;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::instruction::{Instruction, MathSubOpcode};
use verum_vbc::interpreter::{InterpreterConfig, InterpreterImage};
use verum_vbc::jit::verify::{verify_osr_loop_regions, verify_scalar_region};
use verum_vbc::jit::JitPolicy;
use verum_vbc::module::{FunctionId, VbcModule};
use verum_vbc::typed_facts::TypedExecutionFacts;

fn compile_source(source: &str) -> VbcModule {
    let ast = Parser::new(source).parse_module().expect("parse");
    let mut module = VbcCodegen::with_config(CodegenConfig::new("jit_osr_wave10"))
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

const DENSITY7_SRC: &str = r#"
const EPS: Float = 1e-15;
const E_AXIS: Int = 4;

fn softplus(x: Float) -> Float {
    if x > 20.0 { x } else { (1.0 + x.exp()).ln() }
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
                    let b_im = l_im[j * 7 + k];
                    s_re = s_re + a_re * b_re + a_im * b_im;
                    s_im = s_im + a_im * b_re - a_re * b_im;
                }
                g_re[i * 7 + j] = s_re;
                g_im[i * 7 + j] = s_im;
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

    public fn purity(&self) -> Float {
        let mut p = 0.0;
        for x in 0..49 {
            p = p + self.re[x] * self.re[x] + self.im[x] * self.im[x];
        }
        p
    }

    public fn is_hermitian(&self) -> Bool {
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

    public fn integration(&self) -> Float {
        let mut num = 0.0;
        let mut den = 0.0;
        for i in 0..7 {
            for j in 0..7 {
                let m2 = self.re[i * 7 + j] * self.re[i * 7 + j]
                       + self.im[i * 7 + j] * self.im[i * 7 + j];
                if i == j { den = den + m2; } else { num = num + m2; }
            }
        }
        num / (den + EPS)
    }

    public fn integration_l1(&self) -> Float {
        let mut phi = 0.0;
        for i in 0..7 {
            for j in 0..7 {
                if i != j {
                    let m2 = self.re[i * 7 + j] * self.re[i * 7 + j]
                           + self.im[i * 7 + j] * self.im[i * 7 + j];
                    phi = phi + m2.sqrt();
                }
            }
        }
        phi
    }

    public fn trace(&self) -> Float {
        let mut t = 0.0;
        for i in 0..7 {
            t = t + self.re[i * 7 + i];
        }
        t
    }
}

fn run_check() -> Float {
    let mut p = [0.0; 49];
    for i in 0..7 {
        p[i] = 0.5 + (i as Float) * 0.1;
    }
    for k in 7..49 {
        p[k] = 0.02 * ((k % 5) as Float - 2.0);
    }
    let d = Density7.from_cholesky(&p);
    let ok = if d.is_hermitian() { 1.0 } else { 0.0 };
    ok + d.purity() + d.integration() + d.integration_l1() + d.trace()
}

fn integration_only() -> Float {
    let mut re = [0.0; 49];
    let mut im = [0.0; 49];
    for i in 0..7 {
        re[i * 7 + i] = 1.0 / 7.0;
    }
    re[1] = 0.05;
    re[7] = 0.05;
    im[1] = 0.02;
    im[7] = -0.02;
    let d = Density7 { re: re, im: im };
    d.integration()
}
"#;

#[test]
fn density7_from_cholesky_osr_all_four_loops_and_const_getter_metered_parity() {
    let module = compile_source(DENSITY7_SRC);

    // 1. All 4 pure numeric loops in `from_cholesky` must verify for OSR (Loop 2
    //    parameter-seeded CloneTyped copy, Loop 3 triple product, Loop 4 trace,
    //    Loop 5 normalize), with zero spurious dead-temp live_in requirements.
    let chol_id = find_fn(&module, "Density7.from_cholesky");
    let chol_osr = verify_osr_loop_regions(&module, chol_id, &module.typed_facts);
    assert_eq!(
        chol_osr.len(),
        4,
        "expected all 4 pure numeric loops in Density7.from_cholesky to verify for OSR"
    );

    // 2. `Density7.integration` (which calls `const EPS: Float`) must verify
    //    whole-function JIT without `has_calls`, enabling metered native execution.
    let integ_id = find_fn(&module, "Density7.integration");
    let integ_region = verify_scalar_region(&module, integ_id, &module.typed_facts)
        .expect("Density7.integration must verify via ConstGetter folding of EPS");
    assert!(
        !integ_region.has_calls,
        "folded ConstGetter EPS must not set has_calls"
    );

    let m = Arc::new(module);
    let run_id = find_fn(&m, "run_check");
    let integ_only_id = find_fn(&m, "integration_only");

    // 3. Verify exact numeric parity and exact metered instruction count parity
    //    between Tier-0 and Baseline JIT (both unmetered and metered modes).
    for max_instructions in [0u64, 50_000_000u64] {
        let mut vm_t0 = InterpreterImage::from_linked(m.clone())
            .unwrap()
            .instantiate(InterpreterConfig {
                jit_policy: JitPolicy::Disabled,
                timeout_ms: 0,
                max_instructions,
                ..Default::default()
            })
            .unwrap();
        let v_t0 = vm_t0.execute_function(run_id).unwrap().as_f64();
        let steps_t0 = vm_t0.state.global_instruction_count;

        let mut vm_jit = InterpreterImage::from_linked(m.clone())
            .unwrap()
            .instantiate(InterpreterConfig {
                jit_policy: JitPolicy::AllowNative,
                timeout_ms: 0,
                max_instructions,
                ..Default::default()
            })
            .unwrap();
        let v_jit = vm_jit.execute_function(run_id).unwrap().as_f64();
        let steps_jit = vm_jit.state.global_instruction_count;
        assert!(
            (v_t0 - v_jit).abs() < 1e-12,
            "max_instructions={max_instructions}: t0={v_t0} jit={v_jit}"
        );
        if cfg!(all(
            any(target_arch = "aarch64", target_arch = "x86_64"),
            any(target_os = "linux", target_os = "macos", target_os = "freebsd", target_os = "windows")
        )) {
            let exits = vm_jit.state.baseline_jit().unwrap().live_frame_exits();
            // The first Cholesky loop calls softplus, so it can only join
            // the second under unmetered execution. Count every original
            // region and every real return, including the five whole calls.
            let joined = vm_jit.state.baseline_jit().unwrap().joined_osr_exits();
            // With a budget the first loop is interpreted and each of
            // its seven scalar calls returns separately to the interpreter.
            let (first_loop, expected_joins) = if max_instructions == 0 { (1, 3) } else { (7, 2) };
            assert_eq!(exits.returned + joined, 11 + first_loop);
            assert_eq!(joined, expected_joins);
            assert_eq!(exits.deoptimized, 0, "unexpected deopts: {exits:?}");
            if max_instructions != 0 {
                assert_eq!(
                    steps_jit, steps_t0,
                    "metered retired instruction count must match Tier-0 exactly"
                );
            }
        }

        // Exact metered step parity specifically on `integration_only` (exercises
        // folded `ConstGetter` `EPS` `+2` step accounting directly).
        let before_t0 = vm_t0.state.global_instruction_count;
        let i_t0 = vm_t0.execute_function(integ_only_id).unwrap().as_f64();
        let delta_t0 = vm_t0.state.global_instruction_count - before_t0;

        let before_jit = vm_jit.state.global_instruction_count;
        let i_jit = vm_jit.execute_function(integ_only_id).unwrap().as_f64();
        let delta_jit = vm_jit.state.global_instruction_count - before_jit;
        assert!((i_t0 - i_jit).abs() < 1e-12);
        if max_instructions != 0 {
            assert_eq!(
                delta_jit, delta_t0,
                "ConstGetter EPS metered step delta must match Tier-0 exactly"
            );
        }

        // Repeated calls without resetting the VM must retain zero extra objects.
        let obj_before = vm_jit.state.heap.object_count();
        for _ in 0..8 {
            let v = vm_jit.execute_function(run_id).unwrap().as_f64();
            assert!((v - v_t0).abs() < 1e-12);
        }
        assert_eq!(
            vm_jit.state.heap.object_count(),
            obj_before,
            "repeated native/OSR executions must not leak heap objects"
        );
    }
}

#[test]
fn direct_float_exp_and_ln_lower_to_math_extended_and_preserve_user_types() {
    let source = r#"
type CustomScalar is { v: Float };

implement CustomScalar {
    fn exp(&self) -> Float {
        self.v + 100.0
    }
    fn ln(&self) -> Float {
        self.v + 200.0
    }
}

fn softplus_direct(x: Float) -> Float {
    if x > 20.0 { x } else { (1.0 + x.exp()).ln() }
}

fn user_methods_untouched() -> Float {
    let c = CustomScalar { v: 3.5 };
    c.exp() + c.ln()
}
"#;
    let module = Arc::new(compile_source(source));
    let sp_id = find_fn(&module, "softplus_direct");
    let sp_fn = module.get_function(sp_id).unwrap();
    let sp_bc = &module.bytecode[sp_fn.bytecode_offset as usize
        ..sp_fn.bytecode_offset as usize + sp_fn.bytecode_length as usize];
    let sp_ops = decode_instructions(sp_bc).expect("decode softplus_direct");
    assert!(
        !sp_ops.iter().any(|op| matches!(op, Instruction::CallM { .. })),
        "Float.exp()/Float.ln() must lower directly without CallM in {sp_ops:?}"
    );
    assert!(
        sp_ops.iter().any(|op| matches!(
            op,
            Instruction::MathExtended { sub_op, .. } if *sub_op == MathSubOpcode::ExpF64 as u8
        )),
        "expected MathSubOpcode::ExpF64 in softplus_direct"
    );
    assert!(
        sp_ops.iter().any(|op| matches!(
            op,
            Instruction::MathExtended { sub_op, .. } if *sub_op == MathSubOpcode::LogF64 as u8
        )),
        "expected MathSubOpcode::LogF64 in softplus_direct"
    );

    let mut vm = InterpreterImage::from_linked(module.clone())
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    for x in [-5.0_f64, 0.0, 2.5, 25.0] {
        let got = vm
            .execute_function_with_args(sp_id, &[verum_vbc::Value::from_f64(x)])
            .unwrap()
            .as_f64();
        let expected = if x > 20.0 { x } else { (1.0 + x.exp()).ln() };
        assert!((got - expected).abs() < 1e-12, "x={x}: got={got} expected={expected}");
    }

    // Negative control: user-defined `.exp()` / `.ln()` methods keep Call/CallM.
    let u_id = find_fn(&module, "user_methods_untouched");
    let u_fn = module.get_function(u_id).unwrap();
    let u_bc = &module.bytecode[u_fn.bytecode_offset as usize
        ..u_fn.bytecode_offset as usize + u_fn.bytecode_length as usize];
    let u_ops = decode_instructions(u_bc).expect("decode user_methods_untouched");
    assert!(
        !u_ops
            .iter()
            .any(|op| matches!(op, Instruction::MathExtended { .. })),
        "user CustomScalar.exp/ln must not emit MathExtended"
    );
    let u_res = vm.execute_function(u_id).unwrap().as_f64();
    assert!((u_res - 307.0).abs() < 1e-12, "got {u_res}");
}

#[test]
fn record_caller_and_reader_retire_returned_arrays_and_keep_osr_liveness_across_exp_and_ln() {
    let source = r#"
type Density7 is {
    re: [Float; 49],
    im: [Float; 49],
};

implement Density7 {
    fn make_pair(seed: Float) -> Density7 {
        let mut re = [0.0; 49];
        let mut im = [0.0; 49];
        for i in 0..49 {
            re[i] = seed + (i as Float) * 0.01;
            im[i] = seed * 0.5 - (i as Float) * 0.005;
        }
        Density7 { re: re, im: im }
    }

    fn decayed_norm(&self) -> Float {
        let m = (-0.1).exp();
        let mut acc = 0.0;
        for i in 0..49 {
            acc = acc + (self.re[i] * self.re[i] + self.im[i] * self.im[i]) * m;
        }
        acc
    }
}

fn decay_inplace(rho: &mut Density7, gamma: Float, dt: Float) {
    let m = (0.0 - gamma * dt).exp();
    for i in 0..49 {
        rho.re[i] = rho.re[i] * m;
        rho.im[i] = rho.im[i] * m;
    }
}

fn driver(iters: Int) -> Float {
    let tau = 1.5 * (3.0).ln();
    let mut rng_acc = 0;
    for k in 0..100 {
        rng_acc = rng_acc + k;
    }
    let mut sum = tau + (rng_acc as Float) * 0.0001;
    let mut n = 0;
    while n < iters {
        let mut rho = Density7.make_pair(0.25 + (n as Float) * 0.001);
        decay_inplace(&mut rho, 1.0, tau);
        sum = sum + rho.decayed_norm();
        n = n + 1;
    }
    sum
}
"#;
    let module = Arc::new(compile_source(source));
    let driver_id = find_fn(&module, "driver");
    let decayed_id = find_fn(&module, "decayed_norm");

    // Verify `driver` lowered `(3.0).ln()` directly and `decayed_norm` lowered `.exp()` directly.
    let d_fn = module.get_function(driver_id).unwrap();
    let d_bc = &module.bytecode[d_fn.bytecode_offset as usize
        ..d_fn.bytecode_offset as usize + d_fn.bytecode_length as usize];
    let d_ops = decode_instructions(d_bc).expect("decode driver");
    assert!(
        d_ops.iter().any(|op| matches!(
            op,
            Instruction::MathExtended { sub_op, .. } if *sub_op == MathSubOpcode::LogF64 as u8
        )),
        "expected LogF64 in driver"
    );
    let r_fn = module.get_function(decayed_id).unwrap();
    let r_bc = &module.bytecode[r_fn.bytecode_offset as usize
        ..r_fn.bytecode_offset as usize + r_fn.bytecode_length as usize];
    let r_ops = decode_instructions(r_bc).expect("decode decayed_norm");
    assert!(
        r_ops.iter().any(|op| matches!(
            op,
            Instruction::MathExtended { sub_op, .. } if *sub_op == MathSubOpcode::ExpF64 as u8
        )),
        "expected ExpF64 in decayed_norm"
    );

    // 1. OSR liveness in `driver` must NOT be poisoned by `(3.0).ln()` (the RNG loop must verify
    //    with clean minimal live-in registers).
    let osr_loops =
        verum_vbc::jit::verify::verify_osr_loop_regions(&module, driver_id, &module.typed_facts);
    assert!(
        !osr_loops.is_empty(),
        "driver RNG loop must still verify for OSR when driver also calls (3.0).ln()"
    );
    assert!(
        osr_loops[0].live_in_scalars.len() <= 4,
        "driver RNG loop live_in_scalars must not be poisoned by use_all: {:?}",
        osr_loops[0].live_in_scalars
    );

    // 2. Returned Density7 records and their `[Float; 49]` fields must be retired on every
    //    iteration in a verified VEX1 cache image (flat heap object count from 10 iterations
    //    to 120 iterations, in BOTH Tier-0 and baseline JIT, with bit-exact numeric parity).
    let mut owned_module = (*module).clone();
    let vex = verum_vbc::serialize::serialize_interpreter_cache(&mut owned_module)
        .expect("serialize VEX1")
        .to_vec();
    let run_case = |jit: bool, iters: i64| -> (f64, usize) {
        let mut cfg = InterpreterConfig::default();
        cfg.jit_policy = if jit {
            JitPolicy::AllowNative
        } else {
            JitPolicy::Disabled
        };
        cfg.timeout_ms = 0;
        cfg.max_instructions = 0;
        cfg.count_instructions = false;
        let mut image = InterpreterImage::decode_cache(&vex).unwrap();
        image.prepare_dispatch();
        let mut vm = image.instantiate(cfg).unwrap();
        let val = vm
            .execute_function_with_args(driver_id, &[verum_vbc::Value::from_i64(iters)])
            .unwrap()
            .as_f64();
        (val, vm.state.heap.object_count())
    };

    let (t0_10, objs_t0_10) = run_case(false, 10);
    let (t0_120, objs_t0_120) = run_case(false, 120);
    let (jit_120, objs_jit_120) = run_case(true, 120);
    assert_eq!(
        t0_120.to_bits(),
        jit_120.to_bits(),
        "Tier-0 ({t0_120}) and JIT ({jit_120}) must match bit-for-bit"
    );
    assert!(
        (t0_10 - 0.0).abs() > 1.0 && (t0_120 - t0_10).abs() > 10.0,
        "non-trivial accumulated norm expected"
    );
    assert_eq!(
        objs_t0_10, objs_t0_120,
        "Tier-0 must retire returned Density7 arrays across direct exp/ln: 10 iters={objs_t0_10}, 120 iters={objs_t0_120}"
    );
    assert_eq!(
        objs_t0_10, objs_jit_120,
        "JIT must retire returned Density7 arrays across direct exp/ln: 10 iters={objs_t0_10}, 120 iters={objs_jit_120}"
    );
}
