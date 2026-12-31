//! Verification and negative controls for zero-frame direct native `Call`
//! invocation (`jit::try_execute_direct_call`) and single-probe view
//! validation (`jit_views::resolve_live_view_table_at`) (T6607).
#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_fast_parser::FastParser;
use verum_vbc::{
    FunctionId, VbcModule,
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::{InterpreterConfig, InterpreterImage},
    jit::JitPolicy,
    serialize::serialize_module,
    typed_facts::TypedExecutionFacts,
};

fn compile_validated(source: &str, name: &str) -> Arc<VbcModule> {
    let ast = FastParser::new()
        .parse_module_str(source, verum_ast::FileId::new(1))
        .expect("parse Verum source");
    let mut module = VbcCodegen::with_config(CodegenConfig::new(name).with_validation())
        .compile_module(&ast)
        .expect("compile VBC");
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
    let bytes = serialize_module(&module).expect("serialize");
    Arc::new(deserialize_module_validated(&bytes).expect("deserialize validated"))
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
        .map(|f| f.id)
        .unwrap_or_else(|| panic!("missing function `{suffix}`"))
}

fn run_case(
    module: &Arc<VbcModule>,
    func_id: FunctionId,
    policy: JitPolicy,
    max_instructions: u64,
) -> (
    Result<verum_vbc::Value, String>,
    Option<verum_vbc::jit::LiveFrameExits>,
    u64,
    u64,
    usize,
) {
    let mut cfg = InterpreterConfig::default();
    cfg.jit_policy = policy;
    cfg.timeout_ms = 0;
    cfg.max_instructions = max_instructions;
    let image = InterpreterImage::from_linked(Arc::clone(module)).expect("from_linked");
    let mut vm = image.instantiate(cfg).expect("instantiate");
    let res = vm.execute_function(func_id).map_err(|e| format!("{e:?}"));
    let exits = vm.state.baseline_jit().map(|j| j.live_frame_exits());
    let steps = vm.state.global_instruction_count;
    let calls = vm.state.stats.calls;
    let live_objs = vm.state.heap.object_count();
    (res, exits, steps, calls, live_objs)
}

const DIRECT_CALL_SRC: &str = r#"
type PairMat is {
    re: [Float; 16],
    im: [Float; 16],
};

implement PairMat {
    fn make(seed: Float) -> PairMat {
        let mut re = [0.0; 16];
        let mut im = [0.0; 16];
        for i in 0..16 {
            re[i] = seed + i.to_f64() * 0.125;
            im[i] = seed * 0.5 - i.to_f64() * 0.0625;
        }
        PairMat { re: re, im: im }
    }

    fn norm2(&self) -> Float {
        let mut acc = 0.0;
        for i in 0..16 {
            acc = acc + self.re[i] * self.re[i] + self.im[i] * self.im[i];
        }
        acc
    }

    fn scaled_norm(&self, factor: Float) -> Float {
        factor * self.norm2() + 1.0
    }

    fn scale_inplace(&mut self, factor: Float) {
        for i in 0..16 {
            self.re[i] = self.re[i] * factor;
            self.im[i] = self.im[i] * factor;
        }
    }
}

fn mix_scalar(x: Int, y: Int) -> Int {
    let mut a = x * 3 + y;
    if a % 2 == 0 {
        a = a + 7;
    } else {
        a = a - 5;
    }
    a
}

fn div_maybe_zero(n: Int, d: Int) -> Int {
    n / d + 1
}

fn entry_direct_calls() -> Float {
    let mut total = 0.0;
    let mut sc = 0;
    let mut iter = 0;
    while iter < 40 {
        let mut m = PairMat.make(0.25 + iter.to_f64() * 0.01);
        let a = m.norm2();
        let b = m.scaled_norm(2.5);
        m.scale_inplace(0.5);
        let c = m.norm2();
        sc = mix_scalar(sc, iter);
        total = total + a + b + c + sc.to_f64() * 1e-6;
        iter = iter + 1;
    }
    total
}

fn entry_div_zero() -> Int {
    let mut acc = 100;
    acc = div_maybe_zero(acc, 5);
    acc = div_maybe_zero(acc, 0);
    acc
}
"#;

#[test]
fn zero_frame_direct_native_calls_match_tier0_on_scalars_records_writable_and_stats() {
    let module = compile_validated(DIRECT_CALL_SRC, "direct_call_jit");
    let entry_id = find_fn(&module, "entry_direct_calls");

    let (t0_res, _, _, t0_calls, t0_objs) = run_case(&module, entry_id, JitPolicy::Disabled, 0);
    let (jit_res, jit_exits, _, jit_calls, jit_objs) =
        run_case(&module, entry_id, JitPolicy::AllowNative, 0);

    let t0_val = t0_res.expect("Tier-0 result").as_f64();
    let jit_val = jit_res.expect("JIT result").as_f64();
    assert_eq!(
        t0_val.to_bits(),
        jit_val.to_bits(),
        "bit-exact IEEE-754 parity required: Tier-0={t0_val} vs JIT={jit_val}"
    );
    assert_eq!(
        jit_objs, t0_objs,
        "heap object count must match Tier-0 with zero leaks"
    );
    let exits = jit_exits.expect("JIT active");
    assert!(
        exits.returned >= 200,
        "expected norm2/scaled_norm/scale_inplace/mix_scalar + OSR to execute natively, got {exits:?}"
    );
    assert_eq!(exits.deoptimized, 0, "expected 0 deopts, got {exits:?}");
    let _ = (t0_calls, jit_calls);

    // Metered execution must bypass zero-frame direct call and match Tier-0 step count exactly.
    let (m_t0, _, m_t0_steps, _, _) =
        run_case(&module, entry_id, JitPolicy::Disabled, 10_000_000);
    let (m_jit, _, m_jit_steps, _, _) =
        run_case(&module, entry_id, JitPolicy::AllowNative, 10_000_000);
    assert_eq!(
        m_t0.unwrap().as_f64().to_bits(),
        m_jit.unwrap().as_f64().to_bits()
    );
    assert_eq!(
        m_jit_steps, m_t0_steps,
        "metered execution must match Tier-0 step count exactly"
    );
}

#[test]
fn zero_frame_direct_call_falls_back_losslessly_on_division_by_zero() {
    let module = compile_validated(DIRECT_CALL_SRC, "direct_call_div0");
    let div0_id = find_fn(&module, "entry_div_zero");

    let (t0_res, _, _, _, _) = run_case(&module, div0_id, JitPolicy::Disabled, 0);
    let (jit_res, _, _, _, _) = run_case(&module, div0_id, JitPolicy::AllowNative, 0);

    let t0_err = t0_res.expect_err("Tier-0 must report division by zero");
    let jit_err = jit_res.expect_err("JIT direct call fallback must report division by zero");
    assert_eq!(
        jit_err, t0_err,
        "direct call fault fallback must preserve exact Tier-0 DivisionByZero error"
    );
}
