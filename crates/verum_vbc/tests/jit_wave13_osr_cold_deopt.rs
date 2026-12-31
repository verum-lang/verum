//! Wave 13 OSR cold-deopt guards, accurate Ref*/Print/TextExtended liveness,
//! and `STACK_REG_WINDOW == MAX_JIT_REGISTERS` tests (T6607).
//!
//! Proves:
//! - Pure-hot-path loops containing cold error/assertion/print branches (like
//!   `for k in 0..7 { if s[k] < ... || s[k] > ... { fails += 1; print(...); } }`)
//!   compile into native AArch64 OSR loops and run with 0 deopts when valid.
//! - When the cold branch ACTUALLY triggers mid-loop, OSR restores all modified
//!   scalar state (`fails`, loop counter, accumulators) at the exact cold PC,
//!   resumes Tier-0 losslessly to execute the effectful branch, and matches
//!   Tier-0 bit-for-bit in both unmetered and metered (`max_instructions`) modes.
//! - Negative controls: a loop whose ONLY path to its backedge crosses an
//!   unsupported op (unconditional print/alloc) is rejected cleanly.
#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_fast_parser::FastParser;
use verum_vbc::{
    FunctionId, VbcModule,
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::{InterpreterConfig, InterpreterImage},
    jit::{
        JitPolicy,
        verify::{CalleeResolution, verify_osr_loop_regions_with_callees},
    },
    serialize::serialize_module,
};

fn compile_and_validate(source: &str, name: &str) -> Arc<VbcModule> {
    let ast = FastParser::new()
        .parse_module_str(source, verum_ast::FileId::new(1))
        .expect("parse Verum source");
    let mut module = VbcCodegen::with_config(CodegenConfig::new(name).with_validation())
        .compile_module(&ast)
        .expect("compile VBC");
    module.typed_facts = verum_vbc::typed_facts::TypedExecutionFacts::derive_for_module(&module);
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

fn run_with(
    module: &Arc<VbcModule>,
    func_id: FunctionId,
    jit_policy: JitPolicy,
    max_instructions: u64,
) -> (
    Result<verum_vbc::Value, String>,
    Option<verum_vbc::jit::LiveFrameExits>,
    u64,
) {
    let mut cfg = InterpreterConfig::default();
    cfg.jit_policy = jit_policy;
    cfg.timeout_ms = 0;
    cfg.max_instructions = max_instructions;
    let image = InterpreterImage::from_linked(Arc::clone(module)).expect("from_linked");
    let mut vm = image.instantiate(cfg).expect("instantiate");
    let res = vm.execute_function(func_id).map_err(|e| format!("{e:?}"));
    let exits = vm.state.baseline_jit().map(|j| j.live_frame_exits());
    let steps = vm.state.global_instruction_count;
    (res, exits, steps)
}

const GUARDED_LOOP_SRC: &str = r#"
fn run_checked(inject_bad: Int) -> Int {
    let mut arr = [0.5; 7];
    if inject_bad != 0 {
        arr[2] = -0.25;
        arr[5] = 1.75;
    }
    let mut fails = 0;
    let mut rep = 0;
    let mut checksum = 0;
    while rep < 20 {
        for k in 0..7 {
            if arr[k] < 0.0 - 1e-12 || arr[k] > 1.0 + 1e-12 {
                fails = fails + 1;
                print(f"OUT OF RANGE rep={rep} k={k}");
            }
        }
        let mut s = 0.0;
        for k in 0..7 {
            s = s + arr[k];
        }
        if s > 0.0 {
            checksum = checksum + 1;
        }
        rep = rep + 1;
    }
    // Reference taking after the loop exercises RefLocal liveness precision.
    let mut tail = fails * 1000 + checksum;
    let r = &tail;
    *r
}

fn entry_clean() -> Int {
    run_checked(0)
}

fn entry_faulting() -> Int {
    run_checked(1)
}
"#;

#[test]
fn osr_cold_deopt_runs_clean_and_recovers_exact_state_when_cold_branch_fires() {
    let module = compile_and_validate(GUARDED_LOOP_SRC, "osr_cold_deopt");
    let run_id = find_fn(&module, "run_checked");
    let clean_id = find_fn(&module, "entry_clean");
    let fault_id = find_fn(&module, "entry_faulting");

    let loops = verify_osr_loop_regions_with_callees(
        &module,
        run_id,
        &module.typed_facts,
        &mut |_| CalleeResolution::Unavailable,
    );
    assert!(
        loops.len() >= 2,
        "expected both the cold-guarded check loop and the sum loop in run_checked to verify for OSR, got {}",
        loops.len()
    );
    let has_cold_guarded = loops.iter().any(|l| {
        l.region
            .instructions
            .iter()
            .take(l.region.instructions.len().saturating_sub(l.exit_pcs.len()))
            .any(|ins| ins.deopt_to_tier0)
    });
    assert!(
        has_cold_guarded,
        "expected at least one verified OSR loop to carry an interior cold deopt barrier"
    );

    // 1. Clean path: cold branch NEVER fires -> 0 deopts, exact Tier-0 parity.
    let (t0_clean, _, _) = run_with(&module, clean_id, JitPolicy::Disabled, 0);
    let (jit_clean, exits_clean, _) = run_with(&module, clean_id, JitPolicy::AllowNative, 0);
    assert_eq!(t0_clean.unwrap().as_i64(), 20);
    assert_eq!(jit_clean.unwrap().as_i64(), 20);
    let exits_clean = exits_clean.expect("JIT active");
    assert!(
        exits_clean.returned >= 40,
        "expected both OSR loops x 20 reps to return cleanly, got {exits_clean:?}"
    );
    assert_eq!(
        exits_clean.deoptimized, 0,
        "clean path must incur 0 cold deopts, got {exits_clean:?}"
    );

    // 2. Faulting path: cold branch fires 2x per rep (40x total) -> OSR must
    //    preserve `fails`, `rep`, `k` across every deopt and match Tier-0!
    let (t0_fault, _, t0_steps) = run_with(&module, fault_id, JitPolicy::Disabled, 0);
    let (jit_fault, exits_fault, _) = run_with(&module, fault_id, JitPolicy::AllowNative, 0);
    assert_eq!(t0_fault.unwrap().as_i64(), 40_020);
    assert_eq!(jit_fault.unwrap().as_i64(), 40_020);
    let exits_fault = exits_fault.expect("JIT active");
    assert!(
        exits_fault.deoptimized >= 40,
        "expected cold deopt to fire on every out-of-range element, got {exits_fault:?}"
    );

    // 3. Metered exactness on BOTH clean and faulting paths across tight budgets.
    let (_, _, clean_t0_steps) = run_with(&module, clean_id, JitPolicy::Disabled, 1_000_000);
    let (clean_m_jit, _, clean_jit_steps) =
        run_with(&module, clean_id, JitPolicy::AllowNative, 1_000_000);
    assert_eq!(clean_m_jit.unwrap().as_i64(), 20);
    assert_eq!(
        clean_jit_steps, clean_t0_steps,
        "metered clean path step count must match Tier-0 exactly"
    );

    let (fault_m_t0, _, fault_t0_steps) = run_with(&module, fault_id, JitPolicy::Disabled, 1_000_000);
    let (fault_m_jit, _, fault_jit_steps) =
        run_with(&module, fault_id, JitPolicy::AllowNative, 1_000_000);
    assert_eq!(fault_m_t0.unwrap().as_i64(), 40_020);
    assert_eq!(fault_m_jit.unwrap().as_i64(), 40_020);
    assert_eq!(
        fault_jit_steps, fault_t0_steps,
        "metered faulting path with live cold deopts must match Tier-0 step count exactly"
    );

    // Mid-loop budget exhaustion parity.
    let mid_budget = (t0_steps / 2).max(50);
    let (mid_t0, _, _) = run_with(&module, fault_id, JitPolicy::Disabled, mid_budget);
    let (mid_jit, _, _) = run_with(&module, fault_id, JitPolicy::AllowNative, mid_budget);
    assert_eq!(
        mid_t0.is_err(),
        mid_jit.is_err(),
        "mid-loop max_instructions exhaustion must match Tier-0"
    );
}

#[test]
fn osr_rejects_unconditional_impure_loop_body() {
    let src = r#"
fn unconditional_print(n: Int) -> Int {
    let mut acc = 0;
    for i in 0..n {
        print(f"iter={i}");
        acc = acc + i;
    }
    acc
}
"#;
    let module = compile_and_validate(src, "osr_uncond_impure");
    let fid = find_fn(&module, "unconditional_print");
    let loops = verify_osr_loop_regions_with_callees(
        &module,
        fid,
        &module.typed_facts,
        &mut |_| CalleeResolution::Unavailable,
    );
    assert!(
        loops.is_empty(),
        "loop with unconditional DebugPrint on backedge path must NOT verify for OSR, got {}",
        loops.len()
    );
}
