//! Check plan discovery and charging at the real Tier 0 dispatch boundary.
use super::{plan::tests::nested, run};
use crate::{
    interpreter::{Interpreter, InterpreterConfig, InterpreterError, InterpreterImage},
    jit::JitPolicy,
    module::FunctionId,
};

const ID: FunctionId = FunctionId(0);
// Six setup instructions, two outer turns of 24, one final guard and Ret.
const SETUP: u64 = 6;
const BODY: u64 = 2 * 24 + 2;
const TOTAL: u64 = SETUP + BODY + 1;

fn machine() -> (Interpreter, u32) {
    machine_with(JitPolicy::Disabled)
}

fn machine_with(jit_policy: JitPolicy) -> (Interpreter, u32) {
    let (module, region) = nested(0);
    let vm = InterpreterImage::from_linked(module.into())
        .unwrap()
        .instantiate(InterpreterConfig {
            jit_policy,
            max_instructions: TOTAL,
            ..InterpreterConfig::default()
        })
        .unwrap();
    assert_eq!(vm.state.baseline_jit.is_some(), jit_policy == JitPolicy::AllowNative);
    (vm, region.entry_pc)
}

#[cfg(feature = "heap_census")]
fn steps(vm: &Interpreter, header: u32) -> u64 {
    let report = vm.state.heap.census();
    assert_eq!(report.iteration_losses, 0);
    report
        .iteration_probes
        .iter()
        .filter(|(p, _)| {
            p.caller == ID && p.header == header && p.target == ID && p.reason == "portable_steps"
        })
        .map(|(_, count)| *count)
        .sum()
}

fn warm() -> (Interpreter, u32) {
    let (mut vm, header) = machine();
    assert!(vm.state.transient.portable.plans.is_empty());
    assert_eq!(vm.execute_function(ID).unwrap().try_as_i64(), Some(2));
    assert_eq!(vm.state.global_instruction_count, TOTAL);
    let cache = &vm.state.transient.portable;
    assert!(cache.may_enter(ID, header));
    assert!(cache.plans.contains_key(&(ID, header)));
    // The first completed outer turn discovered the graph. Only the
    // remaining turn and exit guard can be attributed to it on this entry.
    #[cfg(feature = "heap_census")]
    assert_eq!(steps(&vm, header), 24 + 2);
    vm.reset();
    assert!(
        vm.state
            .transient
            .portable
            .plans
            .contains_key(&(ID, header))
    );
    (vm, header)
}

#[test]
fn ordinary_dispatch_observes_counting_even_with_a_warm_plan() {
    let (mut vm, header) = warm();
    for observed in [true, false] {
        vm.state.config.count_instructions = observed;
        assert_eq!(vm.execute_function(ID).unwrap().try_as_i64(), Some(2));
        assert_eq!(vm.state.global_instruction_count, TOTAL);
        assert_eq!(
            vm.state.stats.instructions,
            if observed { TOTAL } else { 0 }
        );
        #[cfg(feature = "heap_census")]
        assert_eq!(steps(&vm, header), if observed { 0 } else { BODY });
        vm.reset();
    }
    // Replacing the image keeps the function ID and the header PC but
    // changes the seed so the inner loop now executes zero times.
    let (other, region) = nested(2);
    assert_eq!(region.entry_pc, header);
    vm.state.module = other.into();
    assert_eq!(vm.execute_function(ID).unwrap().try_as_i64(), Some(2));
    assert_eq!(vm.state.global_instruction_count, SETUP + 2 * 6 + 2 + 1);
    assert!(vm.state.transient.portable.plans.is_empty());
    assert!(!vm.state.transient.portable.may_enter(ID, header));
}

#[test]
fn charged_header_consumes_fuel_once_and_rejects_a_foreign_body() {
    let (mut vm, header) = warm();
    // charge_step increments the count before testing the limit. Keep
    // the exact frame and that first charge when extending the budget.
    vm.state.config.max_instructions = SETUP;
    assert!(matches!(
        vm.execute_function(ID),
        Err(InterpreterError::InstructionLimitExceeded { count, limit })
            if count == SETUP + 1 && limit == SETUP
    ));
    let s = &mut vm.state;
    assert_eq!(s.pc(), header);
    assert!(!s.transient.enter(0, &s.module));
    let module = s.module.clone();
    let code = module.bytecode.as_slice();
    let duplicate = code.to_owned();
    // Stop immediately before the first SetE, including the charged guard.
    s.config.max_instructions = SETUP + 8;
    assert!(!run(s, ID, &duplicate, header));
    s.config.count_instructions = true;
    assert!(!run(s, ID, code, header));
    assert_eq!((s.pc(), s.global_instruction_count), (header, SETUP + 1));
    s.config.count_instructions = false;
    assert!(run(s, ID, code, header));
    let plan = s.transient.portable.plans.get(&(ID, header)).unwrap();
    assert_eq!(
        (s.pc(), s.global_instruction_count),
        (plan.resume[8], SETUP + 8)
    );
    s.transient.leave(false);
    #[cfg(feature = "heap_census")]
    {
        let report = s.heap.census();
        assert_eq!(report.iteration_losses, 0);
        assert!(
            report
                .iteration_probes
                .iter()
                .all(|(key, _)| { key.header != header || key.reason != "portable_set" })
        );
        assert_eq!(steps(&vm, header), 8);
    }
}

#[cfg(feature = "heap_census")]
#[test]
fn one_dispatch_accounts_for_the_executed_suffix_and_final_publication() {
    let (mut vm, header) = machine();
    assert_eq!(vm.execute_function(ID).unwrap().try_as_i64(), Some(2));
    let report = vm.state.heap.census();
    assert_eq!(report.iteration_losses, 0);
    let count = |reason| {
        report
            .iteration_probes
            .iter()
            .filter(|(p, _)| {
                p.caller == ID && p.header == header && p.target == ID && p.reason == reason
            })
            .map(|(_, n)| *n)
            .sum::<u64>()
    };
    // One complete outer turn including two stores, then the exit guard.
    // Repeated writes and retirements of the same slot publish only once.
    assert_eq!(count("portable_visits"), 1);
    assert_eq!(count("portable_published_slots"), 7);
    assert_eq!(count("portable_steps"), 26);
    assert_eq!(count("portable_load"), 3);
    assert_eq!(count("portable_arithmetic"), 5);
    assert_eq!(count("portable_compare"), 2);
    assert_eq!(count("portable_branch"), 8);
    for reason in [
        "portable_get",
        "portable_set",
        "portable_clone",
        "portable_drop",
    ] {
        assert_eq!(count(reason), 2, "{reason}");
    }
}

#[test]
fn portable_waits_for_osr_and_a_skipped_segment_keeps_the_charge() {
    use crate::{
        instruction::Reg,
        interpreter::InterpreterState,
        jit::{LiveFrameExits, LiveJitStep, try_execute_live_osr_loop},
    };

    // The list prologue rejects whole-function JIT. Stop on the first
    // charged CmpI, before an OSR attempt or any discovery backedge.
    let (mut vm, header) = machine_with(JitPolicy::AllowNative);
    vm.state.config.max_instructions = SETUP;
    assert!(matches!(
        vm.execute_function(ID),
        Err(InterpreterError::InstructionLimitExceeded { count, limit })
            if count == SETUP + 1 && limit == SETUP
    ));
    let s = &mut vm.state;
    let m = s.module.clone();
    assert!(!s.transient.enter(0, &m));
    assert!(s.baseline_jit_may_osr(ID, header));
    super::discover(s, ID);
    assert!(!s.transient.portable.plans.contains_key(&(ID, header)));

    // Recreate a warm portable plan surviving replacement of the native
    // cache. The real metered entry decision must still take precedence.
    let pending = s.baseline_jit.take().unwrap();
    super::discover(s, ID);
    let next = s.transient.portable.plans.get(&(ID, header)).unwrap().resume[1];
    s.baseline_jit = Some(pending);
    let paid = SETUP + 1;
    s.config.max_instructions = paid;
    let snapshot = |s: &InterpreterState| {
        [Reg(0), Reg(1), Reg(2), Reg(3)].map(|r| {
            let slot = s.reg_base() + u32::from(r.0);
            (s.get_reg(r).to_bits(), s.registers.get_generation_epoch(slot))
        })
    };
    let before = snapshot(s);
    assert!(!run(s, ID, &m.bytecode, header));
    // Admission was cached before the policy change. Even a direct call
    // to the executor must leave the pending decision intact on revocation.
    s.config.jit_policy = JitPolicy::Disabled;
    assert!(matches!(
        try_execute_live_osr_loop(s, ID, header, paid, None).unwrap(),
        LiveJitStep::Skipped
    ));
    assert_eq!(snapshot(s), before);
    assert_eq!((s.pc(), s.global_instruction_count), (header, paid));
    let cache = s.baseline_jit().unwrap();
    assert!(cache.may_have_osr_at(&m, ID, header));
    assert_eq!(cache.arena_code_bytes(), 0);
    s.config.jit_policy = JitPolicy::AllowNative;

    // No full native segment fits a single paid step. Skipped does not
    // turn an emitted loop into a rejected one.
    assert!(matches!(
        try_execute_live_osr_loop(s, ID, header, paid, None).unwrap(),
        LiveJitStep::Skipped
    ));
    let cache = s.baseline_jit().unwrap();
    let emitted = cache.arena_code_bytes() != 0;
    if !crate::jit::host_supports_native_jit() {
        assert!(!emitted);
    }
    assert_eq!(cache.live_frame_exits(), LiveFrameExits::default());
    assert_eq!(cache.may_have_osr_at(&m, ID, header), emitted);
    assert!(!cache.may_have_osr_at(&m, ID, header + 1));
    assert_eq!(cache.declined_function(&m, ID), !emitted);
    if emitted {
        assert!(!run(s, ID, &m.bytecode, header));
        s.baseline_jit = None;
    }
    assert_eq!(snapshot(s), before);
    assert_eq!((s.pc(), s.global_instruction_count), (header, paid));
    assert!(run(s, ID, &m.bytecode, header));
    assert_eq!((s.pc(), s.global_instruction_count), (next, paid));
    s.transient.leave(false);
}

#[cfg(feature = "heap_census")]
#[test]
fn portable_suffix_runs_in_dispatch_even_with_an_unsupported_native_cache() {
    if crate::jit::host_supports_native_jit() {
        return;
    }
    let (mut vm, header) = machine_with(JitPolicy::AllowNative);
    assert_eq!(vm.execute_function(ID).unwrap().try_as_i64(), Some(2));
    assert_eq!(vm.state.global_instruction_count, TOTAL);
    let cache = vm.state.baseline_jit().unwrap();
    assert!(cache.declined_function(&vm.state.module, ID));
    assert_eq!(cache.arena_mapped_bytes(), 0);
    assert_eq!(steps(&vm, header), 24 + 2);
}
