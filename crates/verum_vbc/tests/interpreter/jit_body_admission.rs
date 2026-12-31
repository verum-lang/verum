//! Whole-body admission cannot decide OSR, frame validation or retry policy.
use super::*;
use crate::{
    bytecode::encode_instructions_with_fixup,
    instruction::{CompareOp, Instruction as I, UnaryIntOp},
    module::FunctionDescriptor,
    types::{TypeId, TypeRef},
};

const ENTRY: FunctionId = FunctionId(0);

fn image(has_loop: bool) -> Arc<VbcModule> {
    let mut m = VbcModule::new("body_admission".into());
    let mut f = FunctionDescriptor::new(m.intern_string("count"));
    f.id = ENTRY;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    f.register_count = 3;
    let mut code = List::from_iter([
        I::NewList {
            dst: Reg(2),
            capacity_hint: 0,
        },
        I::LoadI {
            dst: Reg(0),
            value: 0,
        },
        I::LoadI {
            dst: Reg(1),
            value: 4,
        },
    ]);
    if has_loop {
        code.extend([
            I::JmpCmp {
                op: CompareOp::Ge,
                a: Reg(0),
                b: Reg(1),
                offset: 3,
            },
            I::UnaryI {
                op: UnaryIntOp::Inc,
                dst: Reg(0),
                src: Reg(0),
            },
            I::Jmp { offset: -2 },
        ]);
    }
    code.push(I::Ret { value: Reg(0) });
    f.bytecode_length = encode_instructions_with_fixup(&code, &mut m.bytecode) as u32;
    m.add_function(f);
    m.header.function_table_count = 1;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    Arc::new(m)
}

fn unmetered(m: &Arc<VbcModule>) -> InterpreterState {
    let mut state = InterpreterState::new(m.clone());
    state.config.max_instructions = 0;
    state.config.timeout_ms = 0;
    state.config.cancel_flag = None;
    state
}

#[test]
fn only_same_image_and_mode_can_decline_both_entry_attempts() {
    for has_loop in [false, true] {
        let m = image(has_loop);
        let copy = Arc::new((*m).clone());
        let state = unmetered(&m);
        let mut cache = JitCache::new(&m, 1);
        for metered in [false, true, false] {
            cache.select_metering(metered);
            assert!(!cache.declined_body(&m, ENTRY, metered));
            assert!(cache.get_or_compile(&m, ENTRY).is_none());
            assert!(cache.declined_body(&m, ENTRY, metered));
            assert!(cache.may_have_osr_at(&m, ENTRY, 0));
            assert_eq!(cache.skip_direct_entry(&state, ENTRY), !metered);
            assert!(!cache.declined_body(&m, ENTRY, !metered));
            assert!(!cache.declined_body(&copy, ENTRY, metered));
            assert!(!cache.declined_body(&m, FunctionId(1), metered));
            #[cfg(feature = "portable_loops")]
            assert!(!cache.declined_function(&m, ENTRY));

            let loops = verify::verify_osr_loop_regions(&m, ENTRY, &m.typed_facts);
            assert_eq!(loops.len(), usize::from(has_loop));
            let head = loops.first().map_or(0, |l| l.entry_pc);
            let entered = cache.get_or_compile_osr_loop(&m, ENTRY, head).is_some();
            if host_supports_native_jit() {
                assert_eq!(entered, has_loop);
            }
            assert_eq!(cache.may_have_osr_at(&m, ENTRY, head), entered);
            assert!(cache.declined_body(&m, ENTRY, metered));
            #[cfg(feature = "portable_loops")]
            assert_eq!(cache.declined_function(&m, ENTRY), !entered);
        }
    }
}

#[test]
fn direct_entry_respects_live_poll_limits_before_an_uncached_call() {
    let m = image(false);
    let mut state = unmetered(&m);
    let cache = JitCache::new(&m, 1);
    assert!(!cache.skip_direct_entry(&state, ENTRY));
    state.config.max_instructions = 1;
    assert!(cache.skip_direct_entry(&state, ENTRY));
    state.config.max_instructions = 0;
    state.config.timeout_ms = 1;
    assert!(cache.skip_direct_entry(&state, ENTRY));
    state.config.timeout_ms = 0;
    state.config.cancel_flag = Some(Arc::new(std::sync::atomic::AtomicBool::new(false)));
    assert!(cache.skip_direct_entry(&state, ENTRY));
    state.config.cancel_flag = None;
    state.global_instruction_count = u64::MAX - NATIVE_FUEL;
    assert!(cache.skip_direct_entry(&state, ENTRY));
    state.global_instruction_count -= 1;
    assert!(!cache.skip_direct_entry(&state, ENTRY));
}
