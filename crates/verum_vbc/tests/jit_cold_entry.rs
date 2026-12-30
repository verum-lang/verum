//! T6607. Admission only. No executable mapping or target-specific code is required.
use verum_vbc::bytecode::encode_instructions_with_fixup;
use verum_vbc::instruction::{Instruction as I, Reg, RegRange};
use verum_vbc::jit::verify::{
    CalleeResolution, JitRejectReason, VerifiedScalarRegion, verify_scalar_region_with_callees,
};
use verum_vbc::module::{FunctionDescriptor, FunctionId, VbcModule};
use verum_vbc::typed_facts::TypedExecutionFacts;
use verum_vbc::types::{TypeId, TypeRef};

fn check(
    body: &[I],
    resolve: &mut dyn FnMut(FunctionId) -> CalleeResolution,
) -> Result<VerifiedScalarRegion, JitRejectReason> {
    let mut module = VbcModule::new("cold_prefix".into());
    let helper = [I::LoadSmallI { dst: Reg(0), value: 7 }, I::Ret { value: Reg(0) }];
    for (name, result, code) in [
        ("leaf", TypeId::INT, helper.as_slice()),
        ("entry", TypeId::UNIT, body),
    ] {
        let mut desc = FunctionDescriptor::new(module.intern_string(name));
        desc.id = FunctionId(module.functions.len() as u32);
        desc.return_type = TypeRef::Concrete(result);
        desc.register_count = 2;
        desc.bytecode_offset = module.bytecode.len() as u32;
        desc.bytecode_length = encode_instructions_with_fixup(code, &mut module.bytecode) as u32;
        module.add_function(desc);
    }
    let facts = TypedExecutionFacts::derive_for_module(&module);
    assert!(facts.get(FunctionId(0)).unwrap().pure_no_alloc);
    assert!(!facts.get(FunctionId(1)).unwrap().pure_no_alloc);
    verify_scalar_region_with_callees(&module, FunctionId(1), &facts, true, resolve)
}

fn call_leaf() -> I {
    I::Call {
        dst: Reg(1),
        func_id: 0,
        args: RegRange { start: Reg(0), count: 0 },
    }
}

#[test]
fn unavailable_call_ends_native_prefix_before_discovering_later_callees() {
    let body = [
        I::LoadTrue { dst: Reg(0) },
        call_leaf(),
        call_leaf(),
        I::JmpIf { cond: Reg(0), offset: -1 },
        I::DebugPrint { value: Reg(0) },
        I::RetV,
    ];
    let mut resolutions = 0;
    let result = check(&body, &mut |_| {
        resolutions += 1;
        CalleeResolution::Unavailable
    });
    assert_eq!(result.unwrap_err(), JitRejectReason::NotPureNoAlloc(FunctionId(1)));
    assert_eq!(resolutions, 1);
    let deferred = check(&body, &mut |_| CalleeResolution::DepthExceeded);
    assert!(matches!(
        deferred,
        Err(JitRejectReason::CalleeDepthExceeded { callee: FunctionId(0), .. })
    ));
}

#[test]
fn neither_terminal_arm_can_reach_the_later_backedge() {
    let body = [
        I::LoadTrue { dst: Reg(0) },
        I::JmpIf { cond: Reg(0), offset: 2 },
        I::DebugPrint { value: Reg(0) },
        I::RetV,
        call_leaf(),
        I::Jmp { offset: -1 },
    ];
    let result = check(&body, &mut |_| panic!("no path reaches the call"));
    assert_eq!(result.unwrap_err(), JitRejectReason::NotPureNoAlloc(FunctionId(1)));
}

#[test]
fn bypassing_an_early_effect_keeps_the_reachable_loop() {
    let body = [
        I::LoadTrue { dst: Reg(0) },
        I::JmpIf { cond: Reg(0), offset: 2 },
        I::DebugPrint { value: Reg(0) },
        I::LoadFalse { dst: Reg(0) },
        I::JmpIf { cond: Reg(0), offset: -1 },
        I::RetV,
    ];
    let region = check(&body, &mut |_| CalleeResolution::Unavailable).unwrap();
    assert!(region.has_backedge);
    assert!(region.instructions[2].deopt_to_tier0);
}

#[test]
fn unconditional_branch_skips_a_dead_loop_and_stops_at_dynamic_dispatch() {
    let body = [
        I::LoadSmallI { dst: Reg(0), value: 1 },
        I::Jmp { offset: 2 },
        I::Jmp { offset: -1 },
        I::CallM {
            dst: Reg(1),
            receiver: Reg(0),
            method_id: 0,
            args: RegRange { start: Reg(0), count: 0 },
        },
        call_leaf(),
        I::RetV,
    ];
    let result = check(&body, &mut |_| panic!("no native successor after CallM"));
    assert_eq!(result.unwrap_err(), JitRejectReason::NotPureNoAlloc(FunctionId(1)));
}
