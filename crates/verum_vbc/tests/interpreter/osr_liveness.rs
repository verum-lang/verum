//! Per-instruction liveness and register kinds at OSR boundaries.
use super::{
    MAX_JIT_REGISTERS, ScalarSlotKind as K, compute_function_liveness, verify_osr_loop_regions,
};
use crate::{
    bytecode::encode_instructions_with_fixup,
    instruction::{BinaryIntOp, CompareOp, Instruction as I, Reg},
    module::{FunctionDescriptor, FunctionId, VbcModule},
    typed_facts::TypedExecutionFacts,
    types::{TypeId, TypeRef},
};
use verum_common::Map;

#[test]
fn backedge_propagates_only_its_successors_across_passes() {
    // PC 3 reaches the uses at PC 0 on the second backwards pass. Neither
    // of its adjacent returns is a successor, even on later passes.
    let decoded = [
        (
            0,
            1,
            I::JmpIf {
                cond: Reg(0),
                offset: 2,
            },
        ),
        (1, 2, I::Ret { value: Reg(1) }),
        (2, 3, I::Ret { value: Reg(2) }),
        (3, 4, I::Jmp { offset: -4 }),
        (4, 5, I::Ret { value: Reg(3) }),
    ];
    let targets = [Some(3), None, None, Some(0), None];
    let live = compute_function_liveness(&decoded, &Map::new(), &targets, 4);
    assert_eq!(live[0], [true, true, false, false]);
    assert_eq!(live[1], [false, true, false, false]);
    assert_eq!(live[2], [false, false, true, false]);
    assert_eq!(live[3], live[0]);
    assert_eq!(live[4], [false, false, false, true]);
}

#[test]
fn a_reused_temporary_has_separate_kinds_and_no_live_in() {
    let temp = Reg(MAX_JIT_REGISTERS - 1);
    let high = usize::from(temp.0);
    for valid in [true, false] {
        let mut module = VbcModule::new("osr_liveness".into());
        let mut f = FunctionDescriptor::new(module.intern_string("advance"));
        f.id = FunctionId(0);
        f.register_count = MAX_JIT_REGISTERS;
        f.return_type = TypeRef::Concrete(TypeId::INT);
        let body = [
            I::LoadI {
                dst: Reg(0),
                value: 0,
            },
            I::LoadI {
                dst: Reg(1),
                value: 3,
            },
            I::JmpCmp {
                op: CompareOp::Ge,
                a: Reg(0),
                b: Reg(1),
                offset: 6,
            },
            I::LoadTrue { dst: temp },
            I::Not {
                dst: temp,
                src: temp,
            },
            if valid {
                I::LoadI {
                    dst: temp,
                    value: 1,
                }
            } else {
                I::Nop
            },
            I::BinaryI {
                op: BinaryIntOp::Add,
                dst: Reg(0),
                a: Reg(0),
                b: temp,
            },
            I::Jmp { offset: -5 },
            I::Ret { value: Reg(0) },
        ];
        f.bytecode_length = encode_instructions_with_fixup(&body, &mut module.bytecode) as u32;
        let id = module.add_function(f);
        module.header.function_table_count = 1;
        module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
        assert!(module.typed_facts.get(id).is_some());
        let loops = verify_osr_loop_regions(&module, id, &module.typed_facts);
        if !valid {
            // The missing second definition leaves a Bool at the integer add.
            assert!(loops.is_empty());
            continue;
        }
        assert_eq!(loops.len(), 1);
        let plan = &loops[0];
        assert_eq!(plan.live_in_scalars.as_slice(), &[(0, K::Int), (1, K::Int)]);
        let region = &plan.region;
        assert_eq!(region.slot_kinds[high], K::Dead);
        assert_eq!(region.slot_kinds_at_pc(plan.entry_pc)[high], K::Unknown);
        assert_eq!(region.instructions[2].in_slot_kinds[high], K::Bool);
        assert_eq!(region.instructions[4].in_slot_kinds[high], K::Int);
        assert_eq!(region.slot_kinds_at_pc(plan.exit_pcs[0])[high], K::Unknown);
    }
}
