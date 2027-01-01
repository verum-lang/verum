//! Empty incoming facts do not make a CFG node unreachable.
use super::*;
use crate::instruction::Instruction as I;

#[test]
fn trim_join_keeps_a_literal_from_an_initially_empty_path() {
    // The first instruction leaves the literal set empty. At the merge,
    // either an ordinary literal or the independent result of Trim reaches
    // r1. A later Trim always makes a fresh owner even on the literal arm.
    let trim = || I::TextExtended {
        sub_op: TextSubOpcode::Trim as u8,
        operands: [1, 2, 3].into(),
    };
    let body = [
        I::LoadFalse { dst: Reg(0) },
        I::LoadK {
            dst: Reg(2),
            const_id: 0,
        },
        I::LoadI {
            dst: Reg(3),
            value: 0,
        },
        I::JmpIf {
            cond: Reg(0),
            offset: 3,
        },
        I::LoadK {
            dst: Reg(1),
            const_id: 0,
        },
        I::Jmp { offset: 2 },
        trim(),
        I::DropTyped {
            src: Reg(1),
            type_ref: TypeRef::Concrete(TypeId::TEXT),
        },
        trim(),
        I::Ret { value: Reg(1) },
    ];
    let facts = body
        .each_ref()
        .map(|op| classify_instruction(op, 4, &[ConstantEntry::String(0)]));
    let cfg = build_cfg(&body, &facts).unwrap();
    let before = compute_may_be_literal(&body, &facts, &cfg, 0).unwrap();
    assert!(before[7].contains(Reg(1)));
    assert!(!before[9].contains(Reg(1)));
}
