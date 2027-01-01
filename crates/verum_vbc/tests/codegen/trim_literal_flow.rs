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

#[test]
fn split_trim_move_respects_live_reference_aliases() {
    for (live, early_exit, expect_move) in [
        (true, false, false),
        (false, false, true),
        (false, true, false),
    ] {
        let mut module = VbcModule::new("alias_flow".into());
        let mut f = FunctionDescriptor::new(module.intern_string("split_trim"));
        f.register_count = 12;
        let text = TypeRef::Concrete(TypeId::TEXT);
        let read = || I::Deref {
            dst: Reg(9),
            ref_reg: Reg(7),
        };
        // r5 owns Trim. Its last *direct* use is the clone, but r7 can
        // still read it after r6 retires, even across the loop backedge.
        f.instructions = Some(vec![
            I::TextExtended {
                sub_op: TextSubOpcode::Split as u8,
                operands: vec![3, 0, 1],
            },
            I::GetE {
                dst: Reg(4),
                arr: Reg(3),
                idx: Reg(2),
            },
            I::TextExtended {
                sub_op: TextSubOpcode::Trim as u8,
                operands: vec![5, 4, 2],
            },
            I::Ref {
                dst: Reg(6),
                src: Reg(5),
            },
            I::Mov {
                dst: Reg(7),
                src: Reg(6),
            },
            I::DropRef { src: Reg(6) },
            if live { I::Nop } else { read() },
            I::CloneTyped {
                dst: Reg(8),
                src: Reg(5),
                type_ref: text.clone(),
            },
            I::ListPush {
                list: Reg(3),
                val: Reg(8),
            },
            I::JmpIf {
                cond: Reg(10),
                offset: 3,
            },
            if live { read() } else { I::Nop },
            I::JmpIf {
                cond: Reg(11),
                offset: -1,
            },
            I::DropRef { src: Reg(7) },
            if early_exit {
                I::JmpIf {
                    cond: Reg(10),
                    offset: 2,
                }
            } else {
                I::Nop
            },
            I::DropTyped {
                src: Reg(5),
                type_ref: text.clone(),
            },
            I::DropTyped {
                src: Reg(3),
                type_ref: TypeRef::Instantiated {
                    base: TypeId::LIST,
                    args: vec![text],
                },
            },
            I::RetV,
        ]);
        module.add_function(f);
        let _ = elide_copies_and_moves(&mut module, 0, &[], None);
        let body = module.functions[0].instructions.as_deref().unwrap();
        assert_eq!(
            matches!(
                body[7],
                I::CloneTyped {
                    dst: Reg(8),
                    src: Reg(5),
                    ..
                }
            ),
            !expect_move,
            "live={live} early_exit={early_exit}: {body:?}"
        );
        if expect_move {
            assert!(matches!(
                body[7],
                I::Mov {
                    dst: Reg(8),
                    src: Reg(5)
                }
            ));
            assert!(matches!(body[8], I::LoadUnit { dst: Reg(5) }));
        }
    }
}

#[test]
fn local_ref_aliases_require_representable_destinations() {
    for dst in [Reg(2), Reg(MAX_REGS as u16)] {
        let body = [
            I::Ref {
                dst: Reg(1),
                src: Reg(0),
            },
            I::Mov { dst, src: Reg(1) },
            I::RetV,
        ];
        let facts = body.each_ref().map(|op| classify_instruction(op, 2, &[]));
        let cfg = build_cfg(&body, &facts).unwrap();
        assert!(local_ref_aliases(&body, &facts, &cfg, 0, Reg(1), 2).is_none());
    }
}
