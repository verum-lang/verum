//! Prove the handoff on wire PCs, independent of any runtime grant.
use super::*;
use crate::{
    bytecode::encode_instructions_with_fixup, instruction::RegRange, module::FunctionDescriptor,
};

const ROOT: Reg = Reg(5);
const LOCAL: Reg = Reg(6);
const TEXT: TypeRef = TypeRef::Concrete(TypeId::TEXT);

fn dispose() -> I {
    I::DropTyped {
        src: LOCAL,
        type_ref: TypeRef::Instantiated {
            base: TypeId::LIST,
            args: vec![TEXT],
        },
    }
}

fn publish() -> I {
    I::TextExtended {
        sub_op: TextSubOpcode::Split as u8,
        operands: vec![5, 1, 2],
    }
}

fn bind() -> I {
    I::Mov {
        dst: LOCAL,
        src: ROOT,
    }
}

fn inspect(code: &[I]) -> Maybe<DetachedSlots> {
    let mut module = VbcModule::new("direct_storage".into());
    let mut f = FunctionDescriptor::new(module.intern_string("make"));
    f.register_count = 10;
    f.id = FunctionId(0);
    f.has_source_body = true;
    f.bytecode_length = encode_instructions_with_fixup(code, &mut module.bytecode) as u32;
    module.add_function(f);
    let mut pc = 0;
    let mut resume = None;
    let mut exit = None;
    while pc < module.bytecode.len() {
        match decode_instruction(&module.bytecode, &mut pc).unwrap() {
            I::TextExtended { sub_op, .. } if sub_op == TextSubOpcode::Split as u8 => {
                resume = Some(pc as u32)
            }
            I::DropTyped { src: LOCAL, .. } if exit.is_none() => exit = Some(pc as u32),
            _ => {}
        }
    }
    let resume = resume.unwrap();
    assert!(DetachedSlots::split(&module, FunctionId(0), resume + 1, ROOT).is_none());
    assert!(DetachedSlots::split(&module, FunctionId(0), resume, LOCAL).is_none());
    let (slots, owner, drop_pc) = DetachedSlots::split(&module, FunctionId(0), resume, ROOT)?;
    assert_eq!((owner, Some(drop_pc)), (LOCAL, exit));
    Some(slots)
}

#[test]
fn split_tracks_the_sole_handoff_across_input_cleanup_and_separate_unwind() {
    for n in 0..=3 {
        let mut ops = vec![
            I::LoadUnit { dst: LOCAL },
            I::TryBegin { handler_offset: 0 },
            publish(),
        ];
        for i in 0..n {
            ops.push(I::DropTyped {
                src: Reg(i + 1),
                type_ref: TEXT,
            });
        }
        ops.extend([
            bind(),
            I::Len {
                dst: Reg(3),
                arr: LOCAL,
                type_hint: 1,
            },
            I::GetE {
                dst: Reg(4),
                arr: LOCAL,
                idx: Reg(7),
            },
            I::SetCallWitness {
                type_args: vec![TEXT],
            },
            I::CallM {
                dst: Reg(9),
                receiver: Reg(8),
                method_id: 0,
                args: RegRange::new(Reg(4), 1),
            },
            I::JmpIf {
                cond: Reg(3),
                offset: -4,
            },
            dispose(),
            I::TryEnd,
            I::RetV,
        ]);
        ops[1] = I::TryBegin {
            handler_offset: ops.len() as i32 - 1,
        };
        ops.extend([dispose(), I::RethrowException]);
        let slots = inspect(&ops).expect("one protected owner and one inert copy");
        assert!(slots.contains(ROOT) && slots.contains(LOCAL) && !slots.contains(Reg(4)));
        assert!(slots.requires_entry && slots.has_plain_arguments);
        assert_eq!(slots.constructor, None);
        *ops.last_mut().unwrap() = I::RetV;
        assert!(inspect(&ops).is_none());
    }
}

#[test]
fn split_rejects_stale_addresses_and_reads_even_on_unselected_edges() {
    for slot in [ROOT, LOCAL] {
        for loan in [
            I::RefLocal {
                dst: Reg(8),
                src: slot,
            },
            I::Ref {
                dst: Reg(8),
                src: slot,
            },
        ] {
            assert!(
                inspect(&[
                    loan,
                    I::LoadUnit { dst: Reg(8) },
                    publish(),
                    bind(),
                    dispose(),
                    I::RetV
                ])
                .is_none()
            );
        }
        for op in [
            I::Mov {
                dst: Reg(7),
                src: slot,
            },
            I::LoadUnit { dst: slot },
            I::GetE {
                dst: Reg(8),
                arr: LOCAL,
                idx: slot,
            },
            I::CallM {
                dst: Reg(9),
                receiver: slot,
                method_id: 0,
                args: RegRange::new(Reg(1), 1),
            },
            I::CallM {
                dst: Reg(9),
                receiver: Reg(8),
                method_id: 0,
                args: RegRange::new(slot, 0),
            },
            I::CallM {
                dst: Reg(9),
                receiver: Reg(8),
                method_id: 0,
                args: RegRange::new(Reg(slot.0 - 1), 2),
            },
            I::TextExtended {
                sub_op: TextSubOpcode::HasPrefix as u8,
                operands: vec![7, 4, slot.0 as u8],
            },
        ] {
            assert!(
                inspect(&[
                    publish(),
                    bind(),
                    I::JmpIf {
                        cond: Reg(3),
                        offset: 2
                    },
                    op,
                    dispose(),
                    I::RetV
                ])
                .is_none()
            );
        }
        assert!(inspect(&[publish(), bind(), dispose(), I::Ret { value: slot }]).is_none());
        assert!(
            inspect(&[
                publish(),
                bind(),
                I::TryBegin { handler_offset: 4 },
                dispose(),
                I::TryEnd,
                I::RetV,
                I::Mov {
                    dst: Reg(9),
                    src: slot
                },
                I::RethrowException
            ])
            .is_none()
        );
    }
}

#[test]
fn split_denies_reentry_missing_or_mistyped_cleanup() {
    assert!(
        inspect(&[
            publish(),
            bind(),
            I::JmpIf {
                cond: Reg(3),
                offset: -2
            },
            dispose(),
            I::RetV
        ])
        .is_none()
    );
    assert!(
        inspect(&[
            publish(),
            bind(),
            I::JmpIf {
                cond: Reg(3),
                offset: 2
            },
            dispose(),
            I::RetV
        ])
        .is_none()
    );
    assert!(
        inspect(&[
            publish(),
            bind(),
            I::DropTyped {
                src: LOCAL,
                type_ref: TEXT
            },
            I::RetV
        ])
        .is_none()
    );
    assert!(inspect(&[publish(), bind(), dispose(), I::Jmp { offset: -1 }]).is_none());
}

#[test]
fn direct_text_comparisons_must_be_disjoint_from_both_slots() {
    for op in [TextSubOpcode::Eq, TextSubOpcode::Cmp] {
        let accepts = |operands| {
            inspect(&[
                publish(),
                bind(),
                I::TextExtended {
                    sub_op: op as u8,
                    operands,
                },
                dispose(),
                I::RetV,
            ])
            .is_some()
        };
        assert!(accepts(vec![3, 1, 2]));
        for reg in [ROOT, LOCAL] {
            for i in 0..3 {
                let mut operands = vec![3, 1, 2];
                operands[i] = reg.0 as u8;
                assert!(!accepts(operands));
            }
        }
    }
}
