//! Cold decoding must leave an incomplete node to the wire handler.
use super::*;
use crate::{Instruction as I, bytecode::encode_instruction};

#[test]
fn indexed_header_never_links_partial_operands_or_crosses_an_envelope() {
    for instruction in [
        I::TryBegin { handler_offset: -2 },
        I::CloneTyped {
            dst: Reg(1),
            src: Reg(2),
            type_ref: TypeRef::Concrete(TypeId::TEXT),
        },
        I::TextExtended {
            sub_op: TextSubOpcode::ByteLen as u8,
            operands: vec![1, 2],
        },
    ] {
        let mut bytes = Default::default();
        encode_instruction(&instruction, &mut bytes);
        for end in 0..=bytes.len() {
            let mut d = Decode {
                bytes: &bytes[..end],
                pc: 0,
                slots: 3,
            };
            assert_eq!(d.node().is_some(), end == bytes.len());
        }
    }

    // A following byte could complete the missing source register but
    // belongs to another instruction. Surplus payloads also stay on wire.
    for size in [0, 1, 2, 3] {
        let bytes = [
            Opcode::TextExtended as u8,
            TextSubOpcode::ByteLen as u8,
            size,
            1,
            2,
            0,
        ];
        let mut d = Decode {
            bytes: &bytes,
            pc: 0,
            slots: 3,
        };
        assert_eq!(d.node().is_some(), size == 2);
        assert_eq!(d.pc, 3 + usize::from(size));
    }
    let mut d = Decode {
        bytes: &[Opcode::TryEnd as u8],
        pc: 0,
        slots: 3,
    };
    assert!(d.node().is_none());
}

#[test]
fn indexed_trim_checks_the_whole_payload_and_all_three_registers() {
    for (payload, valid) in [
        (&[0, 1, 2][..], true),
        (&[0, 1], false),
        (&[0, 1, 2, 0], false),
        (&[0, 1, 3], false),
        (&[3, 1, 2], false),
        (&[0, 3, 2], false),
        (&[0x80, 0, 1, 2], false),
    ] {
        let mut bytes = Default::default();
        encode_instruction(
            &I::TextExtended {
                sub_op: TextSubOpcode::Trim as u8,
                operands: payload.to_vec(),
            },
            &mut bytes,
        );
        for end in 0..=bytes.len() {
            let mut d = Decode {
                bytes: &bytes[..end],
                pc: 0,
                slots: 3,
            };
            assert_eq!(
                matches!(d.node().map(|n| n.action), Some(Action::Trim(_))),
                valid && end == bytes.len()
            );
        }
    }
}

#[test]
fn indexed_trim_mode_keeps_the_signed_byte_and_stops_on_short_input() {
    for n in [i8::MIN, -1, 0, 1, 2, 3, i8::MAX] {
        let bytes = [
            Opcode::LoadSmallI as u8,
            1,
            n as u8,
            Opcode::TextExtended as u8,
        ];
        for end in 0..=bytes.len() {
            let mut d = Decode {
                bytes: &bytes[..end],
                pc: 0,
                slots: 2,
            };
            let result = d.node();
            if end < 3 {
                assert!(result.is_none());
            } else {
                let Node {
                    action: Action::Literal(Reg(1), value),
                    end: 3,
                    ..
                } = result.unwrap()
                else {
                    panic!("small signed constant")
                };
                assert_eq!(value.as_i64(), i64::from(n));
                assert_eq!(d.pc, 3);
            }
        }
    }
}
