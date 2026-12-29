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
