use super::{Function, I, Reg, VbcModule, last_use};
use crate::{bytecode::encode_instructions_with_fixup, instruction::CbgrSubOpcode};

#[test]
fn indexed_step_rejects_a_hidden_capture_prefix_before_arguments() {
    let mut module = VbcModule::new("capture".into());
    let mut caller = Function::new(module.intern_string("consume"));
    let producer = Function::new(module.intern_string("produce"));
    caller.register_count = 7;
    caller.params.resize_with(2, Default::default);
    let start = module.bytecode.len();
    let result = Reg(3);
    let body = [
        I::IsVar {
            dst: Reg(4),
            value: result,
            tag: 0,
        },
        I::JmpIf {
            cond: Reg(4),
            offset: 3,
        },
        I::GetVariantData {
            dst: Reg(5),
            variant: result,
            field: 0,
        },
        I::CbgrExtended {
            sub_op: CbgrSubOpcode::RefListElement as u8,
            operands: vec![6, 1, 5, 1],
        },
        I::Ret { value: Reg(5) },
    ];
    caller.bytecode_offset = start as u32;
    caller.bytecode_length = encode_instructions_with_fixup(&body, &mut module.bytecode) as u32;
    let accepted = |f: &Function| last_use(&module, f, &producer, 0, result, 1, 1).is_some();
    assert!(accepted(&caller));
    // With a closure environment and one explicit argument, captures live
    // in r0..r2 and the first argument is r3, despite params.len() == 2.
    caller.closure_capture_count = Some(3);
    assert!(!accepted(&caller));
    caller.closure_capture_count = Some(0);
    assert!(!accepted(&caller));
}

#[test]
fn a_wider_field_cannot_authorize_a_field_zero_projection() {
    let mut module = VbcModule::new("projection".into());
    let mut caller = Function::new(module.intern_string("consume"));
    let producer = Function::new(module.intern_string("produce"));
    caller.register_count = 4;
    let result = Reg(1);
    let body = |field| [
        I::IsVar { dst: Reg(2), value: result, tag: 0 },
        I::JmpIf { cond: Reg(2), offset: 1 },
        I::GetVariantData { dst: Reg(3), variant: result, field },
        I::Ret { value: Reg(3) },
    ];
    let projection = |m: &VbcModule, f: &Function| {
        last_use(m, f, &producer, 0, result, 1, 1).and_then(|plan| plan.projection)
    };
    caller.bytecode_length = encode_instructions_with_fixup(&body(0), &mut module.bytecode) as u32;
    assert_eq!(projection(&module, &caller), Some(Reg(3)));

    // Relocate the branch for a five-byte index before changing just its
    // top byte. The same jump still reaches the return instruction.
    module.bytecode.clear();
    caller.bytecode_length =
        encode_instructions_with_fixup(&body(1 << 28), &mut module.bytecode) as u32;
    let high = module.bytecode.len() - 3;
    assert_eq!(module.bytecode[high], 1);
    module.bytecode[high] = 0x10;
    assert_eq!(projection(&module, &caller), None);
}

#[test]
fn view_proof_decodes_all_and_only_canonical_span_operands() {
    use super::{Step, Vocabulary};
    use crate::instruction::MemSubOpcode::{BytesCmp, BytesFindByte};

    for (op, regs) in [
        (BytesFindByte, &[0, 1, 2, 3, 4][..]),
        (BytesCmp, &[0, 1, 2, 3, 4, 5, 6][..]),
    ] {
        let decode = |bytes: &[u8], width, kind| {
            let op = I::MemExtended {
                sub_op: op.to_byte(),
                operands: bytes.to_vec(),
            };
            Step::decode(0, 3 + bytes.len(), &op, width, kind)
        };
        let width = regs.len() as u16;
        let step = decode(regs, width, Vocabulary::Views).unwrap();
        assert_eq!(step.writes, Some(Reg(0)));
        assert!(!step.operand(Reg(0)));
        for src in 1..width {
            assert!(step.operand(Reg(src)));
        }
        for other in [
            Vocabulary::Ordinary,
            Vocabulary::Detached,
            Vocabulary::LastUse,
            Vocabulary::Iteration,
        ] {
            assert!(decode(regs, width, other).is_none());
        }
        // In particular, the last operands exceed a three-read instruction.
        assert!(decode(regs, width - 1, Vocabulary::Views).is_none());
        let short = &regs[..regs.len() - 1];
        assert!(decode(short, width, Vocabulary::Views).is_none());
        let mut extra = regs.to_vec();
        extra.push(0);
        assert!(decode(&extra, width, Vocabulary::Views).is_none());
        let mut wide = short.to_vec();
        wide.extend([0x80, 1]);
        assert!(decode(&wide, width, Vocabulary::Views).is_none());
        wide[short.len()] = 0x81;
        assert!(
            decode(&wide, 258, Vocabulary::Views)
                .unwrap()
                .operand(Reg(257))
        );
    }
    let unrelated = I::MemExtended {
        sub_op: 0xff,
        operands: vec![0, 1, 2, 3, 4],
    };
    assert!(Step::decode(0, 8, &unrelated, 5, Vocabulary::Views).is_none());
}
