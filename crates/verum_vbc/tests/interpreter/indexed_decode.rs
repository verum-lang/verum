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

#[test]
fn indexed_query_requires_two_canonical_registers_in_the_frame() {
    for payload in [
        &[0x80, 1, 2][..],
        &[1, 0x80, 2],
        &[1, 0x80],
        &[1, 3],
        &[3, 1],
        &[1, 2, 0],
    ] {
        let mut bytes = Default::default();
        encode_instruction(
            &I::TextExtended {
                sub_op: TextSubOpcode::Capacity as u8,
                operands: payload.to_vec(),
            },
            &mut bytes,
        );
        assert!(
            Decode {
                bytes: &bytes,
                pc: 0,
                slots: 3
            }
            .node()
            .is_none()
        );
    }
}

#[test]
fn indexed_query_rechecks_the_current_wide_slot_and_matches_wire_errors() {
    use crate::{
        FunctionDescriptor,
        bytecode::encode_instructions_with_fixup,
        instruction::CompareOp,
        interpreter::{
            InterpreterConfig, InterpreterImage,
            dispatch_table::{DISPATCH_TABLE, validate_frame_parameter_convention},
        },
        module::{FunctionId, VbcModule},
        serialize::serialize_module,
    };

    // GetE writes a different receiver on each visit. Read it before
    // replacing that same wide slot with a scalar, including on a cache hit.
    const ITEM: Reg = Reg(129);
    const SLOTS: u16 = 130;
    for (op, empty, reserved) in [
        (
            TextSubOpcode::ByteLen,
            Value::from_i64(0),
            Value::from_i64(4),
        ),
        (
            TextSubOpcode::Capacity,
            Value::from_i64(0),
            Value::from_i64(19),
        ),
        (
            TextSubOpcode::IsEmpty,
            Value::from_bool(true),
            Value::from_bool(false),
        ),
    ] {
        let mut module = VbcModule::new("indexed_query".into());
        let mut f = FunctionDescriptor::new(module.intern_string("read"));
        f.id = FunctionId(0);
        f.register_count = SLOTS;
        f.return_type = TypeRef::Concrete(if op == TextSubOpcode::IsEmpty {
            TypeId::BOOL
        } else {
            TypeId::INT
        });
        let mut operands = Default::default();
        encoding::encode_reg(ITEM, &mut operands);
        encoding::encode_reg(ITEM, &mut operands);
        encode_instructions_with_fixup(
            &[
                I::Len {
                    dst: Reg(2),
                    arr: Reg(1),
                    type_hint: 1,
                },
                I::CmpI {
                    op: CompareOp::Lt,
                    dst: Reg(3),
                    a: Reg(0),
                    b: Reg(2),
                },
                I::JmpNot {
                    cond: Reg(3),
                    offset: 5,
                },
                I::GetE {
                    dst: ITEM,
                    arr: Reg(1),
                    idx: Reg(0),
                },
                I::TryBegin { handler_offset: 3 },
                I::TextExtended {
                    sub_op: op as u8,
                    operands,
                },
                I::TryEnd,
                I::Ret { value: ITEM },
            ],
            &mut module.bytecode,
        );
        f.bytecode_length = module.bytecode.len() as u32;
        module.add_function(f);
        module.header.function_table_count = 1;
        let bytes = serialize_module(&module).unwrap();
        let make = || {
            let mut vm = InterpreterImage::decode(&bytes)
                .unwrap()
                .instantiate(InterpreterConfig::default())
                .unwrap();
            let s = &mut vm.state;
            assert!(!s.transient.enter(0, &s.module));
            s.call_stack
                .push_frame(FunctionId(0), SLOTS, 0, Reg(0))
                .unwrap();
            s.registers.push_frame(SLOTS);
            validate_frame_parameter_convention(s).unwrap();
            s.config.count_instructions = false;
            let text = s.heap.alloc_text_with_capacity(b"a\0bc", 19).unwrap();
            let list = vm
                .alloc_list(&[
                    Value::from_small_string("").unwrap(),
                    Value::from_ptr(text.as_ptr().cast::<u8>()),
                    Value::from_i64(-1),
                ])
                .unwrap();
            vm.state.set_reg(Reg(1), list);
            vm
        };
        let (mut fast, mut wire) = (make(), make());
        let code = fast.state.module.clone();
        let step = |s: &mut InterpreterState| {
            let opcode = s.module.bytecode[s.pc() as usize];
            s.set_pc(s.pc() + 1);
            s.global_instruction_count += 1;
            DISPATCH_TABLE[opcode as usize](s)
        };
        for (index, expected) in [(0, empty), (1, reserved), (2, Value::from_i64(-1))] {
            let (a, b) = (&mut fast.state, &mut wire.state);
            for s in [&mut *a, &mut *b] {
                s.set_pc(0);
                s.set_reg(Reg(0), Value::from_i64(index));
            }
            a.global_instruction_count += 1;
            let (at, opcode, actual) = run(a, &code.bytecode, 0).unwrap();
            for _ in 0..5 {
                assert!(matches!(step(b), Ok(DispatchResult::Continue)));
            }
            let query_pc = b.pc() as usize;
            let reference = step(b);
            assert_eq!(a.pc(), b.pc());
            assert_eq!(a.global_instruction_count, b.global_instruction_count);
            assert_eq!(a.get_reg(ITEM).to_bits(), expected.to_bits());
            assert_eq!(a.get_reg(ITEM).to_bits(), b.get_reg(ITEM).to_bits());
            assert_eq!(a.call_stack.current().unwrap().operand_end, u32::MAX);
            assert_eq!(a.exception_handlers.len(), 1);
            assert_eq!(
                a.exception_handlers.peek().unwrap().handler_pc,
                b.exception_handlers.peek().unwrap().handler_pc,
            );
            if index == 2 {
                assert_eq!((at, opcode), (query_pc, Opcode::TextExtended));
                let (Err(error), Err(ordinary)) = (actual, reference) else {
                    panic!("invalid receiver must fail at the query");
                };
                assert_eq!(error.to_string(), ordinary.to_string());
            } else {
                assert!(matches!(actual, Ok(DispatchResult::Continue)));
                assert!(matches!(reference, Ok(DispatchResult::Continue)));
                for s in [a, b] {
                    assert!(matches!(step(s), Ok(DispatchResult::Continue)));
                    assert_eq!(s.exception_handlers.len(), 0);
                }
            }
        }
    }
}
