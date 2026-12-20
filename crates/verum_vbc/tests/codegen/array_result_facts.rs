//! Producer-proof safety controls, including malformed geometry and wide registers.
use super::{ArrayResultFact, ArrayResultFacts};
use crate::encoding::encode_reg;
use crate::instruction::{Instruction, MemSubOpcode, Reg};

fn allocation(dst: Reg, count: Reg, init: Reg, geometry: Option<u8>) -> Instruction {
    // The canonical wire encoder and MemExtended operand API take this buffer.
    let mut operands = vec![];
    encode_reg(dst, &mut operands);
    encode_reg(count, &mut operands);
    if let Some(encoded) = geometry {
        operands.push(encoded);
    }
    encode_reg(init, &mut operands);
    Instruction::MemExtended {
        sub_op: if geometry.is_some() {
            MemSubOpcode::NewTypedArray
        } else {
            MemSubOpcode::NewByteArray
        }
        .to_byte(),
        operands,
    }
}

#[test]
fn canonical_wide_registers_and_empty_allocations_carry_exact_geometry() {
    for (count, geometry, width, float) in [
        (0, None, 1, false),
        (3, Some(4), 4, false),
        (2, Some(0x88), 8, true),
    ] {
        let mut facts = ArrayResultFacts::default();
        facts.observe(&Instruction::LoadI {
            dst: Reg(128),
            value: count,
        });
        facts.observe(&allocation(Reg(270), Reg(128), Reg(257), geometry));
        facts.observe(&Instruction::Mov {
            dst: Reg(300),
            src: Reg(270),
        });
        assert_eq!(
            facts.get(Reg(300)),
            Some(ArrayResultFact::Packed {
                width,
                float,
                count: count as u64
            })
        );
    }
}

#[test]
fn unsupported_float_geometry_cannot_authorize_a_packed_load() {
    for encoded in [0x81, 0x82, 0, 3, 16] {
        let mut facts = ArrayResultFacts::default();
        facts.observe(&Instruction::LoadI {
            dst: Reg(128),
            value: 2,
        });
        facts.observe(&allocation(Reg(270), Reg(128), Reg(257), Some(encoded)));
        assert_eq!(facts.get(Reg(270)), None, "geometry {encoded:#x}");
    }
}

#[test]
fn truncated_and_trailing_operands_cannot_authorize_storage() {
    for truncated in [true, false] {
        let mut facts = ArrayResultFacts::default();
        facts.observe(&Instruction::LoadI {
            dst: Reg(128),
            value: 2,
        });
        let mut instruction = allocation(Reg(270), Reg(128), Reg(257), None);
        if let Instruction::MemExtended { operands, .. } = &mut instruction {
            if truncated {
                operands.pop();
            } else {
                operands.push(0);
            }
        }
        facts.observe(&instruction);
        assert_eq!(facts.get(Reg(270)), None);
    }
}

#[test]
fn unknown_counts_overwrites_and_control_flow_discard_proof() {
    for count in [-1, i64::MAX] {
        let mut facts = ArrayResultFacts::default();
        facts.observe(&Instruction::LoadI {
            dst: Reg(128),
            value: count,
        });
        facts.observe(&allocation(Reg(270), Reg(128), Reg(257), Some(8)));
        assert_eq!(facts.get(Reg(270)), None);
    }
    let mut facts = ArrayResultFacts::default();
    facts.observe(&Instruction::LoadI {
        dst: Reg(128),
        value: 2,
    });
    facts.observe(&allocation(Reg(270), Reg(128), Reg(257), None));
    facts.observe(&Instruction::LoadTrue { dst: Reg(270) });
    assert_eq!(facts.get(Reg(270)), None);
    facts.observe(&Instruction::LoadTrue { dst: Reg(128) });
    facts.observe(&allocation(Reg(270), Reg(128), Reg(257), None));
    assert_eq!(facts.get(Reg(270)), None);
    facts.observe(&Instruction::LoadI {
        dst: Reg(128),
        value: 2,
    });
    facts.observe(&allocation(Reg(270), Reg(128), Reg(257), None));
    facts.observe(&Instruction::Jmp { offset: 0 });
    assert_eq!(facts.get(Reg(270)), None);
}

#[test]
fn drop_glue_cannot_preserve_other_storage_proofs() {
    let mut facts = ArrayResultFacts::default();
    facts.observe(&Instruction::LoadI {
        dst: Reg(128),
        value: 2,
    });
    facts.observe(&allocation(Reg(270), Reg(128), Reg(257), None));
    facts.observe(&Instruction::DropRef { src: Reg(1) });
    assert_eq!(facts.get(Reg(270)), None);
}

#[test]
fn a_list_backed_array_copy_forgets_unrelated_facts_when_its_element_can_run_code() {
    use crate::types::{TypeId, TypeRef};
    for (element, keep_count) in [(TypeId::U16, true), (TypeId(TypeId::FIRST_USER), false)] {
        let mut facts = ArrayResultFacts::default();
        facts.observe(&Instruction::LoadI { dst: Reg(0), value: 2 });
        facts.observe(&Instruction::NewList { dst: Reg(1), capacity_hint: 2 });
        assert!(facts.observe(&Instruction::CloneTyped {
            dst: Reg(2),
            src: Reg(1),
            type_ref: TypeRef::Array { element: Box::new(TypeRef::Concrete(element)), length: 2 },
        }));
        assert_eq!(facts.get(Reg(2)), Some(ArrayResultFact::List));
        assert_eq!(facts.get(Reg(0)), keep_count.then_some(ArrayResultFact::Integer(2)));
    }
}

#[test]
fn primitive_copy_and_drop_only_update_the_affected_register() {
    use crate::types::{TypeId, TypeRef};
    let mut facts = ArrayResultFacts::default();
    let count = Reg(10);
    let packed = Reg(11);
    let scratch = Reg(12);
    let scalar = TypeRef::Concrete(TypeId::I16);
    facts.observe(&Instruction::LoadSmallI { dst: count, value: 3 });
    facts.observe(&allocation(packed, count, Reg(0), Some(2)));
    let geometry = facts.get(packed).unwrap();
    for dst in [count, scratch] {
        assert!(facts.observe(&Instruction::CloneTyped { dst, src: count, type_ref: scalar.clone() }));
        assert_eq!(facts.get(dst), Some(ArrayResultFact::Integer(3)));
    }
    assert!(facts.observe(&Instruction::CloneTyped { dst: scratch, src: packed, type_ref: scalar.clone() }));
    assert_eq!(facts.get(scratch), None);
    assert!(facts.observe(&Instruction::DropTyped { src: count, type_ref: scalar }));
    assert_eq!(facts.get(count), None);
    assert_eq!(facts.get(packed), Some(geometry));
    for owner in [TypeId::TEXT, TypeId(TypeId::FIRST_USER)] {
        for op in [
            Instruction::CloneTyped { dst: scratch, src: count, type_ref: TypeRef::Concrete(owner) },
            Instruction::DropTyped { src: count, type_ref: TypeRef::Concrete(owner) },
        ] {
            let mut probe = facts.clone();
            assert!(!probe.observe(&op));
            assert_eq!(probe.get(packed), None);
        }
    }
}

#[test]
fn completed_body_summary_distinguishes_list_and_packed_returns() {
    use super::straight_line_array_return;
    let list = [
        Instruction::NewList {
            dst: Reg(270),
            capacity_hint: 2,
        },
        Instruction::Mov {
            dst: Reg(300),
            src: Reg(270),
        },
        Instruction::Ret { value: Reg(300) },
    ];
    let packed = [
        Instruction::LoadI {
            dst: Reg(128),
            value: 2,
        },
        allocation(Reg(270), Reg(128), Reg(257), None),
        Instruction::Mov {
            dst: Reg(300),
            src: Reg(270),
        },
        Instruction::Ret { value: Reg(300) },
    ];
    assert_eq!(
        straight_line_array_return(&list),
        Some(ArrayResultFact::List)
    );
    assert_eq!(
        straight_line_array_return(&packed),
        Some(ArrayResultFact::Packed {
            width: 1,
            float: false,
            count: 2,
        })
    );
}

#[test]
fn parameter_unknown_call_and_mixed_returns_have_no_storage_summary() {
    use super::straight_line_array_return;
    assert_eq!(straight_line_array_return(&[]), None);
    assert_eq!(
        straight_line_array_return(&[Instruction::Ret { value: Reg(0) }]),
        None
    );
    assert_eq!(
        straight_line_array_return(&[
            Instruction::Call {
                dst: Reg(2),
                func_id: 31,
                args: crate::instruction::RegRange {
                    start: Reg(0),
                    count: 0
                }
            },
            Instruction::Ret { value: Reg(2) },
        ]),
        None
    );
    assert_eq!(
        straight_line_array_return(&[
            Instruction::JmpIf {
                cond: Reg(0),
                offset: 3
            },
            Instruction::NewList {
                dst: Reg(1),
                capacity_hint: 2
            },
            Instruction::Ret { value: Reg(1) },
            Instruction::LoadI {
                dst: Reg(128),
                value: 2
            },
            allocation(Reg(270), Reg(128), Reg(257), None),
            Instruction::Ret { value: Reg(270) },
        ]),
        None
    );
}

#[test]
fn only_the_rethrow_edge_can_be_excluded_from_a_return_storage_summary() {
    use super::{ArrayResultFact, straight_line_array_return};
    use crate::types::{TypeId, TypeRef};
    let scope = [
        Instruction::NewList { dst: Reg(0), capacity_hint: 2 },
        Instruction::TryBegin { handler_offset: 4 },
        Instruction::Mov { dst: Reg(1), src: Reg(0) },
        Instruction::TryEnd,
        Instruction::Jmp { offset: 3 },
        Instruction::DropTyped { src: Reg(0), type_ref: TypeRef::instantiated(TypeId::LIST, [TypeRef::Concrete(TypeId::U8)]) },
        Instruction::RethrowException,
        Instruction::Ret { value: Reg(1) },
    ];
    assert_eq!(straight_line_array_return(&scope), Some(ArrayResultFact::List));
    let mut nested = vec![scope[0].clone(), Instruction::TryBegin { handler_offset: 9 }];
    nested.extend_from_slice(&scope[1..7]);
    nested.extend_from_slice(&scope[3..]);
    assert_eq!(straight_line_array_return(&nested), Some(ArrayResultFact::List));
    nested[2] = Instruction::TryBegin { handler_offset: 8 };
    assert_eq!(straight_line_array_return(&nested), None);
    for (pc, replacement) in [
        (1, Instruction::TryBegin { handler_offset: 5 }),
        (1, Instruction::TryBegin { handler_offset: -1 }),
        (3, Instruction::Nop),
        (4, Instruction::Jmp { offset: 2 }),
        (4, Instruction::Jmp { offset: -2 }),
        (5, Instruction::Mov { dst: Reg(1), src: Reg(0) }),
        (6, Instruction::Ret { value: Reg(0) }),
        (6, Instruction::Jmp { offset: 1 }),
    ] {
        let mut body = scope.clone();
        body[pc] = replacement;
        assert_eq!(straight_line_array_return(&body), None, "{body:?}");
    }
}

#[test]
fn unknown_flow_before_a_later_allocation_cannot_establish_a_body_summary() {
    use super::straight_line_array_return;
    for prefix in [
        Instruction::CtxProvide {
            ctx_type: 1,
            value: Reg(0),
            body_offset: 4,
        },
        Instruction::Guard {
            reg: Reg(0),
            expected_type: 1,
            deopt_offset: 4,
        },
    ] {
        assert_eq!(
            straight_line_array_return(&[
                prefix,
                Instruction::LoadI {
                    dst: Reg(128),
                    value: 2
                },
                allocation(Reg(270), Reg(128), Reg(257), None),
                Instruction::Ret { value: Reg(270) },
            ]),
            None
        );
    }
}

#[test]
fn opaque_calls_clear_prior_storage_and_lengths_but_allow_fresh_packed_results() {
    use super::straight_line_array_return;
    use crate::instruction::RegRange;
    use crate::types::{TypeId, TypeRef};

    let args = RegRange { start: Reg(0), count: 0 };
    for call in [
        Instruction::Call { dst: Reg(0), func_id: 42, args },
        Instruction::CallG {
            dst: Reg(0),
            func_id: 42,
            type_args: vec![TypeRef::Concrete(TypeId::U8)],
            args,
        },
        Instruction::CallM { dst: Reg(0), receiver: Reg(1), method_id: 42, args },
    ] {
        let length = Instruction::LoadI { dst: Reg(128), value: 2 };
        let create = allocation(Reg(270), Reg(128), Reg(257), None);
        let ret = Instruction::Ret { value: Reg(270) };
        assert_eq!(
            straight_line_array_return(&[length.clone(), create.clone(), call.clone(), ret.clone()]),
            None,
        );
        assert_eq!(
            straight_line_array_return(&[length.clone(), call.clone(), create.clone(), ret.clone()]),
            None,
        );
        assert_eq!(
            straight_line_array_return(&[call, length, create, ret]),
            Some(ArrayResultFact::Packed { width: 1, float: false, count: 2 }),
        );
    }
}

#[test]
fn dynamic_integer_conversion_forgets_only_its_destination() {
    let mut facts = ArrayResultFacts::default();
    facts.observe(&Instruction::LoadI {
        dst: Reg(128),
        value: 2,
    });
    facts.observe(&allocation(Reg(270), Reg(128), Reg(257), None));
    let packed = facts.get(Reg(270));
    assert!(facts.observe(&Instruction::CvtToI {
        dst: Reg(300),
        src: Reg(128)
    }));
    assert_eq!(facts.get(Reg(270)), packed);
    assert_eq!(facts.get(Reg(300)), None);
    assert!(facts.observe(&Instruction::CvtToI {
        dst: Reg(270),
        src: Reg(128)
    }));
    assert_eq!(
        facts.get(Reg(270)),
        None,
        "conversion cannot keep overwritten array proof"
    );
}

#[test]
fn reading_a_record_field_preserves_only_unrelated_list_freshness() {
    let mut facts = ArrayResultFacts::default();
    let fresh = Reg(7);
    let record = Reg(8);
    let field = Reg(9);
    facts.observe(&Instruction::NewList { dst: fresh, capacity_hint: 0 });
    assert!(facts.observe(&Instruction::GetF { dst: field, obj: record, field_idx: 0 }));
    assert!(facts.is_fresh_list(fresh));
    assert!(!facts.is_fresh_list(field));
    assert!(facts.observe(&Instruction::GetF { dst: fresh, obj: record, field_idx: 0 }));
    assert!(!facts.is_fresh_list(fresh));
}

#[test]
fn slice_length_preserves_unrelated_producers_only_for_complete_operands() {
    let list = Reg(130);
    let length = Reg(8);
    let slice = Reg(270);
    let observe_length = |facts: &mut ArrayResultFacts, dst, src, trailing: &[u8]| {
        let mut operands = vec![];
        encode_reg(dst, &mut operands);
        encode_reg(src, &mut operands);
        operands.extend_from_slice(trailing);
        facts.observe(&Instruction::CbgrExtended {
            sub_op: crate::instruction::CbgrSubOpcode::SliceLen.to_byte(),
            operands,
        })
    };
    let mut facts = ArrayResultFacts::default();
    facts.observe(&Instruction::NewList { dst: list, capacity_hint: 0 });
    assert!(observe_length(&mut facts, length, slice, &[]));
    assert!(facts.is_fresh_list(list));
    assert_eq!(facts.get(length), None);
    assert!(observe_length(&mut facts, list, slice, &[]));
    assert_eq!(facts.get(list), None);

    facts.observe(&Instruction::NewList { dst: list, capacity_hint: 0 });
    assert!(!observe_length(&mut facts, length, slice, &[0]));
    assert!(!facts.is_fresh_list(list));
    for operands in [vec![8, 0x81], vec![0x80, 8, 0]] {
        facts.observe(&Instruction::NewList { dst: list, capacity_hint: 0 });
        assert!(!facts.observe(&Instruction::CbgrExtended {
            sub_op: crate::instruction::CbgrSubOpcode::SliceLen.to_byte(),
            operands,
        }));
        assert!(!facts.is_fresh_list(list));
    }
}

fn sign_extend(dst: Reg, source: Reg, from_bits: u8) -> Instruction {
    let mut operands = vec![];
    encode_reg(dst, &mut operands);
    encode_reg(source, &mut operands);
    operands.extend([from_bits, 64]);
    Instruction::ArithExtended {
        sub_op: crate::instruction::ArithSubOpcode::SextI.to_byte(),
        operands,
    }
}

#[test]
fn signed_scalar_normalization_preserves_unrelated_storage() {
    let mut facts = ArrayResultFacts::default();
    facts.observe(&Instruction::LoadI { dst: Reg(128), value: 3 });
    facts.observe(&allocation(Reg(270), Reg(128), Reg(257), Some(2)));
    let packed = facts.get(Reg(270));
    assert!(packed.is_some());
    assert!(facts.observe(&sign_extend(Reg(300), Reg(257), 16)));
    assert_eq!(facts.get(Reg(270)), packed);
    assert_eq!(facts.get(Reg(300)), None, "semantic normalization is not storage proof");
}

#[test]
fn signed_scalar_normalization_invalidates_its_overwritten_destination() {
    let mut facts = ArrayResultFacts::default();
    facts.observe(&Instruction::LoadI { dst: Reg(128), value: 3 });
    facts.observe(&allocation(Reg(270), Reg(128), Reg(257), Some(2)));
    assert!(facts.observe(&sign_extend(Reg(270), Reg(257), 16)));
    assert_eq!(facts.get(Reg(270)), None);
}

#[test]
fn malformed_scalar_normalization_cannot_preserve_storage_proof() {
    for operands in [
        vec![], vec![0x81], vec![1, 0x81], vec![1, 2, 16],
        vec![1, 2, 16, 64, 0], vec![1, 2, 0, 64], vec![1, 2, 16, 0],
        vec![0x80, 1, 2, 16, 64], vec![1, 0x80, 2, 16, 64],
    ] {
        let mut facts = ArrayResultFacts::default();
        facts.observe(&Instruction::LoadI { dst: Reg(128), value: 3 });
        facts.observe(&allocation(Reg(270), Reg(128), Reg(257), Some(2)));
        assert!(!facts.observe(&Instruction::ArithExtended {
            sub_op: crate::instruction::ArithSubOpcode::SextI.to_byte(), operands,
        }));
        assert_eq!(facts.get(Reg(270)), None);
    }
}
