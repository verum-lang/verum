//! A private reader returns an integer table. Both byte loans remain
//! live across its destructor and a subsequent read in the caller.
use super::*;
use verum_vbc::{Value, instruction::BinaryIntOp, interpreter::OBJECT_HEADER_SIZE};

pub(super) fn install(m: &mut VbcModule, mut caller: FunctionDescriptor, owner: &TypeRef) {
    for name in ["left", "right"] {
        caller.params.push(ParamDescriptor {
            name: m.intern_string(name),
            type_ref: TypeRef::Concrete(TypeId::TEXT),
            ..Default::default()
        });
    }
    caller.return_type = TypeRef::Concrete(TypeId::MAYBE);
    let bytes = |dst, src| I::TextExtended {
        sub_op: TextSubOpcode::AsBytes as u8,
        operands: vec![dst, src],
    };
    append(
        m,
        caller,
        &[
            bytes(2, 0),
            bytes(3, 1),
            I::Call {
                dst: Reg(4),
                func_id: 1,
                args: RegRange::new(Reg(2), 1),
            },
            I::LoadI {
                dst: Reg(5),
                value: 0,
            },
            I::GetE {
                dst: Reg(6),
                arr: Reg(4),
                idx: Reg(5),
            },
            I::DropTyped {
                src: Reg(4),
                type_ref: owner.clone(),
            },
            I::GetE {
                dst: Reg(5),
                arr: Reg(3),
                idx: Reg(5),
            },
            I::BinaryI {
                op: BinaryIntOp::Add,
                dst: Reg(6),
                a: Reg(6),
                b: Reg(5),
            },
            I::MakeVariantTyped {
                dst: Reg(7),
                type_id: TypeId::MAYBE.0,
                tag: 1,
                field_count: 1,
            },
            I::SetVariantData {
                variant: Reg(7),
                field: 0,
                value: Reg(6),
            },
            I::Ret { value: Reg(7) },
        ],
    );
    let mut reader = FunctionDescriptor::new(m.intern_string("tabulate"));
    reader.params.push(ParamDescriptor {
        name: m.intern_string("bytes"),
        type_ref: TypeRef::Reference {
            tier: CbgrTier::Tier0,
            mutability: Mutability::Immutable,
            inner: Box::new(TypeRef::Slice(Box::new(TypeRef::Concrete(TypeId::U8)))),
        },
        ..Default::default()
    });
    reader.return_type = owner.clone();
    let method_id = m.intern_string("push").0;
    append(
        m,
        reader,
        &[
            I::NewList {
                dst: Reg(1),
                capacity_hint: 2,
            },
            I::Mov {
                dst: Reg(2),
                src: Reg(1),
            },
            I::LoadI {
                dst: Reg(3),
                value: 0,
            },
            I::GetE {
                dst: Reg(4),
                arr: Reg(0),
                idx: Reg(3),
            },
            I::RefLocal {
                dst: Reg(5),
                src: Reg(2),
            },
            I::SetCallWitness {
                type_args: vec![TypeRef::Concrete(TypeId::INT)],
            },
            I::CallM {
                method_id,
                dst: Reg(6),
                receiver: Reg(5),
                args: RegRange::new(Reg(4), 1),
            },
            I::Ret { value: Reg(2) },
        ],
    );
}

#[test]
fn only_completed_detachment_can_restore_a_byte_loan() {
    for mode in [
        Mode::Private,
        Mode::NoResize,
        Mode::InspectInGlue,
        Mode::MutateAfterResize,
        Mode::ThrowAfterResize,
    ] {
        let [ordinary, checked] = [false, true].map(|verified| {
            let mut vm = build(mode, verified, true);
            let throwing = matches!(mode, Mode::ThrowAfterResize);
            let args = ["*", "+"].map(|s| Value::from_small_string(s).unwrap());
            for _ in 0..if throwing { 1 } else { 3 } {
                let old = vm.state.heap.stats().clone();
                let result = vm.execute_function_with_args(FunctionId(0), &args);
                if throwing {
                    assert!(result.is_err());
                } else {
                    let value = result.unwrap();
                    let object = vm
                        .state
                        .heap
                        .get_object(value.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE))
                        .unwrap();
                    let payload = Value::from_bits(u64::from_ne_bytes(
                        object.data_slice()[8..16].try_into().unwrap(),
                    ));
                    assert_eq!(payload.try_as_i64(), Some(85));
                }
                let stats = vm.state.heap.stats();
                assert_eq!(
                    stats.total_allocs - old.total_allocs,
                    if throwing { 4 } else { 5 }
                );
                // Normal typed drop always consumes the list header.
                // One backing and two descriptors require separate proofs.
                assert_eq!(
                    stats.total_frees - old.total_frees,
                    if verified && matches!(mode, Mode::Private) {
                        4
                    } else {
                        1
                    },
                    "{mode:?} verified={verified}"
                );
            }
            vm.state.global_instruction_count
        });
        assert_eq!(ordinary, checked, "{mode:?}");
    }
}
