//! Record projections must remain valid down to OSR emission.
use verum_common::List;
use verum_vbc::{
    bytecode::encode_instructions_with_fixup,
    instruction::{BinaryIntOp, CompareOp, Instruction as I, Reg, UnaryIntOp},
    jit::verify::{ScalarSlotKind, VerifiedOsrLoop, verify_osr_loop_regions},
    module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule},
    typed_facts::TypedExecutionFacts,
    types::{CbgrTier, FieldDescriptor, Mutability, TypeDescriptor, TypeId, TypeKind, TypeRef},
};

const ID: FunctionId = FunctionId(0);

fn field() -> I {
    I::GetF {
        obj: Reg(0),
        field_idx: 0,
        dst: Reg(4),
    }
}

fn code() -> [I; 13] {
    [
        I::LoadI {
            dst: Reg(1),
            value: 0,
        },
        I::LoadI {
            dst: Reg(2),
            value: 2,
        },
        I::LoadI {
            dst: Reg(3),
            value: 0,
        },
        I::Nop,
        I::JmpCmp {
            op: CompareOp::Ge,
            a: Reg(1),
            b: Reg(2),
            offset: 8,
        },
        field(),
        I::Nop,
        I::Nop,
        I::GetE {
            dst: Reg(5),
            arr: Reg(4),
            idx: Reg(1),
        },
        I::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(3),
            a: Reg(3),
            b: Reg(5),
        },
        I::UnaryI {
            op: UnaryIntOp::Inc,
            dst: Reg(1),
            src: Reg(1),
        },
        I::Jmp { offset: -7 },
        I::Ret { value: Reg(3) },
    ]
}

fn fixture(body: &[I]) -> VbcModule {
    let mut m = VbcModule::new("read_only".into());
    let id = TypeId(TypeId::FIRST_USER);
    let mut record = TypeDescriptor {
        id,
        name: m.intern_string("Entry"),
        kind: TypeKind::Record,
        ..Default::default()
    };
    let ty = TypeRef::Array {
        element: Box::new(TypeRef::Concrete(TypeId::INT)),
        length: 2,
    };
    record.fields.push(FieldDescriptor {
        name: m.intern_string("items"),
        type_ref: ty.clone(),
        declaration_type: Some(ty),
        ..Default::default()
    });
    m.add_type(record);
    let mut f = FunctionDescriptor::new(m.intern_string("total"));
    f.id = ID;
    f.register_count = 7;
    let arg = TypeRef::reference(
        TypeRef::Concrete(id),
        Mutability::Immutable,
        CbgrTier::Tier0,
    );
    f.params.push(ParamDescriptor {
        name: m.intern_string("input"),
        type_ref: arg.clone(),
        ..Default::default()
    });
    f.semantic_params = Some(List::from_iter([Some(arg)]));
    f.return_type = TypeRef::Concrete(TypeId::INT);
    f.bytecode_length = encode_instructions_with_fixup(body, &mut m.bytecode) as u32;
    m.add_function(f);
    m.header.function_table_count = 1;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    m
}

fn regions(body: &[I]) -> List<VerifiedOsrLoop> {
    // Recompute facts for every body, so the rejection cannot be a digest mismatch.
    let m = fixture(body);
    verify_osr_loop_regions(&m, ID, &m.typed_facts)
}

fn assert_active(body: &[I], expected: Reg) {
    let loops = regions(body);
    assert_eq!(loops.len(), 1);
    let read = loops[0]
        .region
        .instructions
        .iter()
        .find(|i| matches!(&i.instr, I::GetE { arr, .. } if *arr==expected))
        .expect("projected read");
    assert!(!read.deopt_to_tier0);
    assert!(matches!(
        read.in_slot_kinds[usize::from(expected.0)],
        ScalarSlotKind::ArrayView {
            source_field: Some((0, 0)),
            ..
        }
    ));
}

fn retire(src: Reg) -> I {
    // Deliberately inconsistent scalar descriptor. Tier 0 still replaces
    // the actual source slot with Unit and advances its generation.
    I::DropTyped {
        src,
        type_ref: TypeRef::Concrete(TypeId::INT),
    }
}

#[test]
fn osr_refuses_retired_projected_slot() {
    let mut body = code();
    assert_active(&body, Reg(4));
    body[7] = retire(Reg(4));
    assert!(regions(&body).is_empty());
}

#[test]
fn osr_refuses_retired_projected_alias() {
    let mut body = code();
    body[6] = I::Mov {
        dst: Reg(6),
        src: Reg(4),
    };
    body[8] = I::GetE {
        dst: Reg(5),
        arr: Reg(6),
        idx: Reg(1),
    };
    assert_active(&body, Reg(6));
    body[7] = retire(Reg(6));
    assert!(regions(&body).is_empty());
}

#[test]
fn osr_refuses_retired_record_root() {
    let mut body = code();
    body[5] = I::Nop;
    body[6] = field();
    assert_active(&body, Reg(4));
    body[5] = retire(Reg(0));
    assert!(regions(&body).is_empty());
}

#[test]
fn osr_never_emits_a_getf_without_a_checked_source() {
    let mut body = code();
    assert_active(&body, Reg(4));
    // Valid instructions throughout. Jump over an unused projection.
    // The native emitter traverses every item in linear order.
    body[6] = I::Jmp { offset: 2 };
    body[7] = field();
    for osr in regions(&body).iter() {
        for step in osr.region.instructions.iter() {
            if let I::GetF { obj, .. } = &step.instr {
                assert!(
                    step.deopt_to_tier0
                        || (matches!(
                            step.in_slot_kinds[usize::from(obj.0)],
                            ScalarSlotKind::RecordView { .. }
                        ) && step.resolved_field_kind.is_some()),
                    "unchecked projection at pc {}",
                    step.pc
                );
            }
        }
    }
}

#[test]
fn osr_keeps_dead_scalar_retirements_but_not_view_aliases() {
    let mut body = code();
    body[7] = retire(Reg(6));
    // A register absent from live-ins is still allowed for lazy retirement.
    assert_active(&body, Reg(4));
    body[6] = I::LoadI {
        dst: Reg(6),
        value: 1,
    };
    assert_active(&body, Reg(4));
    // All subsequent reads use r4, so r6 itself is dead in both cases.
    body[6] = I::Mov {
        dst: Reg(6),
        src: Reg(4),
    };
    assert!(regions(&body).is_empty());
}

#[test]
fn osr_requires_retired_scalars_dead_through_the_next_definition() {
    let mut body = code();
    body[6] = I::LoadI {
        dst: Reg(6),
        value: 1,
    };
    body[7] = retire(Reg(6));
    assert_active(&body, Reg(4));
    body[8] = I::GetE {
        dst: Reg(5),
        arr: Reg(4),
        idx: Reg(6),
    };
    assert!(regions(&body).is_empty());

    // Only the enclosing exit after the next header reads this slot.
    let mut body = code();
    body[3] = I::LoadI {
        dst: Reg(6),
        value: 0,
    };
    body[6] = I::LoadI {
        dst: Reg(6),
        value: 1,
    };
    body[7] = retire(Reg(6));
    assert_active(&body, Reg(4));
    body[12] = I::Ret { value: Reg(6) };
    assert!(regions(&body).is_empty());
}
