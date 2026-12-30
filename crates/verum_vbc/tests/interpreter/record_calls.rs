//! Caller-side wire proofs only. A plan must still wait for actual dispatch.
use super::*;
use crate::{
    bytecode::encode_instructions_with_fixup,
    instruction::{RegRange, UnaryFloatOp},
    module::{FunctionDescriptor, ParamDescriptor},
    types::{CbgrTier, FieldDescriptor, Mutability, TypeDescriptor, TypeKind},
};
use verum_common::Heap;

const OWNER: TypeId = TypeId(TypeId::FIRST_USER);
const OUTPUT: Reg = Reg(1);
const BINDING: Reg = Reg(2);
const ARG: Reg = Reg(3);
const RESULT: Reg = Reg(4);

fn shared() -> TypeRef {
    TypeRef::reference(
        TypeRef::Concrete(OWNER),
        Mutability::Immutable,
        CbgrTier::Tier0,
    )
}

fn caller() -> [I; 11] {
    let drop = I::DropTyped {
        src: BINDING,
        type_ref: TypeRef::Concrete(OWNER),
    };
    [
        I::Call {
            dst: OUTPUT,
            func_id: 1,
            args: RegRange::default(),
        },
        I::Mov {
            src: OUTPUT,
            dst: BINDING,
        },
        I::Nop,
        I::TryBegin { handler_offset: 6 },
        I::Mov {
            src: BINDING,
            dst: ARG,
        },
        I::Call {
            dst: RESULT,
            func_id: 2,
            args: RegRange::new(ARG, 1),
        },
        I::TryEnd,
        drop.clone(),
        I::Ret { value: RESULT },
        drop,
        I::RethrowException,
    ]
}

fn plan(ops: &[I], parameter: TypeRef, returned: Reg) -> Maybe<RecordPlan> {
    let mut module = VbcModule::new("record_calls".into());
    let mut owner = TypeDescriptor {
        id: OWNER,
        kind: TypeKind::Record,
        name: module.intern_string("Row"),
        ..Default::default()
    };
    let array = TypeRef::Array {
        element: Heap::new(TypeRef::Concrete(TypeId::FLOAT)),
        length: 1,
    };
    owner.fields.push(FieldDescriptor {
        name: module.intern_string("cells"),
        declaration_type: Some(array.clone()),
        type_ref: array,
        ..Default::default()
    });
    module.types.push(owner);
    let mut parent = FunctionDescriptor::new(module.intern_string("caller"));
    parent.id = FunctionId(0);
    parent.register_count = 6;
    parent.params.push(ParamDescriptor {
        name: module.intern_string("flag"),
        type_ref: TypeRef::Concrete(TypeId::BOOL),
        ..Default::default()
    });
    parent.bytecode_length = encode_instructions_with_fixup(ops, &mut module.bytecode) as u32;
    let mut resume = 0;
    decode_instruction(&module.bytecode, &mut resume).unwrap();
    let caller = module.add_function(parent);

    // Only the signature of the already identified producer enters this plan.
    let mut producer = FunctionDescriptor::new(module.intern_string("make"));
    producer.id = FunctionId(1);
    producer.return_type = TypeRef::Concrete(OWNER);
    let producer = module.add_function(producer);
    let mut reader = FunctionDescriptor::new(module.intern_string("read"));
    reader.id = FunctionId(2);
    reader.register_count = 4;
    reader.params.push(ParamDescriptor {
        name: module.intern_string("row"),
        type_ref: parameter,
        ..Default::default()
    });
    let reads = [
        I::GetF {
            obj: Reg(0),
            field_idx: 0,
            dst: Reg(1),
        },
        I::LoadI {
            dst: Reg(2),
            value: 0,
        },
        I::GetE {
            arr: Reg(1),
            idx: Reg(2),
            dst: Reg(3),
        },
        I::UnaryF {
            op: UnaryFloatOp::Abs,
            src: Reg(3),
            dst: Reg(3),
        },
        I::Ret { value: returned },
    ];
    reader.bytecode_offset = module.bytecode.len() as u32;
    reader.bytecode_length = encode_instructions_with_fixup(&reads, &mut module.bytecode) as u32;
    module.add_function(reader);
    RecordPlan::prove(&module, producer, caller, resume as u32, OUTPUT, OWNER)
}

#[test]
fn adjacent_shared_argument_keeps_both_dispatch_guards_and_checks_the_reader() {
    let ops = caller();
    let proof = plan(&ops, shared(), Reg(3)).unwrap();
    assert_eq!(proof.binding, BINDING);
    assert!(proof.loans.is_some());
    assert_eq!(proof.calls[0], 1);
    assert!(proof.calls[1] > 1);
    assert_eq!(proof.calls[2], 0);
    for escaped in [Reg(0), Reg(1)] {
        assert!(plan(&ops, shared(), escaped).is_none());
    }
    let owner = TypeRef::Concrete(OWNER);
    for parameter in [
        owner.clone(),
        TypeRef::reference(owner, Mutability::Mutable, CbgrTier::Tier0),
        TypeRef::reference(
            TypeRef::Concrete(TypeId::INT),
            Mutability::Immutable,
            CbgrTier::Tier0,
        ),
    ] {
        assert!(plan(&ops, parameter, Reg(3)).is_none());
    }
}

#[test]
fn copy_cannot_be_addressable_or_survive_on_a_branch_or_handler() {
    for (index, op) in [
        (
            2,
            I::Ref {
                src: ARG,
                dst: Reg(5),
            },
        ),
        (
            2,
            I::RefLocal {
                src: ARG,
                dst: Reg(5),
            },
        ),
        (
            2,
            I::CallM {
                receiver: ARG,
                dst: Reg(5),
                method_id: 0,
                args: RegRange::default(),
            },
        ),
        (
            2,
            I::JmpIf {
                cond: Reg(0),
                offset: 3,
            },
        ),
        (3, I::TryBegin { handler_offset: 2 }),
        (
            6,
            I::Mov {
                src: ARG,
                dst: Reg(5),
            },
        ),
        (8, I::Ret { value: ARG }),
        (8, I::Jmp { offset: -3 }),
        (
            8,
            I::CallM {
                receiver: RESULT,
                dst: Reg(5),
                method_id: 0,
                args: RegRange::new(ARG, 0),
            },
        ),
        (10, I::Ret { value: ARG }),
    ] {
        let mut ops = caller();
        ops[index] = op;
        assert!(plan(&ops, shared(), Reg(3)).is_none(), "{:?}", ops[index]);
    }
}

#[test]
fn direct_loan_requires_an_isolated_local_and_the_exact_unary_call() {
    for (slot, start, count, dst) in [
        (Reg(0), Reg(0), 1, RESULT),
        (OUTPUT, OUTPUT, 1, RESULT),
        (BINDING, BINDING, 1, RESULT),
        (ARG, Reg(5), 1, RESULT),
        (ARG, ARG, 0, RESULT),
        (ARG, ARG, 2, RESULT),
        (ARG, ARG, 1, ARG),
        (ARG, ARG, 1, BINDING),
    ] {
        let mut ops = caller();
        ops[4] = I::Mov {
            src: BINDING,
            dst: slot,
        };
        ops[5] = I::Call {
            func_id: 2,
            dst,
            args: RegRange::new(start, count),
        };
        assert!(plan(&ops, shared(), Reg(3)).is_none(), "{:?}", &ops[4..6]);
    }
    let mut ops = caller();
    ops.swap(3, 4);
    assert!(plan(&ops, shared(), Reg(3)).is_none());
}
