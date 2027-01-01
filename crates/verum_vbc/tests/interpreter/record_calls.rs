//! Caller-side proofs distinguish immutable positional bodies from calls
//! requiring actual dispatch. A cold return may use only the former.
use super::*;
use crate::{
    Value,
    bytecode::encode_instructions_with_fixup,
    instruction::{BinaryFloatOp, CompareOp, UnaryFloatOp, UnaryIntOp},
    interpreter::{Interpreter, InterpreterConfig, InterpreterImage},
    module::{FunctionDescriptor, ParamDescriptor, XMOD_CALL_ID_BAND_BASE},
    types::{CbgrTier, FieldDescriptor, Mutability, TypeDescriptor, TypeKind},
};
use verum_common::{Heap, List};

const OWNER: TypeId = TypeId(TypeId::FIRST_USER);
const OUTPUT: Reg = Reg(1);
const BINDING: Reg = Reg(2);
const ARG: Reg = Reg(3);
const RESULT: Reg = Reg(4);
const CALLER: FunctionId = FunctionId(0);
const PRODUCER: FunctionId = FunctionId(1);
const READER: FunctionId = FunctionId(2);
const FLOAT: TypeRef = TypeRef::Concrete(TypeId::FLOAT);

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

fn fixture(ops: &[I], parameter: TypeRef, returned: Reg) -> VbcModule {
    let mut module = VbcModule::new("record_calls".into());
    let mut owner = TypeDescriptor {
        id: OWNER,
        kind: TypeKind::Record,
        name: module.intern_string("Row"),
        ..Default::default()
    };
    let array = TypeRef::Array {
        element: Heap::new(FLOAT),
        length: 17,
    };
    owner.fields.push(FieldDescriptor {
        name: module.intern_string("cells"),
        declaration_type: Some(array.clone()),
        type_ref: array.clone(),
        ..Default::default()
    });
    module.types.push(owner);
    let mut parent = FunctionDescriptor::new(module.intern_string("caller"));
    parent.id = CALLER;
    parent.return_type = FLOAT;
    parent.register_count = 6;
    parent.params.push(ParamDescriptor {
        name: module.intern_string("flag"),
        type_ref: TypeRef::Concrete(TypeId::BOOL),
        ..Default::default()
    });
    parent.bytecode_length = encode_instructions_with_fixup(ops, &mut module.bytecode) as u32;
    module.add_function(parent);

    // One growth, one field transfer. The consumer must retire the two
    // transferred allocations on the first visit, before any reader history.
    let mut producer = FunctionDescriptor::new(module.intern_string("make"));
    producer.id = PRODUCER;
    producer.register_count = 6;
    producer.return_type = TypeRef::Concrete(OWNER);
    let make = [
        I::LoadI {
            dst: Reg(0),
            value: 17,
        },
        I::NewList {
            dst: Reg(1),
            capacity_hint: 0,
        },
        I::LoadF {
            dst: Reg(2),
            value: -2.25,
        },
        I::LoadI {
            dst: Reg(3),
            value: 0,
        },
        I::CmpI {
            op: CompareOp::Lt,
            dst: Reg(4),
            a: Reg(3),
            b: Reg(0),
        },
        I::JmpNot {
            cond: Reg(4),
            offset: 5,
        },
        I::CloneTyped {
            dst: Reg(4),
            src: Reg(2),
            type_ref: FLOAT,
        },
        I::ListPush {
            list: Reg(1),
            val: Reg(4),
        },
        I::UnaryI {
            op: UnaryIntOp::Inc,
            dst: Reg(3),
            src: Reg(3),
        },
        I::Jmp { offset: -5 },
        I::Mov {
            dst: Reg(5),
            src: Reg(1),
        },
        I::New {
            dst: Reg(0),
            type_id: OWNER.0,
            field_count: 1,
        },
        I::CloneTyped {
            dst: Reg(4),
            src: Reg(5),
            type_ref: array.clone(),
        },
        I::SetF {
            obj: Reg(0),
            field_idx: 0,
            value: Reg(4),
        },
        I::Mov {
            src: Reg(0),
            dst: Reg(4),
        },
        I::DropTyped {
            src: Reg(5),
            type_ref: array,
        },
        I::Ret { value: Reg(4) },
    ];
    producer.bytecode_offset = module.bytecode.len() as u32;
    producer.bytecode_length = encode_instructions_with_fixup(&make, &mut module.bytecode) as u32;
    module.add_function(producer);
    let mut reader = FunctionDescriptor::new(module.intern_string("read"));
    reader.id = READER;
    reader.return_type = FLOAT;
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
    module.finalize_header();
    module
}

fn prove(module: &VbcModule) -> Maybe<RecordPlan> {
    let mut resume = 0;
    decode_instruction(&module.bytecode, &mut resume).unwrap();
    RecordPlan::prove(module, PRODUCER, CALLER, resume as u32, OUTPUT, OWNER)
}

fn plan(ops: &[I], parameter: TypeRef, returned: Reg) -> Maybe<RecordPlan> {
    prove(&fixture(ops, parameter, returned))
}

fn machine(module: VbcModule) -> Interpreter {
    InterpreterImage::from_linked(module.into())
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap()
}

#[test]
fn cold_conditional_reader_retires_the_pair_even_on_the_untaken_path() {
    let mut ops = List::from(caller().as_slice());
    ops[2] = I::JmpIf {
        cond: Reg(0),
        offset: 5,
    };
    ops.insert(
        2,
        I::LoadF {
            dst: RESULT,
            value: 8.5,
        },
    );
    let mut vm = machine(fixture(&ops, shared(), Reg(3)));
    let live = (vm.state.heap.allocated(), vm.state.heap.object_count());
    for skip in [true, false, true, false] {
        let before = vm.state.heap.stats().clone();
        let result = vm
            .execute_function_with_args(CALLER, &[Value::from_bool(skip)])
            .unwrap();
        assert_eq!(
            result.as_f64().to_bits(),
            if skip { 8.5_f64 } else { 2.25_f64 }.to_bits()
        );
        let heap = &vm.state.heap;
        assert_eq!((heap.allocated(), heap.object_count()), live);
        assert_eq!(heap.stats().total_allocs - before.total_allocs, 6);
        assert_eq!(heap.stats().total_frees - before.total_frees, 6);
        assert_eq!(heap.stats().elided_allocs - before.elided_allocs, 2);
    }
}

fn cold_state(module: VbcModule) -> InterpreterState {
    let mut state = machine(module).state;
    assert!(!state.transient.enter(0, &state.module));
    state.call_stack.push_frame(CALLER, 6, 0, Reg(0)).unwrap();
    state.registers.push_frame(6);
    state.set_reg(Reg(0), Value::from_bool(false));
    state
}

#[test]
fn handler_only_call_needs_the_same_verified_image_and_unobserved_dispatch() {
    let mut ops = List::from(caller().as_slice());
    // Catch and return a value. A typed rethrow handler only admits
    // cleanup instructions before the rethrow, never an ordinary call.
    ops[10] = I::LoadF {
        dst: RESULT,
        value: -1.0,
    };
    ops.push(I::Ret { value: RESULT });
    ops.insert(
        9,
        I::Call {
            dst: Reg(5),
            func_id: 3,
            args: RegRange::default(),
        },
    );
    let mut module = fixture(&ops, shared(), Reg(3));
    let mut cleanup = FunctionDescriptor::new(module.intern_string("cleanup"));
    cleanup.id = FunctionId(3);
    cleanup.register_count = 1;
    cleanup.bytecode_offset = module.bytecode.len() as u32;
    cleanup.bytecode_length =
        encode_instructions_with_fixup(&[I::RetV], &mut module.bytecode) as u32;
    module.add_function(cleanup);
    module.finalize_header();
    let mut state = cold_state(module);
    let proof = prove(&state.module).unwrap();
    assert!(proof.permitted(&state, CALLER));
    assert!(!proof.permitted(&state, READER));
    state.transient.verified = 3;
    assert!(!proof.permitted(&state, CALLER));
    state.transient.verified = 4;
    state.pending_call_witness = Some([FLOAT].into());
    assert!(!proof.permitted(&state, CALLER));
    state.pending_call_witness = None;
    assert!(proof.permitted(&state, CALLER));
    state.module = (*state.module).clone().into();
    assert!(!proof.permitted(&state, CALLER));
}

#[test]
fn an_intercept_or_a_resolved_external_name_does_not_prove_local_dispatch() {
    let mut module = fixture(&caller(), shared(), Reg(3));
    let intercepted = module.intern_string("foreign.Char.make_ascii_uppercase");
    module.functions[2].name = intercepted;
    let state = cold_state(module);
    let plan = prove(&state.module).unwrap();
    assert_eq!(plan.stores, FieldStores::Unresolved);
    assert!(!plan.permitted(&state, CALLER));

    let mut ops = caller();
    ops[5] = I::Call {
        dst: RESULT,
        func_id: XMOD_CALL_ID_BAND_BASE,
        args: RegRange::new(ARG, 1),
    };
    let mut module = fixture(&ops, shared(), Reg(3));
    let name = module.functions[2].name;
    module
        .external_function_names
        .push((FunctionId(XMOD_CALL_ID_BAND_BASE), name));
    assert!(module.resolve_external_bands().is_empty());
    let mut vm = machine(module);
    assert_eq!(
        vm.state.module.resolve_band_id(XMOD_CALL_ID_BAND_BASE),
        Some(READER)
    );
    assert_eq!(
        prove(&vm.state.module).unwrap().stores,
        FieldStores::Unresolved
    );
    // Only the first real Call may establish the external site's history.
    // It cannot justify the transfer that already happened on that visit.
    for expected_growth in [2, 0] {
        let live = vm.state.heap.object_count();
        let result = vm
            .execute_function_with_args(CALLER, &[Value::from_bool(false)])
            .unwrap();
        assert_eq!(result.as_f64().to_bits(), 2.25_f64.to_bits());
        assert_eq!(vm.state.heap.object_count() - live, expected_growth);
    }
}

#[test]
fn no_loan_still_requires_the_producer_and_preserves_the_site_limit() {
    let mut ops = caller();
    ops[4] = I::Nop;
    ops[5] = I::LoadF {
        dst: RESULT,
        value: 1.0,
    };
    let mut state = cold_state(fixture(&ops, shared(), Reg(3)));
    let proof = prove(&state.module).unwrap();
    assert!(proof.fields_unchanged());
    state.transient.verified = 2;
    assert!(proof.permitted(&state, CALLER));
    state.transient.verified = 1;
    assert!(!proof.permitted(&state, CALLER));

    let mut body = List::from(&ops[..2]);
    let extra = I::Call {
        dst: Reg(5),
        func_id: PRODUCER.0,
        args: RegRange::default(),
    };
    body.extend(std::iter::repeat_n(extra.clone(), 47));
    // Keep both paths terminated and the handler offset unchanged.
    body.extend_from_slice(&ops[2..]);
    assert!(plan(&body, shared(), Reg(3)).is_some());
    body.insert(2, extra);
    assert!(plan(&body, shared(), Reg(3)).is_none());
}

#[test]
fn adjacent_shared_argument_checks_the_reader() {
    let ops = caller();
    let proof = plan(&ops, shared(), Reg(3)).unwrap();
    assert!(proof.fields_unchanged());
    assert_eq!(proof.binding, BINDING);
    assert_eq!(proof.caller, CALLER);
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

#[test]
fn indirect_store_rechecks_the_issued_words_at_drop() {
    let mut ops = List::from(caller().as_slice());
    ops[3] = I::TryBegin { handler_offset: 7 };
    ops[4] = I::Mov {
        src: Reg(5),
        dst: ARG,
    };
    ops.insert(
        4,
        I::RefLocal {
            src: BINDING,
            dst: Reg(5),
        },
    );
    let parameter = TypeRef::reference(
        TypeRef::Concrete(OWNER),
        Mutability::Mutable,
        CbgrTier::Tier0,
    );
    let mut module = fixture(&ops, parameter, Reg(3));
    assert_eq!(prove(&module).unwrap().stores, FieldStores::Unresolved);
    // Forward the mutable parameter. The leaf stores an ordinary Float
    // or a boxed quiet NaN, then reads the actual element back.
    let mut leaf = module.functions[READER.0 as usize].clone();
    leaf.name = module.intern_string("write");
    leaf.id = FunctionId(3);
    let f = &mut module.functions[READER.0 as usize];
    module.bytecode.truncate(f.bytecode_offset as usize);
    f.bytecode_length = encode_instructions_with_fixup(
        &[
            I::Mov {
                src: Reg(0),
                dst: Reg(1),
            },
            I::Call {
                dst: Reg(3),
                func_id: leaf.id.0,
                args: RegRange::new(Reg(1), 1),
            },
            I::Ret { value: Reg(3) },
        ],
        &mut module.bytecode,
    ) as u32;
    for (value, retained) in [
        (7.25_f64, 0usize),
        (f64::from_bits(0x7ff8_0000_0000_0001), 2),
    ] {
        let mut program = module.clone();
        let mut writer = leaf.clone();
        writer.bytecode_offset = program.bytecode.len() as u32;
        writer.bytecode_length = encode_instructions_with_fixup(
            &[
                I::GetF {
                    obj: Reg(0),
                    field_idx: 0,
                    dst: Reg(1),
                },
                I::LoadI {
                    dst: Reg(2),
                    value: 0,
                },
                I::LoadF { dst: Reg(3), value },
                I::SetE {
                    arr: Reg(1),
                    idx: Reg(2),
                    value: Reg(3),
                },
                I::GetE {
                    arr: Reg(1),
                    idx: Reg(2),
                    dst: Reg(3),
                },
                I::Ret { value: Reg(3) },
            ],
            &mut program.bytecode,
        ) as u32;
        program.add_function(writer);
        program.finalize_header();
        let mut vm = machine(program);
        let proof = prove(&vm.state.module).unwrap();
        assert_eq!(proof.stores, FieldStores::Possible);
        assert!(!proof.fields_unchanged());
        for _ in 0..2 {
            let before = vm.state.heap.stats().clone();
            let live = vm.state.heap.object_count();
            let result = vm
                .execute_function_with_args(CALLER, &[Value::from_bool(false)])
                .unwrap();
            assert_eq!(result.to_bits(), Value::from_f64(value).to_bits());
            let heap = &vm.state.heap;
            assert_eq!(heap.stats().elided_allocs - before.elided_allocs, 2);
            assert_eq!(heap.object_count() - live, retained);
        }
    }
}

#[path = "record_calls/entry.rs"]
mod entry;

#[path = "record_calls/shuffle.rs"]
mod shuffle;
