//! Wire-level grant tests. The caller and producer still own dynamic checks.
use super::*;
use crate::{
    bytecode::encode_instructions_with_fixup,
    instruction::RegRange,
    module::{FunctionDescriptor, ParamDescriptor},
    types::{FieldDescriptor, TypeDescriptor},
};

const RECORD: TypeId = TypeId(TypeId::FIRST_USER);
const ROOT: Reg = Reg(0);
const FIELD: Reg = Reg(1);
const INDEX: Reg = Reg(2);
const VALUE: Reg = Reg(3);

fn fixture() -> VbcModule {
    let mut module = VbcModule::new("readers".into());
    let mut ty = TypeDescriptor {
        id: RECORD,
        name: module.intern_string("Row"),
        kind: TypeKind::Record,
        ..Default::default()
    };
    let array = TypeRef::Array {
        element: Box::new(TypeRef::Concrete(TypeId::INT)),
        length: 2,
    };
    ty.fields.push(FieldDescriptor {
        name: module.intern_string("cells"),
        declaration_type: Some(array.clone()),
        type_ref: array,
        ..Default::default()
    });
    module.types.push(ty);
    module
}

fn reader(module: &mut VbcModule, mode: Mutability, ops: &[I]) -> FunctionId {
    let mut f = FunctionDescriptor::new(module.intern_string("reader"));
    f.id = FunctionId(module.functions.len() as u32);
    f.register_count = 8;
    let declared = TypeRef::reference(TypeRef::Concrete(RECORD), mode, CbgrTier::Tier0);
    f.params.push(ParamDescriptor {
        name: module.intern_string("input"),
        type_ref: if mode == Mutability::Mutable {
            TypeRef::Concrete(RECORD)
        } else {
            declared.clone()
        },
        ..Default::default()
    });
    f.semantic_params = Some(List::from(vec![Some(declared)]));
    f.bytecode_offset = module.bytecode.len() as u32;
    f.bytecode_length = encode_instructions_with_fixup(ops, &mut module.bytecode) as u32;
    module.add_function(f)
}

fn project() -> I {
    I::GetF {
        obj: ROOT,
        dst: FIELD,
        field_idx: 0,
    }
}

fn read() -> I {
    I::GetE {
        arr: FIELD,
        idx: INDEX,
        dst: VALUE,
    }
}

fn store() -> I {
    I::SetE {
        arr: FIELD,
        idx: INDEX,
        value: VALUE,
    }
}

fn allows(mode: Mutability, ops: &[I], mutable: bool) -> bool {
    let mut module = fixture();
    let f = reader(&mut module, mode, ops);
    RecordReaders::default()
        .add(&module, f, ROOT, RECORD, mutable)
        .is_some()
}

#[test]
fn extraction_can_feed_a_separate_result_but_the_field_cannot() {
    for src in [VALUE, FIELD, ROOT] {
        let ops = [
            I::LoadI {
                dst: INDEX,
                value: 0,
            },
            project(),
            read(),
            I::Mov { dst: Reg(4), src },
            I::Ret { value: Reg(4) },
        ];
        assert_eq!(allows(Mutability::Immutable, &ops, false), src == VALUE);
    }
}

#[test]
fn unary_math_reads_only_the_projected_element() {
    use crate::instruction::MathSubOpcode;
    use verum_common::Heap;

    let accepts = |sub_op: MathSubOpcode, operands: &[u8]| {
        let mut module = fixture();
        let array = TypeRef::Array {
            element: Heap::new(TypeRef::Concrete(TypeId::FLOAT)),
            length: 2,
        };
        let field = &mut module.types[0].fields[0];
        field.type_ref = array.clone();
        field.declaration_type = Some(array);
        let ops = [
            I::LoadI {
                dst: INDEX,
                value: 0,
            },
            project(),
            read(),
            I::MathExtended {
                sub_op: sub_op as u8,
                operands: operands.to_vec(),
            },
            I::Ret { value: Reg(4) },
        ];
        let id = reader(&mut module, Mutability::Immutable, &ops);
        RecordReaders::default()
            .add(&module, id, ROOT, RECORD, false)
            .is_some()
    };
    let element = VALUE.0 as u8;
    for op in [MathSubOpcode::SqrtF64, MathSubOpcode::AbsF64] {
        assert!(accepts(op, &[4, element]));
        for bytes in [
            &[4, ROOT.0 as u8][..],
            &[4, FIELD.0 as u8],
            &[ROOT.0 as u8, element],
            &[4],
            &[4, 0x80],
            &[4, element, 0],
            &[0x80, 4, element],
            &[4, 0x80, element],
            &[8, element],
            &[4, 8],
        ] {
            assert!(!accepts(op, bytes), "{op:?} {bytes:?}");
        }
    }
    assert!(!accepts(MathSubOpcode::SinF64, &[4, element]));
}

#[test]
fn unary_math_has_bounded_operands_only_in_the_aggregate_vocabularies() {
    use crate::instruction::MathSubOpcode;
    use crate::iteration_step::flow::{Step, Vocabulary};

    let decode = |kind, bytes: &[u8]| {
        let op = I::MathExtended {
            sub_op: MathSubOpcode::SqrtF64 as u8,
            operands: bytes.to_vec(),
        };
        Step::decode(0, 3 + bytes.len(), &op, u16::MAX, kind)
    };
    let bytes = [0x80, 128, 0xbf, 0xff];
    for kind in [
        Vocabulary::Record,
        Vocabulary::RecordCaller,
        Vocabulary::ArrayOwner,
    ] {
        let step = decode(kind, &bytes).unwrap();
        assert_eq!(step.writes, Some(Reg(128)));
        assert!(step.reads_explicitly(Reg(Reg::MAX)));
        assert!(decode(kind, &[0xc0, 0, 3]).is_none());
        assert!(decode(kind, &[4, 0xc0, 0]).is_none());
        assert!(decode(kind, &[0x80, 4, 3]).is_none());
        assert!(decode(kind, &[4, 3, 0]).is_none());
    }
    for kind in [
        Vocabulary::Ordinary,
        Vocabulary::Views,
        Vocabulary::Detached,
        Vocabulary::Iteration,
        Vocabulary::LastUse,
    ] {
        assert!(decode(kind, &bytes).is_none());
    }
}

#[test]
fn numeric_store_needs_both_permissions_and_a_dominating_scalar() {
    let mut ops = [
        I::LoadI {
            dst: INDEX,
            value: 0,
        },
        project(),
        I::Nop,
        I::LoadI {
            dst: VALUE,
            value: 17,
        },
        store(),
        I::RetV,
    ];
    assert!(allows(Mutability::Mutable, &ops, true));
    assert!(!allows(Mutability::Immutable, &ops, true));
    assert!(!allows(Mutability::Mutable, &ops, false));
    ops[2] = I::JmpIf {
        cond: Reg(5),
        offset: 2,
    };
    assert!(!allows(Mutability::Mutable, &ops, true));
    ops[2] = I::Nop;
    ops[3] = I::Mov {
        dst: VALUE,
        src: Reg(5),
    };
    assert!(!allows(Mutability::Mutable, &ops, true));
}

#[test]
fn overwritten_aliases_are_live_on_handlers_and_loop_entries() {
    let handler = [
        I::TryBegin { handler_offset: 5 },
        project(),
        read(),
        I::LoadUnit { dst: FIELD },
        I::TryEnd,
        I::Ret { value: FIELD },
    ];
    assert!(!allows(Mutability::Immutable, &handler, false));
    let backedge = [
        I::Jmp { offset: 2 },
        I::Ret { value: FIELD },
        project(),
        read(),
        I::JmpIf {
            cond: Reg(4),
            offset: -3,
        },
        I::LoadUnit { dst: FIELD },
        I::RetV,
    ];
    assert!(!allows(Mutability::Immutable, &backedge, false));
}

#[test]
fn unbound_methods_must_not_observe_an_alias() {
    let mut ops = [
        project(),
        I::Nop,
        I::CallM {
            dst: VALUE,
            receiver: FIELD,
            method_id: 0,
            args: RegRange::new(ROOT, 0),
        },
        I::RetV,
    ];
    assert!(!allows(Mutability::Immutable, &ops, false));
    ops[1] = I::LoadI {
        dst: FIELD,
        value: 0,
    };
    assert!(allows(Mutability::Immutable, &ops, false));
    let mut module = fixture();
    let id = reader(&mut module, Mutability::Immutable, &ops);
    let mut proof = RecordReaders::default();
    proof.add(&module, id, ROOT, RECORD, false).unwrap();
    assert_eq!(proof.field_stores(), FieldStores::Unresolved);
    ops[2] = I::CallM {
        dst: VALUE,
        receiver: Reg(6),
        method_id: 0,
        args: RegRange::new(FIELD, 1),
    };
    assert!(!allows(Mutability::Immutable, &ops, false));
    ops[2] = I::Ref {
        dst: Reg(7),
        src: FIELD,
    };
    assert!(!allows(Mutability::Immutable, &ops, false));
}

#[test]
fn positional_calls_require_an_exact_non_intercepted_body() {
    let mut module = fixture();
    let leaf = reader(&mut module, Mutability::Immutable, &[I::RetV]);
    assert_eq!(positional_target(&module, leaf.0, 1), Some(leaf));
    assert_eq!(positional_target(&module, leaf.0, 0), None);
    assert_eq!(positional_target(&module, u32::MAX, 1), None);
    let name = module.intern_string("foreign.Char.make_ascii_uppercase");
    module.functions[leaf.0 as usize].name = name;
    assert_eq!(positional_target(&module, leaf.0, 1), None);
}

#[test]
fn a_cold_non_forwarding_call_must_still_be_inside_the_verified_prefix() {
    let mut module = fixture();
    let mode = Mutability::Immutable;
    let conditional = reader(
        &mut module,
        mode,
        &[
            I::JmpIf {
                cond: INDEX,
                offset: 2,
            },
            I::Call {
                func_id: 1,
                args: RegRange::new(VALUE, 1),
                dst: FIELD,
            },
            I::RetV,
        ],
    );
    let second = reader(&mut module, mode, &[I::RetV]);
    assert_eq!(second, FunctionId(1));
    let mut builder = RecordReaders::default();
    builder
        .add(&module, conditional, ROOT, RECORD, false)
        .unwrap();
    assert_eq!(builder.readers.len(), 1);
    let guard = builder.finish().unwrap();
    assert_eq!(guard.highest, Some(second));
    assert!(guard.observed.is_empty());

    let mut state = InterpreterState::new(std::sync::Arc::new(module));
    state.registers.prepare_entry();
    for (verified, expected) in [(1, false), (2, true), (0, false)] {
        state.transient.admit(&state.module, verified);
        let previous = state.transient.enter(0, &state.module);
        assert_eq!(guard.permitted(&state), expected, "prefix {verified}");
        state.transient.leave(previous);
        assert!(!guard.permitted(&state));
    }
}

#[test]
fn return_guard_joins_prefixes_without_merging_equal_pcs_across_frames() {
    use crate::interpreter::transient::verified_return;
    let mut module = fixture();
    let first = reader(&mut module, Mutability::Immutable, &[I::RetV]);
    let second = reader(&mut module, Mutability::Immutable, &[I::RetV]);
    let mut state = InterpreterState::new(std::sync::Arc::new(module));
    state.registers.prepare_entry();
    let guard = |id, observed| {
        let mut checks = RecordReaders::default();
        checks.require_verified(id);
        if observed {
            checks.require_observed(id, 17).unwrap();
        }
        checks.finish().unwrap()
    };
    for (caller, producer) in [(first, second), (second, first)] {
        let pair = |observed| {
            guard(caller, observed)
                .with_callee(guard(producer, observed))
                .unwrap()
        };
        let direct = pair(false);
        let unresolved = pair(true);
        assert_eq!(
            unresolved.observed.as_slice(),
            &[(caller, 17), (producer, 17)]
        );
        for (verified, expected) in [(1, false), (2, true), (0, false)] {
            state.transient.admit(&state.module, verified);
            let previous = state.transient.enter(0, &state.module);
            assert_eq!(direct.permitted_with(&state, verified_return), expected);
            assert!(!unresolved.permitted_with(&state, verified_return));
            let visits = std::cell::Cell::new(0);
            assert_eq!(
                direct.permitted_with(&state, |vm, id| {
                    visits.set(visits.get() + 1);
                    assert_eq!(id, second);
                    verified_entry(vm, id)
                }),
                expected
            );
            assert_eq!(visits.get(), 1);
            assert!(!unresolved.permitted(&state));
            state.transient.leave(previous);
            assert!(!direct.permitted_with(&state, verified_return));
        }
    }
    assert!(
        guard(first, false)
            .with_callee(ReaderGuard::default())
            .is_none()
    );
    assert!(
        ReaderGuard::default()
            .with_callee(guard(first, false))
            .is_none()
    );
}

#[test]
fn failed_reader_does_not_raise_a_previously_proved_prefix() {
    let mut module = fixture();
    let mode = Mutability::Immutable;
    let first = reader(&mut module, mode, &[I::RetV]);
    let bad = reader(&mut module, mode, &[project(), I::Ret { value: FIELD }]);
    let mut builder = RecordReaders::default();
    builder.add(&module, first, ROOT, RECORD, false).unwrap();
    builder.require_observed(first, 17).unwrap();
    assert!(builder.add(&module, bad, ROOT, RECORD, false).is_none());
    let guard = builder.finish().unwrap();
    assert_eq!(guard.highest, Some(first));
    assert_eq!(guard.observed.as_slice(), &[(first, 17)]);
    assert!(RecordReaders::default().finish().is_none());
}

#[test]
fn forwarded_loan_requires_the_full_reader_graph_and_rolls_back_on_miss() {
    let mut module = fixture();
    let mode = Mutability::Immutable;
    let mut proofs = RecordReaders::default();
    for result in [FIELD, VALUE] {
        let leaf = reader(
            &mut module,
            mode,
            &[project(), read(), I::Ret { value: result }],
        );
        let mut target = leaf;
        for _ in 0..2 {
            target = reader(
                &mut module,
                mode,
                &[
                    I::Mov {
                        src: ROOT,
                        dst: FIELD,
                    },
                    I::Call {
                        dst: VALUE,
                        func_id: target.0,
                        args: RegRange::new(FIELD, 1),
                    },
                    I::Ret { value: VALUE },
                ],
            );
        }
        for _ in 0..2 {
            let ok = proofs.add(&module, target, ROOT, RECORD, false).is_some();
            assert_eq!(ok, result == VALUE);
            assert_eq!(proofs.readers.len(), if ok { 3 } else { 0 });
            assert_eq!(proofs.reader_sites, if ok { 2 } else { 0 });
            assert_eq!(proofs.guard.highest, ok.then_some(target));
            assert_eq!(proofs.field_stores(), FieldStores::Absent);
            assert!(proofs.guard.observed.is_empty());
        }
    }
}

fn safe_failure(ops: &[I], loan: usize) -> bool {
    let mut module = fixture();
    let f = reader(&mut module, Mutability::Immutable, ops);
    let body = Body::read(&module, module.get_function(f).unwrap()).unwrap();
    overwritten_on_success(&body, FIELD, loan).is_some()
}

#[test]
fn earlier_cleanup_must_have_closed_on_every_path_to_the_loan() {
    let mut ops = [
        I::TryBegin { handler_offset: 4 },
        I::Nop,
        I::TryEnd,
        I::Jmp { offset: 3 },
        I::DropTyped {
            src: FIELD,
            type_ref: TypeRef::Concrete(TypeId::INT),
        },
        I::RethrowException,
        I::Nop,
        I::Ref {
            src: ROOT,
            dst: FIELD,
        },
        I::Mov {
            src: FIELD,
            dst: Reg(4),
        },
        I::Call {
            dst: FIELD,
            func_id: 1,
            args: RegRange::new(Reg(4), 1),
        },
        I::Ret { value: FIELD },
    ];
    assert!(safe_failure(&ops, 7));
    // An exit from the loop bypasses TryEnd.
    ops[1] = I::JmpIf {
        cond: Reg(5),
        offset: 5,
    };
    assert!(!safe_failure(&ops, 7));
    // TryEnd would only pop the inner handler.
    ops[1] = I::TryBegin { handler_offset: 4 };
    assert!(!safe_failure(&ops, 7));
    // A different registration shares exactly the same target.
    ops[1] = I::Nop;
    ops[6] = I::TryBegin { handler_offset: -2 };
    assert!(!safe_failure(&ops, 7));
}

#[test]
fn excluded_cleanup_is_still_reachable_from_an_outer_handler() {
    let mut ops = [
        I::TryBegin { handler_offset: 10 },
        I::TryBegin { handler_offset: 3 },
        I::TryEnd,
        I::Jmp { offset: 3 },
        I::Ret { value: FIELD },
        I::RethrowException,
        I::RefLocal {
            src: ROOT,
            dst: FIELD,
        },
        I::Mov {
            src: FIELD,
            dst: Reg(4),
        },
        I::Call {
            dst: FIELD,
            func_id: 1,
            args: RegRange::new(Reg(4), 1),
        },
        I::Ret { value: FIELD },
        I::LoadUnit { dst: FIELD },
        I::Jmp { offset: -7 },
    ];
    assert!(safe_failure(&ops, 6));
    ops[10] = I::Nop;
    assert!(!safe_failure(&ops, 6));
}

#[test]
fn cold_store_through_forwarded_loans_is_sticky_only_after_graph_success() {
    let mut module = fixture();
    let mode = Mutability::Mutable;
    let mut proofs = RecordReaders::default();
    let root = reader(&mut module, mode, &[I::RetV]);
    proofs.add(&module, root, ROOT, RECORD, true).unwrap();
    for escaped in [true, false] {
        let mut target = reader(
            &mut module,
            mode,
            &[
                project(),
                I::LoadI {
                    dst: INDEX,
                    value: 0,
                },
                I::LoadTrue { dst: Reg(6) },
                I::JmpIf {
                    cond: Reg(6),
                    offset: 3,
                },
                I::LoadI {
                    dst: VALUE,
                    value: 7,
                },
                store(),
                if escaped {
                    I::Ret { value: FIELD }
                } else {
                    I::RetV
                },
            ],
        );
        for _ in 0..2 {
            target = reader(
                &mut module,
                mode,
                &[
                    I::Mov {
                        src: ROOT,
                        dst: FIELD,
                    },
                    I::Call {
                        dst: VALUE,
                        func_id: target.0,
                        args: RegRange::new(FIELD, 1),
                    },
                    I::RetV,
                ],
            );
        }
        assert_eq!(
            proofs.add(&module, target, ROOT, RECORD, true).is_some(),
            !escaped
        );
        if escaped {
            assert_eq!(proofs.field_stores(), FieldStores::Absent);
            assert_eq!(proofs.readers.len(), 1);
        } else {
            // Reusing a checked node or adding a dynamic edge cannot clear a write.
            proofs.add(&module, target, ROOT, RECORD, true).unwrap();
            proofs.require_observed(root, 1).unwrap();
            assert_eq!(proofs.field_stores(), FieldStores::Possible);
        }
    }
}
