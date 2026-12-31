//! Portable memory operations borrow only the current VM's live, disjoint
//! storage. Ordinary indexed reads observe stores from the private window.
use super::*;
use crate::{
    TypeId,
    bytecode::encode_instruction,
    instruction::{Instruction, Opcode},
    interpreter::{
        CbgrTarget, CbgrViolationKind, Interpreter, InterpreterError, ObjectHeader,
        dispatch_table::{
            DISPATCH_TABLE,
            handlers::{cbgr_helpers, list_storage},
        },
    },
    module::{FunctionDescriptor, FunctionId, VbcModule},
    value::Capabilities,
};

const OWNER: Reg = Reg(0);
const INDEX: Reg = Reg(1);
const VALUE: Reg = Reg(2);
const OUT: Reg = Reg(3);

fn frame(words: &[Value]) -> Interpreter {
    frame_with_module(words, VbcModule::new("portable_arrays".into()))
}

fn frame_with_module(words: &[Value], mut module: VbcModule) -> Interpreter {
    let mut f = FunctionDescriptor::new(module.intern_string("read"));
    f.id = FunctionId(0);
    f.register_count = 6;
    encode_instruction(
        &Instruction::GetE {
            dst: OUT,
            arr: OWNER,
            idx: INDEX,
        },
        &mut module.bytecode,
    );
    encode_instruction(&Instruction::Ret { value: OUT }, &mut module.bytecode);
    f.bytecode_length = module.bytecode.len() as u32;
    module.add_function(f);
    let mut vm = Interpreter::new(module.into());
    vm.state
        .call_stack
        .push_frame(FunctionId(0), 6, 0, OWNER)
        .unwrap();
    vm.state.registers.push_frame(6);
    vm.state.registers.prepare_entry();
    vm.state.config.cbgr_enabled = true;
    let owner = vm.alloc_list(words).unwrap();
    vm.state.set_reg(OWNER, owner);
    vm
}

fn param(element: ArrayElemKind, writable: bool) -> VerifiedArrayViewParam {
    VerifiedArrayViewParam {
        param_idx: OWNER.0,
        view_idx: 0,
        kind: ViewKind::DynamicArray { elem: element },
        writable,
    }
}

fn read(state: &mut InterpreterState, index: i64) -> Result<Value, InterpreterError> {
    state.set_reg(INDEX, Value::from_i64(index));
    state.set_pc(1);
    DISPATCH_TABLE[Opcode::GetE as usize](state)?;
    Ok(state.get_reg(OUT))
}

#[test]
fn ordered_store_survives_the_next_miss_and_is_visible_to_dispatch() {
    for (kind, initial, update) in [
        (
            ArrayElemKind::Int,
            Value::from_i64(12),
            Value::from_i64(-17),
        ),
        (
            ArrayElemKind::Float,
            Value::from_f64(0.5),
            Value::from_f64(-0.0),
        ),
    ] {
        let mut vm = frame(&[initial, initial]);
        let state = &mut vm.state;
        let params = [param(kind, true)];
        let idx = Value::from_i64(1);
        let original = read(state, 1).unwrap();
        state.set_reg(VALUE, update);
        let steps = state.global_instruction_count;
        let pc = state.pc();
        let mut arrays = Arrays::borrow(state, &params).unwrap();
        let (_, mut views) = arrays.segment();
        assert_eq!(
            views.get(0, OWNER, idx).unwrap().to_bits(),
            original.to_bits()
        );
        assert!(arrays.store_word(0, OWNER, idx, update));
        let (current, mut views) = arrays.segment();
        assert_eq!(
            (current.pc(), current.global_instruction_count),
            (pc, steps)
        );
        assert_eq!(
            views.get(0, OWNER, idx).unwrap().to_bits(),
            update.to_bits()
        );
        for bad in [
            Value::from_i64(-1),
            Value::from_i64(2),
            Value::from_i128(1i128 << 100),
            Value::from_f64(0.0),
        ] {
            assert!(arrays.segment().1.get(0, OWNER, bad).is_none());
            assert!(!arrays.store_word(0, OWNER, bad, initial));
        }
        assert!(matches!(
            read(state, 2),
            Err(InterpreterError::IndexOutOfBounds { .. })
        ));
        assert_eq!(read(state, 0).unwrap().to_bits(), initial.to_bits());
        assert_eq!(read(state, 1).unwrap().to_bits(), update.to_bits());
    }
}

#[test]
fn store_uses_pending_words_without_publishing_or_retiring_registers() {
    let mut vm = frame(&[Value::from_i64(11), Value::from_i64(19)]);
    let state = &mut vm.state;
    let stale_index = Value::from_i64(0);
    let stale_value = Value::from_i64(31);
    state.set_reg(INDEX, stale_index);
    state.set_reg(VALUE, stale_value);
    let snapshot = |s: &InterpreterState| {
        [OWNER, INDEX, VALUE, OUT].map(|reg| {
            let slot = s.reg_base() + u32::from(reg.0);
            (
                s.get_reg(reg).to_bits(),
                s.registers.get_generation_epoch(slot),
            )
        })
    };
    let before = snapshot(state);
    let index = Value::from_i64(1);
    let value = Value::from_i64(23);
    let mut arrays = Arrays::borrow(state, &[param(ArrayElemKind::Int, true)]).unwrap();
    assert!(arrays.store_word(0, OWNER, index, value));
    // A pending DropTyped produces unit. Never borrow the earlier scalar
    // from the physical register to make a subsequent store succeed.
    assert!(!arrays.store_word(0, OWNER, Value::unit(), stale_value));
    assert!(!arrays.store_word(0, OWNER, index, Value::unit()));
    assert_eq!(snapshot(state), before);
    assert_eq!(read(state, 0).unwrap().try_as_i64(), Some(11));
    assert_eq!(read(state, 1).unwrap().to_bits(), value.to_bits());
}

#[test]
fn mismatched_storage_identity_or_live_length_cannot_authorize_a_store() {
    let mut vm = frame(&[Value::from_i64(11)]);
    let state = &mut vm.state;
    let mut arrays = Arrays::borrow(state, &[param(ArrayElemKind::Int, true)]).unwrap();
    let index = Value::from_i64(0);
    let value = Value::from_i64(23);
    // Simulate stale admission without mutating or dereferencing an address.
    let original = arrays.views[0].as_ref().unwrap().backing;
    arrays.views[0].as_mut().unwrap().backing = 0;
    assert!(!arrays.store_word(0, OWNER, index, value));
    let view = arrays.views[0].as_mut().unwrap();
    view.backing = original;
    view.len += 1;
    assert!(!arrays.store_word(0, OWNER, index, value));
    assert_eq!(read(state, 0).unwrap().try_as_i64(), Some(11));
}

#[test]
fn segments_borrow_only_touched_lists_and_observe_each_store() {
    let mut vm = frame(&[Value::from_i64(1)]);
    let other = vm.alloc_list(&[Value::from_i64(7)]).unwrap();
    let mut reader = param(ArrayElemKind::Int, false);
    reader.param_idx = 5;
    reader.view_idx = 1;
    let idx = Value::from_i64(0);
    let state = &mut vm.state;
    state.set_reg(Reg(5), other);
    state.set_reg(INDEX, idx);
    let mut arrays = Arrays::borrow(state, &[param(ArrayElemKind::Int, true), reader]).unwrap();
    for (old, next) in [(1, 2), (2, 3)] {
        let (_, mut views) = arrays.segment();
        assert!(views.lists.iter().all(Option::is_none));
        assert_eq!(views.get(0, OWNER, idx).unwrap().try_as_i64(), Some(old));
        assert!(views.lists[0].is_some());
        assert!(views.lists[1].is_none());
        assert!(arrays.store_word(0, OWNER, idx, Value::from_i64(next)));
    }
    let (_, mut views) = arrays.segment();
    assert!(views.lists.iter().all(Option::is_none));
    assert_eq!(views.get(1, Reg(5), idx).unwrap().try_as_i64(), Some(7));
    assert!(views.lists[0].is_none());
    assert_eq!(views.get(0, OWNER, idx).unwrap().try_as_i64(), Some(3));
    assert!(!arrays.store_word(1, Reg(5), idx, Value::from_i64(3)));
    assert_eq!(read(state, 0).unwrap().try_as_i64(), Some(3));
}

#[test]
fn publication_cannot_redirect_an_admitted_store_to_a_substitute_owner() {
    let mut vm = frame(&[Value::from_i64(1)]);
    let substitute = vm.alloc_list(&[Value::from_i64(2)]).unwrap();
    let state = &mut vm.state;
    let base = state.reg_base();
    let original = state.get_reg(OWNER);
    let idx = Value::from_i64(0);
    let value = Value::from_i64(3);
    state.set_reg(INDEX, idx);
    state.set_reg(VALUE, value);
    let mut arrays = Arrays::borrow(state, &[param(ArrayElemKind::Int, true)]).unwrap();
    let (_, mut views) = arrays.segment();
    assert_eq!(views.get(0, OWNER, idx).unwrap().try_as_i64(), Some(1));
    // Simulate a malformed publication set, bypassing the linker's guard.
    arrays.registers_mut().set(base, OWNER, substitute);
    assert!(!arrays.store_word(0, OWNER, idx, value));
    let (_, mut views) = arrays.segment();
    assert!(views.get(0, OWNER, idx).is_none());
    assert_eq!(read(state, 0).unwrap().try_as_i64(), Some(2));
    state.set_reg(OWNER, original);
    assert_eq!(read(state, 0).unwrap().try_as_i64(), Some(1));
}

#[test]
fn tag_and_view_checks_guard_both_the_old_and_incoming_word() {
    let mut vm = frame(&[Value::from_i64(8), Value::from_bool(true)]);
    let index = Value::from_i64(0);
    let int = param(ArrayElemKind::Int, true);
    let mut arrays = Arrays::borrow(&mut vm.state, &[int]).unwrap();
    let (_, mut views) = arrays.segment();
    assert!(views.get(0, OWNER, Value::from_i64(1)).is_none());
    assert!(views.get(1, OWNER, index).is_none());
    assert!(views.get(0, INDEX, index).is_none());
    assert!(!arrays.store_word(0, OWNER, Value::from_i64(1), index));
    assert!(!arrays.store_word(0, OWNER, index, Value::from_f64(1.0)));
    assert!(!arrays.store_word(1, OWNER, index, index));
    assert!(!arrays.store_word(0, INDEX, index, index));
    let mut arrays = Arrays::borrow(&mut vm.state, &[param(ArrayElemKind::Int, false)]).unwrap();
    assert!(!arrays.store_word(0, OWNER, index, index));
    assert!(Arrays::borrow(&mut vm.state, &[]).is_some());
    assert_eq!(read(&mut vm.state, 0).unwrap().try_as_i64(), Some(8));
    assert_eq!(read(&mut vm.state, 1).unwrap().try_as_bool(), Some(true));
}

#[test]
fn simultaneous_views_reject_even_distinct_headers_sharing_storage() {
    let mut vm = frame(&[Value::from_i64(11)]);
    let state = &mut vm.state;
    let first = state.get_reg(OWNER);
    let mut second = param(ArrayElemKind::Int, true);
    second.param_idx = 5;
    second.view_idx = 1;
    let params = [param(ArrayElemKind::Int, false), second];
    state.set_reg(Reg(5), first);
    assert!(Arrays::borrow(state, &params).is_none());
    let fields = first.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE);
    let mut descriptor = [0u8; 3 * size_of::<Value>()];
    descriptor.copy_from_slice(state.heap.get_object(fields).unwrap().data_slice());
    let alias = state
        .heap
        .alloc_with_init(TypeId::LIST, descriptor.len(), |out| {
            out.copy_from_slice(&descriptor);
        })
        .unwrap();
    state.set_reg(Reg(5), Value::from_ptr(alias.as_ptr()));
    assert!(Arrays::borrow(state, &params).is_none());
    let separate = vm.alloc_list(&[Value::from_i64(13)]).unwrap();
    vm.state.set_reg(Reg(5), separate);
    let arrays = Arrays::borrow(&mut vm.state, &params).unwrap();
    let (_, mut views) = arrays.segment();
    assert_eq!(
        views
            .get(1, Reg(5), Value::from_i64(0))
            .unwrap()
            .try_as_i64(),
        Some(13)
    );
}

#[test]
fn permissions_are_reacquired_for_the_header_and_the_buffer() {
    for descriptor in [true, false] {
        let mut vm = frame(&[11, 19, 29].map(Value::from_i64));
        let state = &mut vm.state;
        let owner = state.get_reg(OWNER);
        let params = [param(ArrayElemKind::Int, true)];
        let mut views = Arrays::borrow(state, &params).unwrap();
        let middle = Value::from_i64(1);
        assert!(views.store_word(0, OWNER, middle, Value::from_i64(37)));
        let backing = views.views[0].as_ref().unwrap().backing;
        let address = if descriptor {
            owner.as_ptr::<ObjectHeader>().addr()
        } else {
            backing
        };
        // Use the saved address only for lookup. The object returned by the
        // heap carries the allocation's own pointer.
        let mut target = views.state.heap.get_live_header(address).unwrap();
        // SAFETY: the fixture's descriptor and managed backing are live.
        // The exclusive VM borrow holds only metadata. No read loan survives.
        unsafe { target.as_mut().attenuate_capabilities(!Capabilities::WRITE) };
        assert!(!views.store_word(0, OWNER, middle, Value::from_i64(99)));
        assert_eq!(state.get_reg(OWNER).to_bits(), owner.to_bits());
        assert_eq!(DirectList::borrow(state, owner).unwrap().len(), 3);
        assert!(Arrays::borrow(state, &params).is_none());
        assert!(!list_storage::store_frame_word(
            state,
            owner,
            backing,
            3,
            0,
            Value::from_i64(99),
        ));
        assert_eq!(
            [0, 1, 2].map(|i| read(state, i).unwrap().to_bits()),
            [11, 37, 29].map(|n| Value::from_i64(n).to_bits())
        );
        let reads = [param(ArrayElemKind::Int, false)];
        assert!(Arrays::borrow(state, &reads).is_some());
        let mut target = state.heap.get_live_header(address).unwrap();
        // SAFETY: the same allocation remains live and no read loan survives.
        unsafe { target.as_mut().attenuate_capabilities(!Capabilities::READ) };
        assert!(Arrays::borrow(state, &reads).is_none());
    }
}

#[test]
fn second_store_rechecks_interior_loans_without_publishing_the_window() {
    for mutable in [false, true] {
        let mut vm = frame(&[11, 19, 29].map(Value::from_i64));
        let state = &mut vm.state;
        let owner = state.get_reg(OWNER);
        let index = Value::from_i64(1);
        state.set_reg(INDEX, Value::from_i64(2));
        state.set_reg(VALUE, Value::from_i64(41));
        let mut arrays = Arrays::borrow(state, &[param(ArrayElemKind::Int, true)]).unwrap();
        let backing = arrays.views[0].as_ref().unwrap().backing;
        let slot = backing + OBJECT_HEADER_SIZE + size_of::<Value>();
        assert!(arrays.store_word(0, OWNER, index, Value::from_i64(37)));

        // Inject a loan into the current visit, keeping the same owner,
        // buffer and length. The second store must consult the current slot.
        if mutable {
            assert!(arrays.state.cbgr_mutable_ptrs.insert(slot));
        } else {
            let epoch = arrays.state.heap.epoch();
            assert!(
                arrays
                    .state
                    .cbgr_ref_creation_epoch
                    .insert(slot, epoch)
                    .is_none()
            );
        }
        assert!(!arrays.store_word(0, OWNER, index, Value::from_i64(99)));
        if mutable {
            assert!(arrays.state.cbgr_mutable_ptrs.remove(&slot));
        } else {
            assert!(arrays.state.cbgr_ref_creation_epoch.remove(&slot).is_some());
        }
        let expected = [11, 37, 29].map(|n| Value::from_i64(n).to_bits());
        let (current, mut segment) = arrays.segment();
        assert_eq!(current.get_reg(OWNER).to_bits(), owner.to_bits());
        assert_eq!(DirectList::borrow(current, owner).unwrap().len(), 3);
        assert_eq!(current.get_reg(INDEX).try_as_i64(), Some(2));
        assert_eq!(current.get_reg(VALUE).try_as_i64(), Some(41));
        assert_eq!(
            [0, 1, 2].map(|i| segment.get(0, OWNER, Value::from_i64(i)).unwrap().to_bits()),
            expected
        );
        assert_eq!(
            [0, 1, 2].map(|i| read(state, i).unwrap().to_bits()),
            expected
        );
    }
}

#[test]
fn interior_loans_exclude_the_borrowed_word_before_access() {
    let mut vm = frame(&[Value::from_i64(11), Value::from_i64(19)]);
    let state = &mut vm.state;
    let params = [param(ArrayElemKind::Int, true)];
    let views = Arrays::borrow(state, &params).unwrap();
    let address =
        views.views[0].as_ref().unwrap().backing + OBJECT_HEADER_SIZE + size_of::<Value>();
    let first = Value::from_i64(0);
    let second = Value::from_i64(1);
    for mutable in [false, true] {
        if mutable {
            state.cbgr_mutable_ptrs.insert(address);
        } else {
            state
                .cbgr_ref_creation_epoch
                .insert(address, state.heap.epoch());
        }
        let mut arrays = Arrays::borrow(state, &params).unwrap();
        let (_, mut views) = arrays.segment();
        assert!(views.get(0, OWNER, first).is_some());
        assert!(views.get(0, OWNER, second).is_none());
        assert!(!arrays.store_word(0, OWNER, second, first));
        state.cbgr_mutable_ptrs.remove(&address);
        state.cbgr_ref_creation_epoch.remove(&address);
    }
    assert_eq!(read(state, 1).unwrap().try_as_i64(), Some(19));
}

#[test]
fn references_stale_generations_and_active_projections_stay_on_dispatch() {
    let mut vm = frame(&[Value::from_i64(19)]);
    let state = &mut vm.state;
    let owner = state.get_reg(OWNER);
    let params = [param(ArrayElemKind::Int, true)];
    state.set_reg(Reg(4), owner);
    let reference = Value::cbgr_regref(4, state.registers.get_generation(4), true);
    state.set_reg(OWNER, reference);
    assert!(Arrays::borrow(state, &params).is_none());
    state.registers.bump_generation(4);
    state.set_reg(Reg(4), owner);
    assert!(Arrays::borrow(state, &params).is_none());
    assert!(matches!(read(state, 0),
        Err(InterpreterError::CbgrPanic { failure, .. })
            if failure.kind == CbgrViolationKind::GenerationMismatch
                && failure.target == CbgrTarget::Register(4)));
    state.set_reg(OWNER, owner);
    let place = cbgr_helpers::resolve_receiver_place(state, owner).unwrap();
    let ticket = list_storage::project_element(state, &place, 0)
        .unwrap()
        .unwrap();
    assert!(Arrays::borrow(state, &params).is_none());
    state.set_reg(OWNER, ticket);
    assert!(Arrays::borrow(state, &params).is_none());
}

const ROW: TypeId = TypeId(TypeId::FIRST_USER);

fn record_with(state: &mut InterpreterState, fields: &[Value]) -> Value {
    let object = state
        .heap
        .alloc_with_init(ROW, size_of_val(fields), |data| {
            for (slot, field) in data.chunks_exact_mut(size_of::<Value>()).zip(fields) {
                slot.copy_from_slice(&field.to_bits().to_ne_bytes());
            }
        })
        .unwrap();
    Value::from_ptr(object.as_ptr())
}

fn row_module(two_fields: bool) -> VbcModule {
    use crate::types::{FieldDescriptor, TypeDescriptor, TypeRef};

    let mut module = VbcModule::new("portable_row".into());
    let mut row = TypeDescriptor {
        id: ROW,
        name: module.intern_string("Row"),
        kind: TypeKind::Record,
        ..Default::default()
    };
    row.fields.push(FieldDescriptor {
        name: module.intern_string("values"),
        type_ref: TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::INT)),
            length: 2,
        },
        ..Default::default()
    });
    if two_fields {
        row.fields.push(FieldDescriptor {
            name: module.intern_string("samples"),
            type_ref: TypeRef::Instantiated {
                base: TypeId::LIST,
                args: [TypeRef::Concrete(TypeId::FLOAT)].into(),
            },
            ..Default::default()
        });
    }
    module.add_type(row);
    module
}

fn row_views(field_count: u16) -> [VerifiedArrayViewParam; 2] {
    [
        VerifiedArrayViewParam {
            param_idx: OWNER.0,
            view_idx: 0,
            kind: ViewKind::Record {
                type_id: ROW,
                field_count,
            },
            writable: false,
        },
        VerifiedArrayViewParam {
            param_idx: OWNER.0,
            view_idx: 1,
            kind: ViewKind::RecordFieldArray {
                owner_view_idx: 0,
                field_idx: 0,
                elem: ArrayElemKind::Int,
                fixed_len: Some(2),
            },
            writable: false,
        },
    ]
}

fn row() -> (Interpreter, Value, [VerifiedArrayViewParam; 2]) {
    let mut vm = frame_with_module(&[11, 19].map(Value::from_i64), row_module(false));
    let list = vm.state.get_reg(OWNER);
    let root = record_with(&mut vm.state, &[list]);
    vm.state.set_reg(OWNER, root);
    (vm, list, row_views(1))
}

#[test]
fn projected_field_reads_match_getf_gete_and_end_before_publication() {
    let (mut vm, list, params) = row();
    let other = vm.alloc_list(&[37, 41].map(Value::from_i64)).unwrap();
    let state = &mut vm.state;
    let root = state.get_reg(OWNER);
    super::super::super::memory_collections::get_field(state, OUT, OWNER, 0).unwrap();
    assert_eq!(state.get_reg(OUT).to_bits(), list.to_bits());
    state.set_reg(OWNER, list);
    let word = read(state, 1).unwrap();
    state.set_reg(OWNER, root);
    let mut arrays = Arrays::borrow(state, &params).unwrap();
    let (_, mut segment) = arrays.segment();
    assert!(segment.field(0, OWNER).is_none());
    assert!(segment.field(1, INDEX).is_none());
    assert!(segment.field(u8::MAX, OWNER).is_none());
    let projected = segment.field(1, OWNER).unwrap();
    assert_eq!(projected.to_bits(), list.to_bits());
    let i = Value::from_i64(1);
    assert_eq!(
        segment.get_field(1, projected, i).unwrap().to_bits(),
        word.to_bits()
    );
    // The cached read loan must still compare the window's actual word.
    assert!(segment.get_field(1, other, i).is_none());
    assert!(
        segment
            .get_field(1, projected, Value::from_i64(2))
            .is_none()
    );
    assert!(segment.get(1, OWNER, i).is_none());
    assert!(!arrays.store_word(1, OWNER, i, i));
    arrays.registers_mut().set(0, OUT, projected);
    let (_, mut expired) = arrays.segment();
    assert!(expired.field(1, OWNER).is_none());
    assert!(expired.get_field(1, projected, i).is_none());
    assert_eq!(state.get_reg(OUT).to_bits(), projected.to_bits());

    // Re-enter the same plan with a new receiver and a different list.
    let replacement = record_with(state, &[other]);
    state.set_reg(OWNER, replacement);
    let next = Arrays::borrow(state, &params).unwrap();
    let (_, mut segment) = next.segment();
    assert_eq!(segment.field(1, OWNER).unwrap().to_bits(), other.to_bits());
    assert!(segment.get_field(1, projected, i).is_none());
    assert_eq!(
        segment.get_field(1, other, i).unwrap().try_as_i64(),
        Some(41)
    );
}

#[test]
fn sibling_field_views_require_their_own_source_and_exact_live_length() {
    let mut vm = frame_with_module(&[11, 19].map(Value::from_i64), row_module(true));
    let ints = vm.state.get_reg(OWNER);
    let floats = vm.alloc_list(&[Value::from_f64(-0.0)]).unwrap();
    let [root, first] = row_views(2);
    let second = VerifiedArrayViewParam {
        view_idx: 2,
        kind: ViewKind::RecordFieldArray {
            owner_view_idx: 0,
            field_idx: 1,
            elem: ArrayElemKind::Float,
            fixed_len: None,
        },
        ..first
    };
    let state = &mut vm.state;
    let params = [root, first, second];
    let object = record_with(state, &[ints, floats]);
    state.set_reg(OWNER, object);
    let arrays = Arrays::borrow(state, &params).unwrap();
    let (_, mut segment) = arrays.segment();
    let idx = Value::from_i64(0);
    for (view, owner, other, expected) in [
        (1, ints, floats, Value::from_i64(11)),
        (2, floats, ints, Value::from_f64(-0.0)),
    ] {
        assert_eq!(
            segment.field(view, OWNER).unwrap().to_bits(),
            owner.to_bits()
        );
        assert_eq!(
            segment.get_field(view, owner, idx).unwrap().to_bits(),
            expected.to_bits()
        );
        assert!(segment.get_field(view, other, idx).is_none());
    }
    let slot = object.as_ptr::<u8>().addr() + OBJECT_HEADER_SIZE + size_of::<Value>();
    state
        .cbgr_ref_creation_epoch
        .insert(slot, state.heap.epoch());
    assert!(Arrays::borrow(state, &params).is_none());
    state.cbgr_ref_creation_epoch.remove(&slot);
    for fields in [&[ints][..], &[ints, ints], &[floats, ints]] {
        let invalid = record_with(state, fields);
        state.set_reg(OWNER, invalid);
        assert!(Arrays::borrow(state, &params).is_none());
    }
}

#[test]
fn projection_requires_one_checked_older_reference_or_direct_owner() {
    let (mut vm, list, params) = row();
    let state = &mut vm.state;
    let generation = state.registers.get_generation(0);
    let reference = Value::cbgr_regref(0, generation, false);
    state.set_reg(INDEX, reference);
    let mut same = params;
    for p in &mut same {
        p.param_idx = INDEX.0;
    }
    assert!(Arrays::borrow(state, &same).is_none());
    state
        .call_stack
        .push_frame(FunctionId(0), 6, 0, OWNER)
        .unwrap();
    state.registers.push_frame(6);
    state.registers.prepare_entry();
    for denied in [
        Value::cbgr_regref(0, generation, true),
        Value::cbgr_regref(0, cbgr_helpers::CBGR_NO_CHECK_GENERATION, false),
        // Outside even the reserved window. Never query this slot's generation.
        Value::cbgr_regref(0x10_0000, generation, false),
    ] {
        state.set_reg(OWNER, denied);
        assert!(Arrays::borrow(state, &params).is_none());
    }
    state.set_reg(
        OWNER,
        Value::cbgr_regref(1, state.registers.get_generation(1), false),
    );
    assert!(
        Arrays::borrow(state, &params).is_none(),
        "no second reference hop"
    );
    state.set_reg(OWNER, reference);
    state.config.cbgr_enabled = false;
    assert!(Arrays::borrow(state, &params).is_none());
    state.config.cbgr_enabled = true;
    let arrays = Arrays::borrow(state, &params).unwrap();
    assert_eq!(
        arrays.segment().1.field(1, OWNER).unwrap().to_bits(),
        list.to_bits()
    );
    state.registers.bump_generation(0);
    assert!(Arrays::borrow(state, &params).is_none());
}

#[test]
fn packed_reference_cannot_admit_a_reused_window_or_epoch() {
    let window = 1 << crate::value::CBGR_REGREF_GEN_BITS;
    for seed in [1, window + 1, crate::interpreter::registers::GEN_MAX] {
        let (mut vm, list, params) = row();
        let state = &mut vm.state;
        let root = state.get_reg(OWNER);
        let saved = Value::cbgr_regref(0, state.registers.get_generation(0), false);
        state.call_stack.pop_frame().unwrap();
        state.registers.pop_frame(0);
        if seed != 1 {
            state.registers.seed_observer_generation(0, seed);
        }
        for _ in 0..2 {
            state
                .call_stack
                .push_frame(FunctionId(0), 6, 0, OWNER)
                .unwrap();
            state.registers.push_frame(6);
            state.registers.prepare_entry();
            state.set_reg(OWNER, root);
        }
        state.set_reg(OWNER, saved);
        assert!(Arrays::borrow(state, &params).is_none());
        let fresh = Value::cbgr_regref(0, state.registers.get_generation(0), false);
        state.set_reg(OWNER, fresh);
        // A single GetF may resolve this carrier by its packed generation.
        // A whole segment must decline when generation or epoch was lost.
        super::super::super::memory_collections::get_field(state, OUT, OWNER, 0).unwrap();
        assert_eq!(state.get_reg(OUT).to_bits(), list.to_bits());
        assert_eq!(Arrays::borrow(state, &params).is_some(), seed == 1);
    }
}

#[test]
fn projection_rejects_bad_shape_live_aliases_and_even_disjoint_writers() {
    let (mut vm, list, params) = row();
    let other = vm.alloc_list(&[Value::from_i64(7)]).unwrap();
    let state = &mut vm.state;
    for change in 0..10 {
        let mut bad = params;
        let ViewKind::RecordFieldArray {
            field_idx,
            owner_view_idx,
            fixed_len,
            elem,
        } = &mut bad[1].kind
        else {
            unreachable!()
        };
        match change {
            0 => *owner_view_idx = 1,
            1 => *field_idx = 1,
            2 => *fixed_len = Some(3),
            3 => bad[0].writable = true,
            4 => bad[1].writable = true,
            5 => bad[1].param_idx = INDEX.0,
            6 => *elem = ArrayElemKind::Float,
            7 => *fixed_len = None,
            8 => {
                bad[0].kind = ViewKind::Record {
                    type_id: TypeId::LIST,
                    field_count: 1,
                }
            }
            _ => {
                bad[0].kind = ViewKind::Record {
                    type_id: ROW,
                    field_count: 2,
                }
            }
        }
        assert!(Arrays::borrow(state, &bad).is_none(), "case {change}");
    }
    let mut third = param(ArrayElemKind::Int, false);
    third.view_idx = 2;
    third.param_idx = OUT.0;
    state.set_reg(OUT, list);
    assert!(Arrays::borrow(state, &[params[0], params[1], third]).is_none());
    state.set_reg(OUT, other);
    assert!(Arrays::borrow(state, &[params[0], params[1], third]).is_some());
    third.writable = true;
    assert!(Arrays::borrow(state, &[params[0], params[1], third]).is_none());

    let address = state.get_reg(OWNER).as_ptr::<u8>().addr();
    state.cbgr_mutable_ptrs.insert(address + OBJECT_HEADER_SIZE);
    assert!(Arrays::borrow(state, &params).is_none());
    state
        .cbgr_mutable_ptrs
        .remove(&(address + OBJECT_HEADER_SIZE));
    let mut target = state.heap.get_live_header(address).unwrap();
    // SAFETY: this fixture owns the live record and no array loan survives.
    unsafe { target.as_mut().attenuate_capabilities(!Capabilities::READ) };
    assert!(Arrays::borrow(state, &params).is_none());
}

#[test]
fn projection_declines_conflicting_descriptor_and_element_loans() {
    let (mut vm, list, params) = row();
    let state = &mut vm.state;
    let (_, backing) = DirectList::borrow_frame_input(state, list, None).unwrap();
    let capacity = list.as_ptr::<u8>().addr() + OBJECT_HEADER_SIZE + size_of::<Value>();
    state.cbgr_mutable_ptrs.insert(capacity);
    assert!(Arrays::borrow(state, &params).is_none());
    state.cbgr_mutable_ptrs.remove(&capacity);
    let second = backing + OBJECT_HEADER_SIZE + size_of::<Value>();
    state.cbgr_mutable_ptrs.insert(second);
    let arrays = Arrays::borrow(state, &params).unwrap();
    let (_, mut segment) = arrays.segment();
    assert_eq!(
        segment
            .get_field(1, list, Value::from_i64(0))
            .unwrap()
            .try_as_i64(),
        Some(11)
    );
    assert!(segment.get_field(1, list, Value::from_i64(1)).is_none());
    state.cbgr_mutable_ptrs.remove(&second);
    let place = cbgr_helpers::resolve_receiver_place(state, list).unwrap();
    let _ticket = list_storage::project_element(state, &place, 0)
        .unwrap()
        .unwrap();
    assert!(Arrays::borrow(state, &params).is_none());
}

#[test]
fn wrapped_slot_epoch_cannot_reauthorize_an_old_record_loan() {
    use crate::interpreter::registers::GEN_MAX;

    let (mut vm, _, params) = row();
    let replacement = vm.alloc_list(&[31, 37].map(Value::from_i64)).unwrap();
    let state = &mut vm.state;
    let issued = state.registers.get_generation_epoch(0);
    let saved = Value::cbgr_regref(0, issued.0, false);
    state.call_stack.pop_frame().unwrap();
    state.registers.pop_frame(0);
    // Only fast-forward the inactive generation. Real pushes and pops
    // perform all epoch transitions, including the return to zero.
    for _ in 0..=u16::MAX {
        state.registers.seed_observer_generation(0, GEN_MAX - 1);
        state.registers.push_frame(1);
        state.registers.pop_frame(0);
    }
    let root = record_with(state, &[replacement]);
    for word in [root, saved] {
        state
            .call_stack
            .push_frame(FunctionId(0), 6, 0, OWNER)
            .unwrap();
        state.registers.push_frame(6);
        state.registers.prepare_entry();
        state.set_reg(OWNER, word);
    }
    assert_eq!(state.registers.global_epoch(), 1 << 16);
    assert_eq!(state.registers.get_generation_epoch(0), issued);
    // Single-step GetF resolves the matching packed tag against a new owner.
    super::super::super::memory_collections::get_field(state, OUT, OWNER, 0).unwrap();
    assert_eq!(state.get_reg(OUT).to_bits(), replacement.to_bits());
    assert!(Arrays::borrow(state, &params).is_none());
    state.set_reg(OWNER, root);
    assert!(Arrays::borrow(state, &params).is_some());
}

#[test]
fn only_one_live_immutable_caller_hop_can_feed_an_indexed_read() {
    let mut vm = frame(&[Value::from_i64(5), Value::from_i64(8)]);
    let other = vm.alloc_list(&[Value::from_i64(21)]).unwrap();
    let state = &mut vm.state;
    let list = state.get_reg(OWNER);
    let generation = state.registers.get_generation(0);
    let receiver = Value::cbgr_regref(0, generation, false);
    let params = [param(ArrayElemKind::Int, false)];
    state.set_reg(INDEX, receiver);
    state
        .call_stack
        .push_frame(FunctionId(0), 6, 0, OUT)
        .unwrap();
    state.registers.push_frame(6);
    state.registers.prepare_entry();
    state.set_reg(VALUE, list);
    let local = state.reg_base() + u32::from(VALUE.0);
    for bad in [
        Value::cbgr_regref(0, generation, true),
        Value::cbgr_regref(0, crate::interpreter::registers::GEN_NO_CHECK, false),
        Value::cbgr_regref(1, state.registers.get_generation(1), false),
        Value::cbgr_regref(local, state.registers.get_generation(local), false),
    ] {
        state.set_reg(OWNER, bad);
        assert!(Arrays::borrow(state, &params).is_none());
    }
    state.set_reg(OWNER, receiver);
    assert!(Arrays::borrow(state, &[param(ArrayElemKind::Int, true)]).is_none());
    state.config.cbgr_enabled = false;
    assert!(Arrays::borrow(state, &params).is_none());
    state.config.cbgr_enabled = true;
    let (_, backing) = DirectList::borrow_frame_input(state, list, None).unwrap();
    let second = backing + OBJECT_HEADER_SIZE + size_of::<Value>();
    state.cbgr_mutable_ptrs.insert(second);
    let second_index = Value::from_i64(1);
    let first_index = Value::from_i64(0);
    let mut arrays = Arrays::borrow(state, &params).unwrap();
    assert_eq!(
        arrays
            .segment()
            .1
            .get(0, OWNER, first_index)
            .unwrap()
            .try_as_i64(),
        Some(5)
    );
    assert!(arrays.segment().1.get(0, OWNER, second_index).is_none());
    assert!(!arrays.store_word(0, OWNER, first_index, second_index));
    state.cbgr_mutable_ptrs.remove(&second);
    assert_eq!(read(state, 1).unwrap().try_as_i64(), Some(8));
    let mut arrays = Arrays::borrow(state, &params).unwrap();
    assert_eq!(
        arrays
            .segment()
            .1
            .get(0, OWNER, second_index)
            .unwrap()
            .try_as_i64(),
        Some(8)
    );
    arrays.registers_mut().set(0, OWNER, other);
    assert!(arrays.segment().1.get(0, OWNER, first_index).is_none());
    assert_eq!(read(state, 0).unwrap().try_as_i64(), Some(21));
    state.registers.bump_generation(0);
    assert!(Arrays::borrow(state, &params).is_none());
    assert!(matches!(
        read(state, 0),
        Err(InterpreterError::CbgrPanic { .. })
    ));
}
