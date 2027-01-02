use super::*;
use crate::{
    VbcModule,
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module,
    interpreter::Interpreter,
    serialize::serialize_module,
};
use verum_ast::{ItemKind, decl::ImplKind};
use verum_fast_parser::Parser;

#[test]
fn a_packed_array_requires_its_declared_length_and_scalar_encoding() {
    let mut vm = Interpreter::new(VbcModule::new("packed_copy".into()).into());
    let raw = vm.state.heap.alloc(TypeId::U32, 8).unwrap();
    let value = Value::from_ptr(raw.as_ptr().cast::<u8>());
    let before = vm.state.heap.stats().total_allocs;
    for (id, length) in [(TypeId::U32, 3), (TypeId::U16, 4), (TypeId::F32, 2), (TypeId::TEXT, 2)] {
        let ty = TypeRef::Array { element: Box::new(TypeRef::Concrete(id)), length };
        let error = copy_declared(&mut vm.state, value, &ty).unwrap_err();
        assert!(error.to_string().contains("encoding or extent"), "{error}");
        assert_eq!(vm.state.heap.stats().total_allocs, before);
    }
    let ty = TypeRef::Array { element: Box::new(TypeRef::Concrete(TypeId::I32)), length: 2 };
    let copy = copy_declared(&mut vm.state, value, &ty).unwrap();
    assert_ne!(copy, value);
    assert_eq!(vm.state.heap.stats().total_allocs, before + 1);
}

#[test]
fn typed_array_copies_only_live_slots_and_charges_the_reserved_capacity() {
    let mut vm = Interpreter::new(VbcModule::new("copy_prefix".into()).into());
    let slots = [-0.0, 3.5, 7.25, -4.0].map(Value::from_f64);
    let backing = record(&mut vm, TypeId::LIST, &slots);
    let cap = slots.len();
    let bytes = (3 + cap) * size_of::<Value>();
    // Keep the source live in the same small size class as the destination.
    // The three-word wrappers use a separate class.

    for len in [cap, 2, 0, 3] {
        let source = record(
            &mut vm,
            TypeId::LIST,
            &[Value::from_i64(len as i64), Value::from_i64(cap as i64), backing],
        );
        let ty = TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::FLOAT)),
            length: len as u64,
        };
        let plan = copy_plan::build(&vm.state.module, &ty).unwrap();
        let dirty = vm
            .state
            .heap
            .alloc_with_init(TypeId::U8, cap * size_of::<Value>(), |p| p.fill(0xad))
            .unwrap();
        let old = (dirty.as_ptr(), dirty.generation(), dirty.epoch());
        // SAFETY: the fixture owns the only reference to this slot.
        unsafe { vm.state.heap.free(dirty) };
        let live = vm.state.heap.allocated();
        let before = vm.state.heap.stats().total_allocs;
        let limits = CopyLimits { max_work: 1, max_allocation_bytes: bytes };
        let short = CopyLimits { max_allocation_bytes: bytes - 1, ..limits };
        let error = execute(&mut vm.state, source, &plan, short).unwrap_err();
        assert!(error.to_string().contains(CopyFailure::AllocationLimit.message()));
        assert_eq!(vm.state.heap.stats().total_allocs, before);

        let copied = execute(&mut vm.state, source, &plan, limits).unwrap();
        assert_eq!(vm.state.heap.stats().total_allocs, before + 2);
        assert_eq!(vm.state.heap.allocated() - live, bytes + 2 * heap::OBJECT_HEADER_SIZE);
        assert_eq!(field(copied, 0).as_i64(), len as i64);
        assert_eq!(field(copied, 1).as_i64(), cap as i64);
        let buffer = field(copied, 2);
        assert_ne!(buffer.to_bits(), backing.to_bits());
        let object = vm
            .state
            .heap
            .get_object(buffer.as_ptr::<u8>().wrapping_add(heap::OBJECT_HEADER_SIZE))
            .unwrap();
        assert_eq!(object.type_id(), TypeId::LIST);
        assert!(!object.header().flags.contains(heap::ObjectFlags::HAS_REFS));
        assert_eq!(object.as_ptr(), old.0);
        assert_ne!(object.generation(), old.1);
        assert!(vm.state.heap.validate_reference(&object, old.1, old.2).is_err());
        vm.state.heap.validate_reference(&object, object.generation(), object.epoch()).unwrap();
        for (i, word) in slots.iter().enumerate() {
            let expected = if i < len { word.to_bits() } else { 0 };
            assert_eq!(field(buffer, i).to_bits(), expected);
            assert_eq!(field(backing, i).to_bits(), word.to_bits());
        }
        free(&mut vm, copied);
        free(&mut vm, buffer);
        free(&mut vm, source);
    }
    free(&mut vm, backing);
}

#[test]
fn array_preflight_checks_allocator_extent_for_direct_and_borrowed_storage() {
    use crate::value::{Capabilities, FatRef};
    let mut vm = Interpreter::new(VbcModule::new("physical_prefix".into()).into());
    // A rounded page slot and a standalone allocation. Neither limit
    // includes the header or spare bytes at the end of a size class.
    for n in [17usize, 513] {
        let raw = vm.state.heap.alloc(TypeId::U8, n).unwrap();
        let ptr = raw.as_ptr();
        let direct = Value::from_ptr(ptr.cast::<u8>());
        let mut view = FatRef::slice(
            raw.data_ptr(), raw.generation(), raw.epoch(), Capabilities::READ_ONLY, n as u64,
        );
        view.offset = heap::OBJECT_HEADER_SIZE as u32;
        view.reserved = 1;
        let borrowed = Value::from_fat_ref(view);
        let array = |length| TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::U8)),
            length,
        };
        let exact = copy_plan::build(&vm.state.module, &array(n as u64)).unwrap();
        let larger = copy_plan::build(&vm.state.module, &array(n as u64 + 1)).unwrap();
        let limits = copy_plan::DEFAULT_COPY_LIMITS;
        let before = vm.state.heap.stats().total_allocs;
        for source in [direct, borrowed] {
            preflight(&mut vm.state, source, &exact, limits).unwrap();
        }
        // SAFETY: exclusive test fixture. Perturb only metadata. Preflight
        // on packed U8 records geometry without reading any payload bytes.
        // Restore the header before assertions or allocation.
        unsafe { (*ptr).size += 1 };
        let direct_error = preflight(&mut vm.state, direct, &larger, limits).is_err();
        let view_error = preflight(&mut vm.state, borrowed, &exact, limits).is_err();
        // SAFETY: the same allocation remains exclusively held by this test.
        unsafe { (*ptr).size = n as u32 };
        assert!(direct_error && view_error, "physical bound {n}");
        assert_eq!(vm.state.heap.stats().total_allocs, before);
        free(&mut vm, direct);
    }
}

#[test]
fn packed_array_copies_all_bytes_and_rolls_back_a_late_failure() {
    let mut vm = Interpreter::new(VbcModule::new("packed_bytes".into()).into());
    for bytes in [&[0xff, 0x80, 0x01, 0x42, 0x00][..], &[][..]] {
        let raw = vm
            .state
            .heap
            .alloc_with_init(TypeId::U8, bytes.len(), |dst| dst.copy_from_slice(bytes))
            .unwrap();
        let source = Value::from_ptr(raw.as_ptr().cast::<u8>());
        let ty = TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::U8)),
            length: bytes.len() as u64,
        };
        let plan = copy_plan::build(&vm.state.module, &ty).unwrap();
        let limits = CopyLimits { max_work: 1, max_allocation_bytes: bytes.len() };
        let schedule = preflight(&mut vm.state, source, &plan, limits).unwrap();
        let live = vm.state.heap.allocated();
        let error = transact(&mut vm.state, 1, |tx, state| {
            tx.prepare(state, &schedule.steps[0].operation)?;
            tx.room()
        })
        .unwrap_err();
        assert!(error.to_string().contains("reserved journal"));
        assert_eq!(vm.state.heap.allocated(), live);
        let copied = execute(&mut vm.state, source, &plan, limits).unwrap();
        free(&mut vm, source);
        let object = vm
            .state
            .heap
            .get_object(copied.as_ptr::<u8>().wrapping_add(heap::OBJECT_HEADER_SIZE))
            .unwrap();
        assert_eq!(object.type_id(), TypeId::U8);
        assert_eq!(object.size() as usize, bytes.len());
        assert_eq!(object.data_slice(), bytes);
        free(&mut vm, copied);
    }
}

#[test]
fn overlapping_shared_array_views_copy_independently_and_respect_revocation() {
    use crate::value::Capabilities;
    let mut vm = Interpreter::new(VbcModule::new("copy_views".into()).into());
    let backing = record(&mut vm, TypeId::LIST, &[1, 2, 3].map(Value::from_i64));
    let owner = record(&mut vm, TypeId::LIST, &[Value::from_i64(3), Value::from_i64(3), backing]);
    let address = owner.as_ptr::<u8>().addr();
    let data = backing.as_ptr::<u8>().wrapping_add(heap::OBJECT_HEADER_SIZE);
    let view = vm
        .state
        .heap
        .project_sequence(
            address,
            2,
            backing,
            data,
            None,
            3,
            heap::ProjectionEncoding::Value,
            Capabilities::READ_ONLY,
        )
        .unwrap();
    let left = vm.state.heap.project_subsequence(view, 0, 2, Capabilities::READ_ONLY).unwrap();
    let right = vm.state.heap.project_subsequence(view, 1, 2, Capabilities::READ_ONLY).unwrap();
    let ty = TypeRef::Array { element: Box::new(TypeRef::Concrete(TypeId::INT)), length: 2 };
    let copies = copy_captures(&mut vm.state, &[left, right], &[ty.clone(), ty.clone()]).unwrap();
    let a = field(copies[0], 2);
    let b = field(copies[1], 2);
    assert_ne!(a.to_bits(), b.to_bits());
    assert_ne!(a.to_bits(), backing.to_bits());
    assert_ne!(b.to_bits(), backing.to_bits());
    vm.state.heap.revoke_projections(address);
    let before = vm.state.heap.stats().total_allocs;
    assert!(copy_declared(&mut vm.state, right, &ty).is_err());
    assert_eq!(vm.state.heap.stats().total_allocs, before);
    free(&mut vm, owner);
    free(&mut vm, backing);
    assert_eq!([field(a, 0).as_i64(), field(a, 1).as_i64()], [1, 2]);
    assert_eq!([field(b, 0).as_i64(), field(b, 1).as_i64()], [2, 3]);
    for value in [copies[0], copies[1], a, b] {
        free(&mut vm, value);
    }
}

fn fixture() -> Interpreter {
    let mut protocols = Parser::new(include_str!("../../../../core/base/protocols.vr"))
        .parse_module()
        .unwrap();
    protocols.items.retain(|item| {
        matches!(&item.kind, ItemKind::Module(_))
            || item
                .kind
                .type_or_protocol_name()
                .is_some_and(|name| name.as_str() == "Clone")
    });
    let mut memory = Parser::new(include_str!("../../../../core/base/memory.vr"))
        .parse_module()
        .unwrap();
    memory.items.retain(|item| match &item.kind {
        ItemKind::Module(_) => true,
        ItemKind::Type(decl) => matches!(decl.name.name.as_str(), "Shared" | "SharedInner"),
        ItemKind::Impl(decl) => matches!(&decl.kind, ImplKind::Protocol { protocol, for_type, .. } if protocol.to_string() == "Clone" && verum_ast::pretty::format_type(for_type) == "Shared<T>"),
        _ => false,
    });
    assert_eq!(
        memory.items.len(),
        4,
        "actual header, declarations and complete Clone impl"
    );
    let mut list = Parser::new(include_str!("../../../../core/collections/list.vr"))
        .parse_module()
        .unwrap();
    list.items.retain(|item| {
        matches!(&item.kind, ItemKind::Module(_))
            || item
                .kind
                .type_or_protocol_name()
                .is_some_and(|name| name.as_str() == "List")
    });
    let app = Parser::new(
        r#"
        module app;
        mount core.base.memory.Shared;
        mount core.collections.list.List;
        type Pair is { left: Shared<Int>, right: Shared<Int> };
        type Leaf is { value: Int };
        type Branch is { left: Leaf, right: Leaf };
        type Borrowed is { value: &Int };
        type Node is { children: List<Node> };
        type affine Ticket is { value: Int };
    "#,
    )
    .parse_module()
    .unwrap();
    let sources: List<_> = [&protocols, &memory, &list, &app].into_iter().collect();
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("app"));
    codegen.collect_unit_declarations(&sources).unwrap();
    codegen.resolve_pending_imports();
    codegen
        .compile_unit_items(&sources, ItemFailurePolicy::Strict)
        .unwrap();
    let module = codegen.finalize_module_from_state().unwrap();
    let module = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
    crate::validate::validate_module(&module).unwrap();
    Interpreter::new(module.into())
}
fn owner(module: &VbcModule, name: &str) -> TypeId {
    module
        .types
        .iter()
        .find(|d| {
            module
                .get_string(d.name)
                .is_some_and(|n| n == name || n.ends_with(&format!(".{name}")))
        })
        .unwrap()
        .id
}
fn record(vm: &mut Interpreter, owner: TypeId, fields: &[Value]) -> Value {
    let object = vm.state.heap.alloc(owner, fields.len().max(1) * 8).unwrap();
    // SAFETY: this new exact allocation contains the provided initialized fields.
    unsafe {
        std::ptr::copy_nonoverlapping(fields.as_ptr(), object.data_ptr().cast(), fields.len());
    }
    Value::from_ptr(object.as_ptr().cast::<u8>())
}
fn named(vm: &mut Interpreter, name: &str, fields: &[Value]) -> Value {
    let id = owner(&vm.state.module, name);
    record(vm, id, fields)
}
fn field(value: Value, index: usize) -> Value {
    // SAFETY: each caller retains the exact live allocation and uses a declared slot.
    unsafe {
        value
            .as_ptr::<u8>()
            .add(heap::OBJECT_HEADER_SIZE)
            .cast::<Value>()
            .add(index)
            .read_unaligned()
    }
}
fn free(vm: &mut Interpreter, value: Value) {
    assert!(vm.state.heap.contains(value.as_ptr()));
    // SAFETY: this control owns the exact object; fields are cleaned separately.
    unsafe {
        vm.state
            .heap
            .free(heap::Object::from_raw(value.as_ptr()).unwrap());
    }
}
fn plan(vm: &Interpreter, name: &str) -> CopyPlan {
    copy_plan::build(
        &vm.state.module,
        &TypeRef::Concrete(owner(&vm.state.module, name)),
    )
    .unwrap()
}
fn handles(vm: &mut Interpreter, count: u32, raw: bool) -> (Value, Value, *mut Value) {
    let inner_owner = owner(&vm.state.module, "SharedInner");
    let inner = record(
        vm,
        inner_owner,
        &[
            Value::from_i64(i64::from(count)),
            Value::from_i64(0),
            Value::from_i64(73),
        ],
    );
    let (address, slot) = if raw {
        let raw = super::super::ffi_extended::cbgr_user_allocate(&mut vm.state, 24, 8);
        assert_ne!(raw, 0);
        // SAFETY: both exact extents contain the same three initialized Value slots.
        unsafe {
            std::ptr::copy_nonoverlapping(
                inner.as_ptr::<u8>().add(heap::OBJECT_HEADER_SIZE),
                raw as *mut u8,
                24,
            );
        }
        free(vm, inner);
        (Value::from_i64(raw), raw as *mut Value)
    } else {
        (inner, unsafe {
            inner
                .as_ptr::<u8>()
                .add(heap::OBJECT_HEADER_SIZE)
                .cast::<Value>()
        })
    };
    let shared = named(
        vm,
        "Shared",
        &[address, Value::from_i64(1), Value::from_i64(0)],
    );
    let pair = named(vm, "Pair", &[shared, shared]);
    (pair, shared, slot)
}

#[test]
fn late_shared_overflow_rolls_back_the_whole_unpublished_graph() {
    for raw in [false, true] {
        let mut vm = fixture();
        let (source, shared, slot) = handles(&mut vm, u32::MAX - 1, raw);
        let plan = plan(&vm, "Pair");
        assert!(
            plan.nodes
                .iter()
                .any(|n| matches!(n, CopyNode::Shared { .. }))
        );
        let before_allocs = vm.state.heap.stats().total_allocs;
        let before_frees = vm.state.heap.stats().total_frees;
        let error =
            execute(&mut vm.state, source, &plan, copy_plan::DEFAULT_COPY_LIMITS).unwrap_err();
        assert!(
            error.to_string().contains("nonzero, non-overflowing"),
            "{error}"
        );
        assert_eq!(vm.state.heap.stats().total_allocs - before_allocs, 3);
        assert_eq!(vm.state.heap.stats().total_frees - before_frees, 3);
        // SAFETY: only copied wrappers were retired; the original allocation remains live.
        unsafe {
            assert_eq!(slot.read().try_as_i64(), Some(i64::from(u32::MAX - 1)));
            assert_eq!(slot.add(2).read().try_as_i64(), Some(73));
        }
        assert_eq!(field(source, 0), shared);
        assert_eq!(field(source, 1), shared);
    }
}

#[test]
fn repeated_shared_subgraphs_retain_independently_without_becoming_a_cycle() {
    for raw in [false, true] {
        let mut vm = fixture();
        let (source, original, slot) = handles(&mut vm, 2, raw);
        let plan = plan(&vm, "Pair");
        let copied = execute(&mut vm.state, source, &plan, copy_plan::DEFAULT_COPY_LIMITS).unwrap();
        let first = field(copied, 0);
        let second = field(copied, 1);
        assert_ne!(first, original);
        assert_ne!(second, original);
        assert_ne!(first, second);
        assert_eq!(field(first, 0), field(original, 0));
        assert_eq!(field(second, 0), field(original, 0));
        // SAFETY: publication retains the same original allocation twice.
        unsafe {
            assert_eq!(slot.read().try_as_i64(), Some(4));
            assert_eq!(slot.add(2).read().try_as_i64(), Some(73));
        }
    }
}

#[test]
fn owned_fields_copy_independently_and_survive_original_storage_release() {
    let mut vm = fixture();
    let leaf = named(&mut vm, "Leaf", &[Value::from_i64(73)]);
    let source = named(&mut vm, "Branch", &[leaf, leaf]);
    let plan = plan(&vm, "Branch");
    let copied = execute(&mut vm.state, source, &plan, copy_plan::DEFAULT_COPY_LIMITS).unwrap();
    let left = field(copied, 0);
    let right = field(copied, 1);
    assert_ne!(left, leaf);
    assert_ne!(right, leaf);
    assert_ne!(left, right);
    free(&mut vm, source);
    free(&mut vm, leaf);
    assert_eq!(field(left, 0).try_as_i64(), Some(73));
    assert_eq!(field(right, 0).try_as_i64(), Some(73));
}

#[test]
fn direct_identity_matches_the_full_schedule_and_charges_one_step() {
    let mut vm = Interpreter::new(VbcModule::new("identities".into()).into());
    for (owner, source) in [
        (TypeId::INT, Value::from_i64(17)),
        (TypeId::INT, Value::from_i64(i64::MAX)),
        (TypeId::WORD_SIGNED, Value::from_i64(i64::MIN)),
        (TypeId::FLOAT, Value::from_f64(-0.0)),
        (TypeId::BOOL, Value::from_bool(true)),
        (TypeId::TEXT, Value::from_small_string("λ").unwrap()),
    ] {
        let ty = TypeRef::Concrete(owner);
        let plan = copy_plan::build(&vm.state.module, &ty).unwrap();
        assert!(direct_identity(&ty, source));
        let before = vm.state.heap.stats().total_allocs;
        for max_work in [1, 0] {
            let limits = CopyLimits { max_work, max_allocation_bytes: 0 };
            vm.state.config.typed_copy_limits = limits;
            let scheduled = execute(&mut vm.state, source, &plan, limits);
            let actual = copy_declared(&mut vm.state, source, &ty);
            if max_work == 0 {
                let error = actual.unwrap_err().to_string();
                assert!(error.contains(CopyFailure::WorkLimit.message()), "{error}");
                assert_eq!(error, scheduled.unwrap_err().to_string());
            } else {
                assert_eq!(actual.unwrap().bits(), source.bits());
                assert_eq!(scheduled.unwrap().bits(), source.bits());
            }
        }
        assert_eq!(vm.state.heap.stats().total_allocs, before);
    }
}

#[test]
fn direct_identity_preserves_the_original_projection_and_its_revocation() {
    let mut vm = fixture();
    let leaf = named(&mut vm, "Leaf", &[Value::from_i64(73)]);
    let reference = vm.state.heap.project_object_field(
        leaf.as_ptr::<u8>() as usize,
        0,
        crate::value::Capabilities::READ_ONLY,
    ).unwrap();
    let ty = TypeRef::Reference {
        inner: Box::new(TypeRef::Concrete(TypeId::INT)),
        mutability: crate::types::Mutability::Immutable,
        tier: CbgrTier::Tier0,
    };
    assert!(direct_identity(&ty, reference));
    vm.state.config.typed_copy_limits = CopyLimits { max_work: 1, max_allocation_bytes: 0 };
    let copy = copy_declared(&mut vm.state, reference, &ty).unwrap();
    assert_eq!(copy.bits(), reference.bits());
    assert!(cbgr_helpers::require_reference_write(&vm.state, copy).is_err());
    assert_eq!(cbgr_helpers::read_live_reference(&vm.state, copy).unwrap().as_i64(), 73);
    free(&mut vm, leaf);
    assert!(cbgr_helpers::read_live_reference(&vm.state, copy).is_err());
}

#[test]
fn direct_identity_cannot_admit_owned_storage_or_guess_from_the_carrier() {
    let mut vm = fixture();
    let text = TypeRef::Concrete(TypeId::TEXT);
    let source = Value::from_ptr(vm.state.heap.alloc_text(b"payload").unwrap().as_ptr().cast::<u8>());
    assert!(!direct_identity(&text, source));
    vm.state.config.typed_copy_limits = CopyLimits { max_work: 1, max_allocation_bytes: 0 };
    let error = copy_declared(&mut vm.state, source, &text).unwrap_err();
    assert!(error.to_string().contains(CopyFailure::AllocationLimit.message()), "{error}");
    let immediate = Value::from_small_string("abc").unwrap();
    let affine = TypeRef::Concrete(owner(&vm.state.module, "Ticket"));
    assert!(!direct_identity(&affine, immediate));
    let expected = copy_plan::build(&vm.state.module, &affine).unwrap_err();
    let error = copy_declared(&mut vm.state, immediate, &affine).unwrap_err();
    assert_eq!(error.to_string(), invalid(expected).to_string());
}

#[test]
fn borrowed_fields_keep_the_exact_original_reference() {
    let mut vm = fixture();
    let leaf = named(&mut vm, "Leaf", &[Value::from_i64(73)]);
    let reference = vm
        .state
        .heap
        .project_object_field(
            leaf.as_ptr::<u8>() as usize,
            0,
            crate::value::Capabilities::READ_ONLY,
        )
        .unwrap();
    let source = named(&mut vm, "Borrowed", &[reference]);
    let plan = plan(&vm, "Borrowed");
    let copied = execute(&mut vm.state, source, &plan, copy_plan::DEFAULT_COPY_LIMITS).unwrap();
    assert_eq!(field(copied, 0), reference);
    free(&mut vm, source);
    assert_eq!(
        cbgr_helpers::read_live_reference(&vm.state, field(copied, 0))
            .unwrap()
            .try_as_i64(),
        Some(73)
    );
}

#[test]
fn owning_cycle_and_budget_exhaustion_refuse_before_copying() {
    let mut vm = fixture();
    let node = named(&mut vm, "Node", &[Value::unit()]);
    let backing = record(&mut vm, TypeId::LIST, &[node]);
    let list = record(
        &mut vm,
        TypeId::LIST,
        &[Value::from_i64(1), Value::from_i64(1), backing],
    );
    // SAFETY: initialize the declared child slot before any traversal begins.
    unsafe {
        node.as_ptr::<u8>()
            .add(heap::OBJECT_HEADER_SIZE)
            .cast::<Value>()
            .write(list);
    }
    let plan = plan(&vm, "Node");
    let before = vm.state.heap.stats().total_allocs;
    let error = execute(&mut vm.state, node, &plan, copy_plan::DEFAULT_COPY_LIMITS).unwrap_err();
    assert!(error.to_string().contains("cycle"), "{error}");
    let error = execute(
        &mut vm.state,
        node,
        &plan,
        CopyLimits {
            max_work: 1,
            ..copy_plan::DEFAULT_COPY_LIMITS
        },
    )
    .unwrap_err();
    assert!(error.to_string().contains("work budget"), "{error}");
    assert_eq!(vm.state.heap.stats().total_allocs, before);
}

#[test]
fn real_allocation_refusal_after_preparation_frees_only_new_storage() {
    let mut vm = fixture();
    let (source, _, slot) = handles(&mut vm, 2, false);
    let plan = plan(&vm, "Pair");
    let schedule = preflight(&mut vm.state, source, &plan, copy_plan::DEFAULT_COPY_LIMITS).unwrap();
    let mut transaction = Transaction::new(4).unwrap();
    let before = vm.state.heap.stats().total_frees;
    for step in &schedule.steps {
        transaction.prepare(&mut vm.state, &step.operation).unwrap();
    }
    assert_eq!(transaction.first_retain, 1); // Pair followed by two Shared receipts.
    let error = transaction
        .managed(&mut vm.state, TypeId::LIST, usize::MAX)
        .err()
        .unwrap();
    assert!(
        error
            .to_string()
            .contains(CopyFailure::AllocationFailure.message()),
        "{error}"
    );
    transaction.abort(&mut vm.state).unwrap();
    assert_eq!(vm.state.heap.stats().total_frees - before, 3);
    // SAFETY: no retain occurs until the complete preparation phase succeeds.
    assert_eq!(unsafe { slot.read() }.try_as_i64(), Some(2));
}

#[test]
fn affine_and_callable_values_do_not_gain_identity_copy_authority() {
    let vm = fixture();
    assert!(
        copy_plan::build(
            &vm.state.module,
            &TypeRef::Concrete(owner(&vm.state.module, "Ticket"))
        )
        .is_err()
    );
    let source = Parser::new(
        "fn callback(value: Int)->Int{value} type Holder is { callback: fn(Int)->Int };",
    )
    .parse_module()
    .unwrap();
    let module = VbcCodegen::new().compile_module(&source).unwrap();
    let plan = copy_plan::build(&module, &TypeRef::Concrete(owner(&module, "Holder"))).unwrap();
    assert!(plan.nodes.iter().any(|node| matches!(node, CopyNode::Callable(_))));
    let callback = Value::from_function(module.find_function_by_name("callback").unwrap());
    let mut vm = Interpreter::new(module.into());
    let invalid = named(&mut vm, "Holder", &[Value::unit()]);
    let allocations = vm.state.heap.stats().total_allocs;
    let error = execute(&mut vm.state, invalid, &plan, copy_plan::DEFAULT_COPY_LIMITS).unwrap_err();
    assert!(error.to_string().contains("requires a declared function carrier"), "{error}");
    assert_eq!(vm.state.heap.stats().total_allocs, allocations);
    assert_eq!(field(invalid, 0), Value::unit());
    let source = named(&mut vm, "Holder", &[callback]);
    let copied = execute(&mut vm.state, source, &plan, copy_plan::DEFAULT_COPY_LIMITS).unwrap();
    assert_ne!(source, copied);
    assert_eq!(field(source, 0), callback);
    assert_eq!(field(copied, 0), callback);
}

#[test]
fn long_active_path_and_repeated_subtree_use_bounded_work_on_ordinary_stack() {
    let mut vm = fixture();
    let empty = record(
        &mut vm,
        TypeId::LIST,
        &[Value::from_i64(0), Value::from_i64(0), Value::from_i64(0)],
    );
    let mut child = named(&mut vm, "Node", &[empty]);
    for _ in 1..1500 {
        let backing = record(&mut vm, TypeId::LIST, &[child]);
        let list = record(
            &mut vm,
            TypeId::LIST,
            &[Value::from_i64(1), Value::from_i64(1), backing],
        );
        child = named(&mut vm, "Node", &[list]);
    }
    let backing = record(&mut vm, TypeId::LIST, &[child, child]);
    let list = record(
        &mut vm,
        TypeId::LIST,
        &[Value::from_i64(2), Value::from_i64(2), backing],
    );
    let source = named(&mut vm, "Node", &[list]);
    let plan = plan(&vm, "Node");
    let copied = execute(&mut vm.state, source, &plan, copy_plan::DEFAULT_COPY_LIMITS).unwrap();
    let branches = field(field(copied, 0), 2);
    let first = field(branches, 0);
    let second = field(branches, 1);
    assert_ne!(first, child);
    assert_ne!(first, second);
    for mut cursor in [first, second] {
        let mut count = 0;
        loop {
            count += 1;
            let list = field(cursor, 0);
            if field(list, 0).try_as_i64() == Some(0) {
                break;
            }
            assert_eq!(field(list, 0).try_as_i64(), Some(1));
            cursor = field(field(list, 2), 0);
        }
        assert_eq!(count, 1500);
    }
    assert_eq!(field(backing, 0), child);
    assert_eq!(field(backing, 1), child);
}

#[test]
fn inline_copy_journal_respects_the_preflight_bound_and_unwinds_both_owners() {
    let mut vm = Interpreter::new(VbcModule::new("copy_journal".into()).into());
    let source = vm.state.heap.alloc_text(b"retained").unwrap();
    let value = Value::from_ptr(source.as_ptr().cast::<u8>());
    let mut budget = Budget::new(copy_plan::DEFAULT_COPY_LIMITS);
    let (operation, count) = text(&vm.state, value, &mut budget).unwrap();
    assert_eq!(count, 1);
    let live = (vm.state.heap.allocated(), vm.state.heap.object_count());
    let bridges = vm.state.cbgr_bridge_extents.len();

    for limit in [0, count, count + 1, count + 2] {
        let before = vm.state.heap.stats().total_allocs;
        let failure = transact(&mut vm.state, limit, |tx, state| {
            assert_eq!(tx.entries.spilled(), limit > 2);
            tx.prepare(state, &operation)?;
            // Single-allocation TEXT_INLINE clone never registers a raw CBGR bridge.
            assert_eq!(state.cbgr_bridge_extents.len(), bridges);
            for _ in count..limit {
                tx.managed(state, TypeId::TEXT, heap::TEXT_RECORD_SIZE)?;
            }
            assert_eq!(tx.entries.len(), limit);
            assert_eq!(tx.first_retain, limit);
            // Force a refusal before publication. Spare inline slots must
            // never authorize an allocation omitted by preflight.
            tx.room()
        })
        .unwrap_err();
        assert!(
            failure.to_string().contains("reserved journal"),
            "{failure}"
        );
        assert_eq!(vm.state.heap.stats().total_allocs - before, limit as u64);
        assert_eq!(
            (vm.state.heap.allocated(), vm.state.heap.object_count()),
            live
        );
        assert_eq!(vm.state.cbgr_bridge_extents.len(), bridges);
        assert_eq!(vm.read_text(value).as_deref(), Some("retained"));
    }
}

#[test]
fn workspace_refusal_uses_the_shared_allocation_failure_category() {
    let error = match Transaction::new(usize::MAX) {
        Ok(_) => panic!("impossible journal reservation succeeded"),
        Err(error) => error,
    };
    assert!(
        error
            .to_string()
            .contains(CopyFailure::AllocationFailure.message()),
        "{error}"
    );
}

#[test]
fn text_copy_keeps_immediate_codecs_allocation_free() {
    let mut vm = fixture();
    let plan = copy_plan::build(&vm.state.module, &TypeRef::Concrete(TypeId::TEXT)).unwrap();
    assert!(matches!(plan.nodes[0], CopyNode::Text));
    for bytes in ["", "abc", "λ"] {
        let source = Value::from_small_string(bytes).unwrap();
        let before = vm.state.heap.stats().total_allocs;
        let copied = execute(&mut vm.state, source, &plan, CopyLimits {
            max_work: 1, max_allocation_bytes: 0,
        }).unwrap();
        assert_eq!(copied, source);
        assert_eq!(vm.state.heap.stats().total_allocs, before);
    }
}

#[test]
fn text_copy_separates_managed_and_raw_byte_buffers() {
    let mut vm = fixture();
    let plan = copy_plan::build(&vm.state.module, &TypeRef::Concrete(TypeId::TEXT)).unwrap();
    // Preserve bytes, including an incomplete UTF-8 sequence while building.
    let bytes = b"retained\xf0";
    for storage in 0..3 {
        let (source, raw) = match storage {
            0 => (Value::from_ptr(vm.state.heap.alloc_text(bytes).unwrap().as_ptr().cast::<u8>()), None),
            1 => (Value::from_ptr(vm.state.heap.alloc_text_with_capacity(bytes, 16).unwrap().as_ptr().cast::<u8>()), None),
            _ => {
                let address = super::super::ffi_extended::cbgr_user_allocate(&mut vm.state, 17, 8);
                assert_ne!(address, 0);
                // SAFETY: the actual allocator returned 17 live writable bytes.
                unsafe { std::ptr::copy_nonoverlapping(bytes.as_ptr(), address as *mut u8, bytes.len()); }
                (record(&mut vm, TypeId::TEXT, &[
                    Value::from_i64(address), Value::from_i64(bytes.len() as i64), Value::from_i64(16),
                ]), Some(address))
            }
        };
        let bridges_before = vm.state.cbgr_bridge_extents.len();
        let allocs_before = vm.state.heap.stats().total_allocs;
        let copied = execute(&mut vm.state, source, &plan, copy_plan::DEFAULT_COPY_LIMITS).unwrap();
        assert_ne!(copied, source);
        assert_eq!(vm.state.heap.stats().total_allocs - allocs_before, 1);
        assert_eq!(vm.state.cbgr_bridge_extents.len(), bridges_before);
        // SAFETY: both results remain live checked Text records; the initialized
        // prefix has bytes.len() bytes, followed by the copy's own NUL slot.
        unsafe {
            let copied_hdr = &*copied.as_ptr::<heap::ObjectHeader>();
            assert!(copied_hdr.flags.contains(heap::ObjectFlags::TEXT_INLINE));
            assert!(!copied_hdr.flags.contains(heap::ObjectFlags::TEXT_OWNED_BUFFER));
            assert_eq!(copied_hdr.size as usize, heap::TEXT_RECORD_SIZE + bytes.len() + 1);
            let (original_bytes, _) = heap::text_record_payload(source.as_ptr()).unwrap();
            let (copied_bytes, len) = heap::text_record_payload(copied.as_ptr()).unwrap();
            assert_ne!(copied_bytes, original_bytes);
            original_bytes.cast_mut().write(b'X');
            source.as_ptr::<u8>().add(heap::OBJECT_HEADER_SIZE).cast::<Value>().add(1)
                .write(Value::from_i64(3));
            assert_eq!(len, bytes.len());
            assert_eq!(std::slice::from_raw_parts(copied_bytes, len), bytes);
            assert_eq!(*copied_bytes.add(len), 0);
        }
        if let Some(address) = raw {
            super::super::ffi_extended::cbgr_user_deallocate(&mut vm.state, address);
        }
        free(&mut vm, source);
        super::super::text_storage::TextStorage::checked(&vm.state, copied)
            .unwrap()
            .destroy(&mut vm.state)
            .unwrap();
    }
}

#[test]
fn text_copy_rejects_invalid_extents_before_reading_bytes() {
    let mut vm = fixture();
    let plan = copy_plan::build(&vm.state.module, &TypeRef::Concrete(TypeId::TEXT)).unwrap();
    for (address, len, cap) in [(0, -1, 0), (0, 0, -1), (0, 9, 8), (0, 1, 0), (4096, 1, 8)] {
        let source = record(&mut vm, TypeId::TEXT, &[
            Value::from_i64(address), Value::from_i64(len), Value::from_i64(cap),
        ]);
        let before = vm.state.heap.stats().total_allocs;
        let error = execute(&mut vm.state, source, &plan, copy_plan::DEFAULT_COPY_LIMITS).unwrap_err();
        assert!(error.to_string().contains(CopyFailure::InvalidStorage.message()), "{error}");
        assert_eq!(vm.state.heap.stats().total_allocs, before);
    }
}

#[test]
fn text_backing_refusal_rolls_back_the_prepared_wrapper() {
    let mut vm = fixture();
    let plan = copy_plan::build(&vm.state.module, &TypeRef::Concrete(TypeId::TEXT)).unwrap();
    let source = Value::from_ptr(vm.state.heap.alloc_text_with_capacity(b"retained!", 16)
        .unwrap().as_ptr().cast::<u8>());
    let before_allocs = vm.state.heap.stats().total_allocs;
    let before_frees = vm.state.heap.stats().total_frees;
    let error = execute(&mut vm.state, source, &plan, CopyLimits {
        max_work: 1, max_allocation_bytes: 24,
    }).unwrap_err();
    assert!(error.to_string().contains(CopyFailure::AllocationLimit.message()), "{error}");
    assert_eq!(vm.state.heap.stats().total_allocs, before_allocs);
    // Test rollback of a prepared single-alloc TEXT_INLINE inside a multi-step
    // transaction when a subsequent allocation fails (OOM / journal exhaustion).
    let live = (vm.state.heap.allocated(), vm.state.heap.object_count());
    let allocations = vm.state.cbgr_allocations.len();
    let bridges = vm.state.cbgr_bridge_extents.len();
    let mut budget = Budget::new(copy_plan::DEFAULT_COPY_LIMITS);
    let (op, count) = text(&vm.state, source, &mut budget).unwrap();
    assert_eq!(count, 1);
    let error = transact(&mut vm.state, count, |tx, state| {
        let prepared = tx.prepare(state, &op)?;
        assert_ne!(prepared.value, source);
        // Simulate a subsequent step in the same transaction failing.
        Err::<(), _>(failed(CopyFailure::AllocationFailure))
    })
    .unwrap_err();
    assert!(error.to_string().contains(CopyFailure::AllocationFailure.message()), "{error}");
    let after = vm.state.heap.stats();
    assert_eq!(after.total_allocs - before_allocs, 1);
    assert_eq!(after.total_frees - before_frees, 1);
    assert_eq!((vm.state.heap.allocated(), vm.state.heap.object_count()), live);
    assert_eq!(vm.state.cbgr_allocations.len(), allocations);
    assert_eq!(vm.state.cbgr_bridge_extents.len(), bridges);
    assert_eq!(field(source, 1).as_i64(), 9);
}

#[test]
fn text_copy_budget_counts_initialized_bytes_not_spare_reservation() {
    let mut vm = fixture();
    let plan = copy_plan::build(&vm.state.module, &TypeRef::Concrete(TypeId::TEXT)).unwrap();
    let source = Value::from_ptr(vm.state.heap.alloc_text_with_capacity(b"retained!", 1 << 20)
        .unwrap().as_ptr().cast::<u8>());
    let bridges_before = vm.state.cbgr_bridge_extents.len();
    let copied = execute(&mut vm.state, source, &plan, CopyLimits {
        max_work: 1, max_allocation_bytes: 24 + 9 + 1,
    }).unwrap();
    assert_eq!(vm.state.cbgr_bridge_extents.len(), bridges_before);
    assert_eq!(field(copied, 1).as_i64(), 9);
    assert_eq!(field(copied, 2).as_i64(), 9);
    assert_eq!(field(source, 2).as_i64(), 1 << 20);
    super::super::text_storage::TextStorage::checked(&vm.state, copied)
        .unwrap()
        .destroy(&mut vm.state)
        .unwrap();
}

#[test]
fn t6962_single_alloc_text_clone_covers_empty_utf8_slabs_forgery_projections_and_reuse() {
    use crate::value::Capabilities;

    let mut vm = fixture();
    let plan = copy_plan::build(&vm.state.module, &TypeRef::Concrete(TypeId::TEXT)).unwrap();

    // 1. Empty heap Text (both cap=0 and spare cap=1024) -> 1 managed 24B TEXT_INLINE, 0 bridges.
    for cap in [0usize, 1024] {
        let src_obj = if cap == 0 {
            vm.state.heap.alloc_text(b"").unwrap()
        } else {
            vm.state.heap.alloc_text_with_capacity(b"", cap).unwrap()
        };
        let src = Value::from_ptr(src_obj.as_ptr().cast::<u8>());
        let allocs_before = vm.state.heap.stats().total_allocs;
        let bridges_before = vm.state.cbgr_bridge_extents.len();
        let copy = execute(&mut vm.state, src, &plan, copy_plan::DEFAULT_COPY_LIMITS).unwrap();
        assert_ne!(copy, src);
        assert_eq!(vm.state.heap.stats().total_allocs - allocs_before, 1);
        assert_eq!(vm.state.cbgr_bridge_extents.len(), bridges_before);
        // SAFETY: freshly created live TEXT_INLINE record.
        let hdr = unsafe { &*copy.as_ptr::<heap::ObjectHeader>() };
        assert!(hdr.flags.contains(heap::ObjectFlags::TEXT_INLINE));
        assert!(!hdr.flags.contains(heap::ObjectFlags::TEXT_OWNED_BUFFER));
        assert_eq!(hdr.size as usize, heap::TEXT_RECORD_SIZE);
        assert_eq!(field(copy, 1).as_i64(), 0);
        assert_eq!(field(copy, 2).as_i64(), 0);
        assert_eq!(
            vm.state.heap.exact_backing(copy.as_ptr()).unwrap().payload_size,
            Some(heap::TEXT_RECORD_SIZE)
        );
        super::super::text_storage::TextStorage::checked(&vm.state, copy)
            .unwrap()
            .destroy(&mut vm.state)
            .unwrap();
        super::super::text_storage::TextStorage::checked(&vm.state, src)
            .unwrap()
            .destroy(&mut vm.state)
            .unwrap();
    }

    // 2. All slab tiers: small (7..40), medium (41..487), standalone (>487),
    // with multi-byte UTF-8, embedded NUL, and forged-header slack rejection.
    let lengths = [
        7usize, 8, 15, 16, 23, 31, 39, 40, 41, 55, 72, 103, 135, 167, 231, 295, 423, 487, 488,
        600, 2048,
    ];
    let seed = "Привет\0λ-🚀/route/".as_bytes();
    for &len in &lengths {
        let mut payload = Vec::with_capacity(len);
        while payload.len() < len {
            let take = (len - payload.len()).min(seed.len());
            payload.extend_from_slice(&seed[..take]);
        }
        let src_obj = vm.state.heap.alloc_text_with_capacity(&payload, len + 4096).unwrap();
        let src = Value::from_ptr(src_obj.as_ptr().cast::<u8>());
        let allocs_before = vm.state.heap.stats().total_allocs;
        let bridges_before = vm.state.cbgr_bridge_extents.len();

        let copy = execute(&mut vm.state, src, &plan, copy_plan::DEFAULT_COPY_LIMITS).unwrap();
        assert_ne!(copy, src);
        assert_eq!(vm.state.heap.stats().total_allocs - allocs_before, 1);
        assert_eq!(vm.state.cbgr_bridge_extents.len(), bridges_before);

        let expected_size = heap::TEXT_RECORD_SIZE + len + 1;
        let copy_base = copy.as_ptr::<heap::ObjectHeader>();
        let data_ptr = field(copy, 0).as_ptr::<u8>();
        // SAFETY: live TEXT_INLINE clone owned solely by this test.
        unsafe {
            let hdr = &*copy_base;
            assert!(hdr.flags.contains(heap::ObjectFlags::TEXT_INLINE));
            assert!(!hdr.flags.contains(heap::ObjectFlags::TEXT_OWNED_BUFFER));
            assert_eq!(hdr.size as usize, expected_size);
            assert_eq!(field(copy, 1).as_i64() as usize, len);
            assert_eq!(field(copy, 2).as_i64() as usize, len);
            assert_eq!(std::slice::from_raw_parts(data_ptr, len), payload.as_slice());
            assert_eq!(*data_ptr.add(len), 0);
        }
        // Exact per-slot bounds: forging header.size into rounded slab slack MUST fail.
        assert_eq!(
            vm.state.heap.exact_backing(copy_base.cast()).unwrap().payload_size,
            Some(expected_size)
        );
        assert!(vm.state.heap.covers_byte_view(data_ptr, len + 1));
        assert!(!vm.state.heap.covers_byte_view(data_ptr, len + 2));
        // SAFETY: test perturbs and immediately restores live header.size.
        unsafe { (*copy_base).size = (expected_size + 63) as u32 };
        assert_eq!(
            vm.state.heap.exact_backing(copy_base.cast()).unwrap().payload_size,
            Some(expected_size),
            "rounded slab slack must never be exposed for len={len}"
        );
        assert!(!vm.state.heap.covers_byte_view(data_ptr, len + 2));
        // SAFETY: restore exact size.
        unsafe { (*copy_base).size = expected_size as u32 };

        // Project a field loan and verify destruction revokes both loan and byte view.
        let loan = vm
            .state
            .heap
            .project_object_field(copy_base.addr(), 0, Capabilities::READ_ONLY)
            .unwrap();
        assert!(vm.state.heap.thin_ref(loan).is_ok());

        // Destroy copy and verify generation/epoch advances on slot reuse.
        let old_gen = unsafe { (*copy_base).generation };
        let old_epoch = unsafe { (*copy_base).epoch };
        super::super::text_storage::TextStorage::checked(&vm.state, copy)
            .unwrap()
            .destroy(&mut vm.state)
            .unwrap();
        assert!(vm.state.heap.thin_ref(loan).is_err());
        assert!(!vm.state.heap.covers_byte_view(data_ptr, 1));

        let copy2 = execute(&mut vm.state, src, &plan, copy_plan::DEFAULT_COPY_LIMITS).unwrap();
        let copy2_obj = super::super::text_storage::TextStorage::checked(&vm.state, copy2)
            .unwrap()
            .object;
        if copy2.as_ptr::<heap::ObjectHeader>() == copy_base {
            assert!(vm.state.heap.validate_reference(&copy2_obj, old_gen, old_epoch).is_err());
        }
        super::super::text_storage::TextStorage::checked(&vm.state, copy2)
            .unwrap()
            .destroy(&mut vm.state)
            .unwrap();
        super::super::text_storage::TextStorage::checked(&vm.state, src)
            .unwrap()
            .destroy(&mut vm.state)
            .unwrap();
    }

    assert_eq!(vm.state.heap.allocated(), 0);
    assert_eq!(vm.state.heap.object_count(), 0);
    assert!(vm.state.cbgr_bridge_extents.is_empty());
}

#[test]
fn repeated_map_copies_schedule_only_roots_and_changed_values() {
    use super::super::{flat_map, text_storage::TextStorage};
    let mut vm = Interpreter::new(VbcModule::new("map_copy".into()).into());
    let map = record(&mut vm, TypeId::MAP, &[Value::from_i64(0); 3]);
    let short = Value::from_small_string("ok").unwrap();
    for i in 0..24 {
        flat_map::insert(&mut vm.state, map, Value::from_i64(i), short, false).unwrap();
    }
    let table = field(map, 2);
    let capacity = field(map, 1).as_i64() as usize;
    let plan = CopyPlan {
        nodes: List::from_iter([
            CopyNode::Map { owner: TypeId::MAP, key: NodeId(1), value: NodeId(2) },
            CopyNode::Identity,
            CopyNode::Text,
        ]),
    };
    let scalar = Value::from_f64(-0.0);
    let roots = [(scalar, NodeId(1)), (map, NodeId(0))];
    let long =
        Value::from_ptr(vm.state.heap.alloc_text(b"heap text").unwrap().as_ptr().cast::<u8>());
    let live = (vm.state.heap.allocated(), vm.state.heap.object_count());
    let key = Value::from_i64(7);
    for deep in [false, true, false, true] {
        let value = if deep { long } else { short };
        flat_map::insert(&mut vm.state, map, key, value, true).unwrap();
        // Two roots, one bucket check and two child charges per bucket,
        // including vacancies. A refused traversal must allocate no VM data.
        let mut limits =
            CopyLimits { max_work: 2 + 3 * capacity, ..copy_plan::DEFAULT_COPY_LIMITS };
        limits.max_work -= 1;
        let before = vm.state.heap.stats().total_allocs;
        let err = preflight_sources(&mut vm.state, roots, &plan, limits).err().unwrap();
        assert!(err.to_string().contains(CopyFailure::WorkLimit.message()));
        assert_eq!(vm.state.heap.stats().total_allocs, before);
        limits.max_work += 1;
        let work = preflight_sources(&mut vm.state, roots, &plan, limits).unwrap();
        assert_eq!(work.steps.len(), 2 + usize::from(deep));
        assert_eq!(work.allocations, 2 + usize::from(deep));
        let copied = execute_schedule(&mut vm.state, work).unwrap();
        assert_eq!(copied.len(), 2);
        assert_eq!(copied[0].bits(), scalar.bits());
        let target = field(copied[1], 2);
        assert_ne!(target.bits(), table.bits());
        for i in 0..capacity * 2 {
            let src = field(table, i);
            let dst = field(target, i);
            if src.bits() == long.bits() {
                assert_ne!(dst.bits(), src.bits());
                assert_eq!(vm.read_text(dst).as_deref(), Some("heap text"));
                TextStorage::checked(&vm.state, dst).unwrap().destroy(&mut vm.state).unwrap();
            } else {
                assert_eq!(dst.bits(), src.bits());
            }
        }
        free(&mut vm, target);
        free(&mut vm, copied[1]);
        assert_eq!((vm.state.heap.allocated(), vm.state.heap.object_count()), live);
    }
    free(&mut vm, table);
    free(&mut vm, map);
    TextStorage::checked(&vm.state, long).unwrap().destroy(&mut vm.state).unwrap();
}

#[test]
fn fresh_hash_buckets_reset_both_words_after_an_occupied_table() {
    let mut vm = Interpreter::new(VbcModule::new("bucket_init".into()).into());
    let pairs = [[Value::unit(), Value::from_i64(-4)]; 32];
    let baseline = vm.state.heap.allocated();
    for capacity in [0, 1, 4, pairs.len()] {
        let table =
            vm.state.heap.alloc_bucket_table(heap::BucketInit::Copy(&pairs[..capacity])).unwrap();
        assert!(table.header().flags.contains(heap::ObjectFlags::HASH_BUCKETS));
        let value = Value::from_ptr(table.as_ptr().cast::<u8>());
        for i in 0..capacity {
            assert_eq!(field(value, 2 * i), Value::unit());
            assert_eq!(field(value, 2 * i + 1).as_i64(), -4);
        }
        free(&mut vm, value);
        let table = vm.state.heap.alloc_hash_buckets(capacity).unwrap();
        assert!(table.header().flags.contains(heap::ObjectFlags::HASH_BUCKETS));
        let value = Value::from_ptr(table.as_ptr().cast::<u8>());
        for i in 0..capacity {
            assert!(field(value, 2 * i).is_vacant_hash_key());
            assert_eq!(field(value, 2 * i + 1), Value::unit());
        }
        free(&mut vm, value);
    }
    assert!(matches!(
        vm.state.heap.alloc_hash_buckets(usize::MAX),
        Err(InterpreterError::AllocationTooLarge { .. })
    ));
    assert_eq!(vm.state.heap.allocated(), baseline);
}

#[test]
fn map_siblings_share_only_the_counter_and_a_late_retain_restores_every_owner() {
    use super::super::flat_map;
    let mut vm = fixture();
    let mut graph = plan(&vm, "Pair");
    let key = NodeId(graph.nodes.len());
    graph.nodes.push(CopyNode::Identity);
    let table = NodeId(graph.nodes.len());
    graph.nodes.push(CopyNode::Map { owner: TypeId::MAP, key, value: NodeId(0) });

    // Two buckets and a later independent root all refer to the same pair.
    // The sixth retain fails after both map children have completed.
    for count in [u32::MAX - 5, 6] {
        let (pair, original, counter) = handles(&mut vm, count, false);
        let map = record(&mut vm, TypeId::MAP, &[Value::from_i64(0); 3]);
        for k in [1, 7] {
            flat_map::insert(&mut vm.state, map, Value::from_i64(k), pair, false).unwrap();
        }
        let live = (vm.state.heap.allocated(), vm.state.heap.object_count());
        let allocs = vm.state.heap.stats().total_allocs;
        let frees = vm.state.heap.stats().total_frees;
        let sources = [(map, table), (pair, NodeId(0))];
        let work =
            preflight_sources(&mut vm.state, sources, &graph, copy_plan::DEFAULT_COPY_LIMITS)
                .unwrap();
        assert_eq!((work.roots, work.steps.len(), work.allocations), (2, 10, 11));
        let result = execute_schedule(&mut vm.state, work);
        assert_eq!(vm.state.heap.stats().total_allocs - allocs, 11);
        if count != 6 {
            assert!(result.unwrap_err().to_string().contains("nonzero, non-overflowing"));
            assert_eq!(vm.state.heap.stats().total_frees - frees, 11);
            assert_eq!((vm.state.heap.allocated(), vm.state.heap.object_count()), live);
            // SAFETY: the source owns the initialized counter throughout rollback.
            assert_eq!(unsafe { counter.read() }.as_i64(), i64::from(count));
            assert_eq!(field(pair, 0), original);
            continue;
        }
        let roots = result.unwrap();
        assert_eq!(roots.len(), 2);
        let copied = flat_map::FlatMap::checked(&vm.state, roots[0]).unwrap();
        let mut pairs = List::from_iter(copied.occupied().map(|[_, value]| value));
        assert_eq!(pairs.len(), 2);
        pairs.push(roots[1]);
        let mut owners = List::new();
        for (i, &item) in pairs.iter().enumerate() {
            assert_ne!(item, pair);
            assert!(!pairs.as_slice()[..i].contains(&item));
            for slot in 0..2 {
                let handle = field(item, slot);
                assert_ne!(handle, original);
                assert!(!owners.contains(&handle));
                assert_eq!(field(handle, 0), field(original, 0));
                owners.push(handle);
            }
        }
        // SAFETY: the managed counter remains live under all seven handles.
        assert_eq!(unsafe { counter.read() }.as_i64(), 12);
    }
}

#[test]
fn raw_map_and_managed_child_rollback_a_bad_parent_then_publish_without_retains() {
    use super::super::{
        ffi_extended::{cbgr_user_allocate, cbgr_user_deallocate},
        text_storage::TextStorage,
    };
    let mut vm = Interpreter::new(VbcModule::new("raw_map_copy".into()).into());
    let owner = TypeId(TypeId::FIRST_USER);
    let plan = CopyPlan {
        nodes: List::from_iter([
            CopyNode::Map { owner, key: NodeId(1), value: NodeId(2) },
            CopyNode::Identity,
            CopyNode::Text,
        ]),
    };
    let one = Value::from_i64(1);
    let zero = Value::from_i64(0);
    let text =
        Value::from_ptr(vm.state.heap.alloc_text(b"managed child").unwrap().as_ptr().cast::<u8>());
    let slot = [Value::from_i64(19), text, one, zero];
    let bytes = std::mem::size_of_val(&slot);
    let raw = cbgr_user_allocate(&mut vm.state, bytes as i64, 8);
    assert_ne!(raw, 0);
    // SAFETY: this exact allocation holds one four-word Slot.
    unsafe { (raw as *mut [Value; 4]).write_unaligned(slot) };
    let source = record(&mut vm, owner, &[one, one, Value::from_i64(raw), zero]);
    let census = |vm: &Interpreter| {
        (
            vm.state.heap.allocated(),
            vm.state.heap.object_count(),
            vm.state.cbgr_allocations.len(),
            vm.state.cbgr_bridge_extents.len(),
        )
    };
    let before = census(&vm);
    let limits = copy_plan::DEFAULT_COPY_LIMITS;
    let mut work = preflight(&mut vm.state, source, &plan, limits).unwrap();
    assert_eq!((work.steps.len(), work.allocations), (2, 3));
    // Reject a self-edge after preparing Managed, Raw, Managed. The commit
    // cursor must never shorten abort, even with no pending retains.
    work.steps[1].destination = Destination::Element { parent: 1, index: 1 };
    let error = execute_schedule(&mut vm.state, work).unwrap_err();
    assert!(error.to_string().contains("parent is not prepared"), "{error}");
    assert_eq!(census(&vm), before);
    assert_eq!(vm.state.cbgr_bridge_extents.get(&(raw as usize)), Some(&bytes));

    let copy = execute(&mut vm.state, source, &plan, limits).unwrap();
    assert_ne!(copy, source);
    let other = field(copy, 2).as_i64();
    assert_ne!(other, raw);
    assert_eq!(vm.state.cbgr_bridge_extents.get(&(other as usize)), Some(&bytes));
    // SAFETY: both exact, live slots are initialized and have distinct owners.
    let [key, child, hash, psl] = unsafe { (other as *const [Value; 4]).read_unaligned() };
    assert_eq!([key, hash, psl], [slot[0], one, zero]);
    assert_ne!(child, text);
    assert_eq!(vm.read_text(child).as_deref(), Some("managed child"));
    for (wrapper, address, value) in [(copy, other, child), (source, raw, text)] {
        TextStorage::checked(&vm.state, value).unwrap().destroy(&mut vm.state).unwrap();
        cbgr_user_deallocate(&mut vm.state, address);
        free(&mut vm, wrapper);
    }
    assert_eq!(census(&vm), (0, 0, 0, 0));
}

#[test]
fn object_copy_requires_a_complete_allocator_extent() {
    let mut vm = Interpreter::new(VbcModule::new("copy_extent".into()).into());
    for size in [24usize, 520] {
        let obj = vm.state.heap.alloc(TypeId(TypeId::FIRST_USER), size).unwrap();
        let ptr = obj.as_ptr();
        let source = Value::from_ptr(ptr.cast::<u8>());
        assert_eq!(live_object(&vm.state, source).unwrap().bytes, size);
        // SAFETY: only this fixture owns the object. Exercise header validation
        // without touching payload bytes, then restore the size before release.
        unsafe { (*ptr).size += 8 };
        let rejected = live_object(&vm.state, source).is_err();
        // SAFETY: validation does not retire or mutate the exclusive fixture.
        unsafe { (*ptr).size = size as u32 };
        assert!(rejected);
        free(&mut vm, source);
    }
}

#[test]
fn sum_copy_initializes_the_tag_and_identity_slots_before_copying_owned_children() {
    use super::super::text_storage::TextStorage;
    let mut vm = Interpreter::new(VbcModule::new("copy_sum".into()).into());
    let owner = TypeId(TypeId::FIRST_USER);
    let tag = 17;
    let plan = CopyPlan {
        nodes: List::from_iter([
            CopyNode::Sum {
                owner,
                variants: List::from_iter([(tag, List::from_iter([NodeId(1), NodeId(2)]))]),
            },
            CopyNode::Identity,
            CopyNode::Text,
        ]),
    };
    let label = "payload α";
    let child = vm.state.heap.alloc_text(label.as_bytes()).unwrap();
    let text = Value::from_ptr(child.as_ptr().cast::<u8>());
    let bits = Value::from_f64(-0.0);
    let sum = vm.state.heap.alloc_variant(owner, tag, 2).unwrap();
    let ptr = sum.as_ptr().cast::<u8>();
    // SAFETY: both slots belong exclusively to this freshly allocated variant.
    unsafe {
        heap::variant_payload_ptr_mut(ptr, 0).write(bits);
        heap::variant_payload_ptr_mut(ptr, 1).write(text);
    }
    let source = Value::from_ptr(ptr);
    let bytes = 24 + heap::TEXT_RECORD_SIZE + label.len() + 1;
    let exact = CopyLimits { max_work: 3, max_allocation_bytes: bytes };
    let before = vm.state.heap.stats().total_allocs;
    for (limits, failure) in [
        (CopyLimits { max_work: 2, ..exact }, CopyFailure::WorkLimit),
        (CopyLimits { max_allocation_bytes: bytes - 1, ..exact }, CopyFailure::AllocationLimit),
    ] {
        let err = execute(&mut vm.state, source, &plan, limits).unwrap_err();
        assert!(err.to_string().contains(failure.message()));
        assert_eq!(vm.state.heap.stats().total_allocs, before);
    }
    let copy = execute(&mut vm.state, source, &plan, exact).unwrap();
    assert_eq!(vm.state.heap.stats().total_allocs - before, 2);
    assert_ne!(copy, source);
    let dst = copy.as_ptr::<u8>();
    // SAFETY: the copied variant is still live and has the same two-slot extent.
    let copied_text = unsafe {
        assert!((*dst.cast::<heap::ObjectHeader>()).flags.contains(heap::ObjectFlags::VARIANT));
        assert_eq!(heap::variant_header_pair(dst), (tag, 2));
        assert_eq!(heap::variant_payload(dst, 0).bits(), bits.bits());
        heap::variant_payload(dst, 1)
    };
    assert_ne!(copied_text, text);
    TextStorage::checked(&vm.state, text).unwrap().destroy(&mut vm.state).unwrap();
    free(&mut vm, source);
    assert_eq!(vm.read_text(copied_text).as_deref(), Some(label));
    TextStorage::checked(&vm.state, copied_text).unwrap().destroy(&mut vm.state).unwrap();
    free(&mut vm, copy);
    assert_eq!(vm.state.heap.object_count(), 0);
}
