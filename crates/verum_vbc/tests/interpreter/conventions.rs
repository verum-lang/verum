use super::*;
use crate::module::ParamDescriptor;
use crate::types::{CbgrTier, TypeId, TypeParamDescriptor, TypeParamId};
use crate::value::{Capabilities, FatRef, Value};

fn image() -> Arc<VbcModule> {
    let mut module = VbcModule::new("calls".into());
    for name in ["caller", "legacy", "owned", "intrinsic"] {
        let mut body = FunctionDescriptor::new(module.intern_string(name));
        body.id = FunctionId(module.functions.len() as u32);
        if name == "owned" {
            body.has_source_body = true;
            body.bytecode_length = 1;
            body.owned_value_parameters = true;
        }
        if name == "intrinsic" {
            body.has_source_body = false;
            body.intrinsic_name = Some(body.name);
        }
        module.add_function(body);
    }
    Arc::new(module)
}

#[test]
fn edge_classes_follow_each_dynamic_target_without_revalidating_descriptors() {
    let module = image();
    let mut cache = Conventions::default();
    assert!(cache.plans.is_empty());
    for _ in 0..100 {
        for (src, dst) in [(0, 0), (0, 1), (0, 2), (2, 3), (3, 2), (2, 2), (2, 1)] {
            let actual = cache.validate(&module, Some(FunctionId(src)), FunctionId(dst));
            // Only slot 2 owns its values. Slot 3 has its own intrinsic ABI.
            assert_eq!(
                actual.is_ok(),
                matches!((src, dst), (0, 0 | 1) | (2, 2 | 3))
            );
            let expected = module.validate_parameter_call(
                &module.functions[src as usize],
                &module.functions[dst as usize],
            );
            match (actual, expected) {
                (Ok(_), Ok(())) => {}
                (Err(InterpreterError::InvalidBytecode { pc: 0, message }), Err(expected)) => {
                    assert_eq!(message, expected.into_string());
                }
                other => panic!("unexpected result for {src} -> {dst}: {other:?}"),
            }
        }
    }
    assert_eq!(cache.prepared, 4);
    assert!(cache.references.is_empty());
    assert_eq!(std::mem::size_of::<Maybe<Plan>>(), 2);
    assert_eq!(std::mem::size_of::<Slot>(), 3);
    assert_eq!(cache.classified, 0, "plain calls need no name lookup");
}

#[test]
fn receiver_evidence_follows_the_actual_slot_and_never_admits_an_invalid_frame() {
    let mut module = image();
    let m = Arc::make_mut(&mut module);
    let named = m.intern_string("self");
    let unrelated = m.intern_string("value");
    let missing = crate::types::StringId(u32::MAX);
    let borrowed = TypeRef::reference(
        TypeRef::Concrete(TypeId::INT),
        Mutability::Mutable,
        CbgrTier::Tier0,
    );
    for (slot, name) in [(1, missing), (2, unrelated), (3, named)] {
        let body = &mut m.functions[slot];
        body.id = FunctionId(0);
        body.params.push(ParamDescriptor {
            name,
            type_ref: borrowed.clone(),
            ..Default::default()
        });
    }
    // Classification before push must not validate the target prematurely.
    m.functions[3].invocation_type_params = 1;
    let mut cache = Conventions::default();
    for _ in 0..3 {
        for (id, expected, named, takes) in [
            (0, Receiver::Absent, false, false),
            (3, Receiver::Mutable, true, true),
            (1, Receiver::Unnamed, false, true),
            (2, Receiver::Other, false, false),
        ] {
            let actual = cache.receiver(&module, FunctionId(id)).unwrap();
            assert_eq!(actual, expected);
            assert_eq!(actual.named(), named);
            assert_eq!(actual.takes_receiver(), takes);
        }
        assert_eq!(cache.receiver(&module, FunctionId(4)), None);
        assert!(matches!(
            cache.validate(&module, Some(FunctionId(9)), FunctionId(3)),
            Err(InterpreterError::FunctionNotFound(FunctionId(9)))
        ));
        assert!(matches!(
            cache.validate(&module, None, FunctionId(3)),
            Err(InterpreterError::InvalidBytecode { pc: 0, message })
                if message.contains("locally quantified")
        ));
    }
    assert_eq!((cache.classified, cache.prepared), (4, 0));
    assert_eq!(Arc::strong_count(&module), 1);
    Arc::make_mut(&mut module).functions[1].params[0].name = named;
    assert_eq!(
        cache.receiver(&module, FunctionId(1)),
        Some(Receiver::Mutable)
    );
    assert_eq!(
        cache.receiver(&image(), FunctionId(1)),
        Some(Receiver::Absent)
    );
    assert_eq!(cache.classified, 6);
}

#[test]
fn dense_and_wide_reference_slots_preserve_order_on_hits_and_image_replacement() {
    let mut module = image();
    let name = Arc::make_mut(&mut module).intern_string("input");
    let body = &mut Arc::make_mut(&mut module).functions[1];
    body.register_count = 260;
    for index in 0..260 {
        let type_ref = if [0, 2, 6, 7, 16, 259].contains(&index) {
            TypeRef::reference(
                TypeRef::Concrete(TypeId::INT),
                Mutability::Immutable,
                CbgrTier::Tier0,
            )
        } else {
            TypeRef::Concrete(TypeId::INT)
        };
        body.params.push(ParamDescriptor {
            name,
            type_ref,
            ..Default::default()
        });
    }
    let mut cache = Conventions::default();
    let id = FunctionId(1);
    for _ in 0..3 {
        let plan = cache.validate(&module, None, id).unwrap();
        assert!(
            cache
                .reference_slots(id, plan.references)
                .eq([0, 2, 6, 7, 16, 259])
        );
    }
    assert_eq!(cache.prepared, 1);
    assert_eq!(cache.classified, 0);
    assert_eq!(cache.references.len(), 1);
    assert_eq!(cache.references.get(&id).unwrap().as_ref(), &[7, 16, 259]);
    assert_eq!(cache.receiver(&module, id), Some(Receiver::Other));
    Arc::make_mut(&mut module).functions[1].params.truncate(7);
    let plan = cache.validate(&module, None, id).unwrap();
    assert!(cache.reference_slots(id, plan.references).eq([0, 2, 6]));
    assert_eq!(cache.prepared, 2);
    assert_eq!(cache.references.capacity(), 0);
    assert!(cache.plans[1].receiver.is_none());
}

#[test]
fn changing_the_linked_image_or_rebinding_a_slot_discards_prior_success() {
    let mut module = image();
    let mut cache = Conventions::default();
    let edge = |cache: &mut Conventions, module: &Arc<VbcModule>| {
        cache.validate(module, Some(FunctionId(0)), FunctionId(1))
    };
    edge(&mut cache, &module).unwrap();
    assert_eq!(Arc::strong_count(&module), 1);
    let relinked = Arc::make_mut(&mut module);
    relinked.functions[1] = relinked.functions[2].clone();
    // Reuse the same declared id as a valid caller. Lookup is by slot.
    relinked.functions[1].id = FunctionId(0);
    assert!(
        edge(&mut cache, &module)
            .unwrap_err()
            .to_string()
            .contains("incompatible owned")
    );
    edge(&mut cache, &image()).unwrap();
    assert_eq!(cache.prepared, 6);
}

#[test]
fn cold_and_repeated_errors_preserve_lookup_and_body_precedence() {
    let mut module = image();
    let functions = &mut Arc::make_mut(&mut module).functions;
    functions[0].closure_capture_count = Some(1);
    functions[1].invocation_type_params = 1;
    let mut cache = Conventions::default();
    for _ in 0..2 {
        let mut rejected = |src, dst| {
            cache
                .validate(&module, Some(FunctionId(src)), FunctionId(dst))
                .unwrap_err()
        };
        assert!(matches!(
            rejected(7, 8),
            InterpreterError::FunctionNotFound(FunctionId(8))
        ));
        assert!(matches!(
            rejected(7, 1),
            InterpreterError::FunctionNotFound(FunctionId(7))
        ));
        assert!(
            matches!(rejected(0, 1), InterpreterError::InvalidBytecode { pc: 0, message } if message.contains("closure environment"))
        );
        assert!(
            matches!(cache.validate(&module, None, FunctionId(1)), Err(InterpreterError::InvalidBytecode { pc: 0, message }) if message.contains("locally quantified"))
        );
    }
    assert_eq!(cache.prepared, 0);
}

fn generic_ref() -> InterpreterState {
    let mut module = image();
    let body = &mut Arc::make_mut(&mut module).functions[0];
    body.type_params.push(TypeParamDescriptor {
        id: TypeParamId(7),
        ..Default::default()
    });
    body.is_generic = true;
    body.params.push(ParamDescriptor {
        type_ref: TypeRef::Concrete(TypeId::PTR),
        ..Default::default()
    });
    let reference = TypeRef::reference(
        TypeRef::Generic(TypeParamId(7)),
        Mutability::Immutable,
        CbgrTier::Tier0,
    );
    body.semantic_params = Some(List::from_iter([Some(reference)]));
    InterpreterState::new(module)
}

fn enter(state: &mut InterpreterState, value: Value, ty: TypeId) -> InterpreterResult<Value> {
    let base = state.call_stack.push_frame(FunctionId(0), 1, 0, Reg(0))?;
    assert_eq!(base, state.registers.push_frame(1));
    state
        .call_stack
        .set_generic_witnesses(Box::new([TypeRef::Concrete(ty)]));
    state.registers.set(base, Reg(0), value);
    let result = validate_frame_parameter_convention(state);
    assert_eq!(
        state.call_stack.pop_frame()?.parameter_convention_checked,
        result.is_ok()
    );
    let bound = state.registers.get(base, Reg(0));
    state.registers.pop_frame(base);
    result.map(|()| bound)
}

#[test]
fn cached_reference_slots_use_live_witnesses_rights_extent_and_generation() {
    use crate::interpreter::heap::OBJECT_HEADER_SIZE;
    let mut state = generic_ref();
    let owner = state
        .heap
        .alloc_with_init(TypeId::U8, 1, |bytes| bytes[0] = 255)
        .unwrap();
    let rights = Capabilities::new(Capabilities::READ | Capabilities::WRITE);
    let mut slice = FatRef::slice(
        owner.data_ptr(),
        owner.generation(),
        owner.epoch(),
        rights,
        1,
    );
    slice.offset = OBJECT_HEADER_SIZE as u32;
    slice.reserved = crate::array_storage::PackedElement {
        width: 1,
        float: false,
    }
    .format()
    .into();
    // A non-projection must never cause a generic layout check.
    enter(&mut state, Value::unit(), TypeId::U16).unwrap();
    for (ty, expected) in [(TypeId::U8, 255), (TypeId::I8, -1)] {
        let arg = state
            .heap
            .project_packed_slice_element(slice, 0, rights)
            .unwrap();
        let grant = enter(&mut state, arg, ty).unwrap();
        assert_eq!(
            state
                .heap
                .read_projected_element(grant)
                .unwrap()
                .try_as_i64(),
            Some(expected)
        );
        assert!(
            state
                .heap
                .write_projected_element(grant, Value::from_i64(9))
                .is_err()
        );
    }
    let arg = state
        .heap
        .project_packed_slice_element(slice, 0, rights)
        .unwrap();
    assert!(
        enter(&mut state, arg, TypeId::U16)
            .unwrap_err()
            .to_string()
            .contains("packed element storage")
    );
    let fresh = state
        .heap
        .project_packed_slice_element(slice, 0, rights)
        .unwrap();
    assert!(enter(&mut state, arg, TypeId::U8).is_err());
    enter(&mut state, fresh, TypeId::U8).unwrap();
    assert_eq!(state.conventions.prepared, 1);
}

#[test]
fn frame_window_and_captures_bound_the_prepared_parameter_slots() {
    let mut module = image();
    let body = &mut Arc::make_mut(&mut module).functions[0];
    body.closure_capture_count = Some(2);
    body.register_count = 4;
    for type_ref in [
        TypeRef::Concrete(TypeId::PTR),
        TypeRef::reference(
            TypeRef::Concrete(TypeId::I8),
            Mutability::Mutable,
            CbgrTier::Tier0,
        ),
    ] {
        body.params.push(ParamDescriptor {
            type_ref,
            ..Default::default()
        });
    }
    // Wrong arity: use the ABI rather than shifting the semantic formals.
    body.semantic_params = Some(List::from_iter([Some(TypeRef::Concrete(TypeId::PTR))]));
    let mut state = InterpreterState::new(module);
    for n in [3, 4, 3] {
        let base = state
            .call_stack
            .push_frame(FunctionId(0), n, 0, Reg(0))
            .unwrap();
        state.registers.push_frame(n);
        for slot in 0..n {
            state
                .registers
                .set(base, Reg(slot), Value::projected_slot(1).unwrap());
        }
        let result = validate_frame_parameter_convention(&mut state);
        if n == 4 {
            assert!(matches!(
                result,
                Err(InterpreterError::CbgrViolation { .. })
            ));
        } else {
            result.unwrap();
        }
        state.call_stack.pop_frame().unwrap();
        state.registers.pop_frame(base);
    }
    assert_eq!(state.conventions.prepared, 1);
    state.reset();
    assert!(state.conventions.plans.is_empty());
    assert!(state.conventions.references.is_empty());
}

#[test]
fn dispatch_budget_precedes_even_an_invalid_cached_edge() {
    use crate::interpreter::dispatch_table::dispatch_loop_table_with_entry_depth;
    let mut state = InterpreterState::new(image());
    state
        .call_stack
        .push_frame(FunctionId(0), 0, 0, Reg(0))
        .unwrap();
    state
        .call_stack
        .push_frame(FunctionId(2), 0, 0, Reg(0))
        .unwrap();
    state.config.max_instructions = 2;
    for _ in 0..2 {
        assert!(
            matches!(dispatch_loop_table_with_entry_depth(&mut state,1),Err(InterpreterError::InvalidBytecode{pc:0,message}) if message.contains("incompatible owned"))
        );
    }
    assert!(matches!(
        dispatch_loop_table_with_entry_depth(&mut state, 1),
        Err(InterpreterError::InstructionLimitExceeded { count: 3, limit: 2 })
    ));
    assert_eq!(state.conventions.prepared, 2);
}
