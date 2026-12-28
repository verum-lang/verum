//! The same DropTyped site can run with fresh owners, images and witnesses.
//! Observe the operand cursor, register generations and actual releases.
use super::{Fixture, VALUE_BYTES, handle_drop_typed, prepare_generic_drop};
use crate::{
    Reg, Value,
    interpreter::{
        InterpreterError, InterpreterResult, dispatch_table::DispatchResult,
        state::PendingException,
    },
    types::{
        FieldDescriptor, TypeDescriptor, TypeId, TypeKind, TypeParamDescriptor, TypeParamId,
        TypeRef,
    },
};
use std::sync::Arc;

const RECORD: TypeId = TypeId(TypeId::FIRST_USER);
const INT: TypeRef = TypeRef::Concrete(TypeId::INT);

fn declare_record(fixture: &mut Fixture, last: TypeRef) {
    let module = Arc::make_mut(&mut fixture.state.module);
    let mut record = TypeDescriptor {
        id: RECORD,
        name: module.intern_string("Triple"),
        kind: TypeKind::Record,
        size: (3 * VALUE_BYTES) as u32,
        alignment: VALUE_BYTES as u32,
        ..Default::default()
    };
    for (index, ty) in [INT, INT, last].into_iter().enumerate() {
        record.fields.push(FieldDescriptor {
            name: module.intern_string(["a", "b", "c"][index]),
            offset: (index * VALUE_BYTES) as u32,
            type_ref: ty.clone(),
            declaration_type: Some(ty),
            ..Default::default()
        });
    }
    module.types.push(record);
}

fn record(last: TypeRef) -> Fixture {
    let mut fixture = Fixture::new();
    declare_record(&mut fixture, last);
    fixture.prepare_typed_drop(Value::unit(), TypeRef::Concrete(RECORD));
    fixture
}

fn triple(fixture: &mut Fixture, owner: TypeId, last: Value) -> Value {
    let object = fixture.object(owner, &[Value::from_i64(1), Value::from_i64(2), last]);
    Value::from_ptr(object.as_ptr())
}

fn run(fixture: &mut Fixture, value: Value, work: usize) -> InterpreterResult<()> {
    let state = &mut fixture.state;
    // Only the operands are replayed. Rewriting bytecode with Arc::make_mut
    // here could replace the image and hide a stale lookup on the second call.
    state.set_pc(2);
    state.set_reg(Reg(0), value);
    state.set_reg(Reg(1), Value::from_i64(71));
    let pending = state.current_exception.is_some();
    state.config.typed_copy_limits.max_work = work;
    let generation = state.registers.get_generation(0);
    let sibling = state.registers.get_generation(1);
    let frees = state.heap.stats().total_frees;
    let result = handle_drop_typed(state);
    assert_eq!(state.pc() as usize, state.module.bytecode.len());
    assert_eq!(state.registers.get_generation(1), sibling);
    assert_eq!(state.get_reg(Reg(1)).try_as_i64(), Some(71));
    if pending {
        assert!(
            matches!(&state.current_exception, Some(PendingException::Thrown(v))
            if v.try_as_i64() == Some(73))
        );
    } else {
        assert!(state.current_exception.is_none());
    }
    match result {
        Ok(DispatchResult::Continue) => {
            assert!(state.get_reg(Reg(0)).is_unit());
            assert_eq!(state.registers.get_generation(0), generation + 1);
            Ok(())
        }
        Ok(_) => panic!("unexpected control transfer from record destruction"),
        Err(error) => {
            assert_eq!(state.get_reg(Reg(0)).to_bits(), value.to_bits());
            assert_eq!(state.registers.get_generation(0), generation);
            assert_eq!(state.heap.stats().total_frees, frees);
            Err(error)
        }
    }
}

fn budget_error(result: InterpreterResult<()>) {
    assert!(
        matches!(result, Err(InterpreterError::InvalidOperand { ref message })
        if message == "typed destruction exceeds its runtime work budget"),
        "{result:?}"
    );
}

#[test]
fn three_ignored_fields_charge_root_and_release_on_every_visit() {
    let mut fixture = record(INT);
    for last in [31, 42] {
        let value = triple(&mut fixture, RECORD, Value::from_i64(last));
        let frees = fixture.state.heap.stats().total_frees;
        budget_error(run(&mut fixture, value, 4));
        assert!(fixture.state.heap.contains(value.as_ptr()));
        run(&mut fixture, value, 5).unwrap();
        assert!(fixture.state.drop_plans.is_some());
        assert_eq!(fixture.state.heap.stats().total_frees, frees + 1);
        assert!(!fixture.state.heap.contains(value.as_ptr()));
    }
    fixture.state.reset();
    assert!(fixture.state.drop_plans.is_none());
}

#[test]
fn active_throw_survives_cleanup_at_a_previously_prepared_site() {
    let mut fixture = record(INT);
    let first = triple(&mut fixture, RECORD, Value::from_i64(4));
    run(&mut fixture, first, 5).unwrap();
    assert!(fixture.state.drop_plans.is_some());
    fixture.state.current_exception = Some(PendingException::Thrown(Value::from_i64(73)));
    let second = triple(&mut fixture, RECORD, Value::from_i64(5));
    budget_error(run(&mut fixture, second, 4));
    run(&mut fixture, second, 5).unwrap();
    assert!(!fixture.state.heap.contains(second.as_ptr()));
}

#[test]
fn repeated_record_drop_checks_liveness_nominal_owner_and_exact_extent() {
    let mut fixture = record(INT);
    let value = triple(&mut fixture, RECORD, Value::from_i64(3));
    run(&mut fixture, value, 5).unwrap();
    // No intervening allocation can have reused the original address.
    assert!(
        matches!(run(&mut fixture, value, 5), Err(InterpreterError::Panic { message })
        if message.contains("not a live owned object"))
    );
    for len in [2, 4] {
        let bad = fixture.object(RECORD, &[Value::from_i64(1); 4][..len]);
        let value = Value::from_ptr(bad.as_ptr());
        // At four units the full walk must diagnose the extent first. At
        // five the prepared plan can run and must give the same error.
        for work in [4, 5] {
            assert!(
                matches!(run(&mut fixture, value, work), Err(InterpreterError::Panic { message })
                if message == "typed destruction payload extent does not match its declaration")
            );
            assert!(fixture.state.heap.contains(bad.as_ptr()));
        }
    }
    let other = triple(&mut fixture, TypeId::TUPLE, Value::from_i64(3));
    assert!(
        matches!(run(&mut fixture, other, 5), Err(InterpreterError::Panic { message })
        if message.contains("nominal owner mismatch"))
    );
    assert!(fixture.state.heap.contains(other.as_ptr()));
}

#[test]
fn vacant_record_charges_only_the_root_even_after_a_live_record() {
    let mut fixture = record(INT);
    let value = triple(&mut fixture, RECORD, Value::from_i64(3));
    run(&mut fixture, value, 5).unwrap();
    let frees = fixture.state.heap.stats().total_frees;
    budget_error(run(&mut fixture, Value::unit(), 0));
    run(&mut fixture, Value::unit(), 1).unwrap();
    run(&mut fixture, Value::unit(), 5).unwrap();
    assert_eq!(fixture.state.heap.stats().total_frees, frees);
}

// The third field now owns a nested allocation. Both its visit and its
// release must be accounted for before consuming either owner.
fn check_nested(fixture: &mut Fixture, owner: TypeId) {
    let child = fixture.object(TypeId::TUPLE, &[Value::from_i64(3)]);
    let value = triple(fixture, owner, Value::from_ptr(child.as_ptr()));
    let frees = fixture.state.heap.stats().total_frees;
    budget_error(run(fixture, value, 6));
    assert!(fixture.state.heap.contains(value.as_ptr()));
    assert!(fixture.state.heap.contains(child.as_ptr()));
    run(fixture, value, 7).unwrap();
    assert!(!fixture.state.heap.contains(value.as_ptr()));
    assert!(!fixture.state.heap.contains(child.as_ptr()));
    assert_eq!(fixture.state.heap.stats().total_frees, frees + 2);
}

#[test]
fn same_type_id_and_pc_in_a_different_image_use_the_new_field_declaration() {
    let mut fixture = record(INT);
    let value = triple(&mut fixture, RECORD, Value::from_i64(3));
    run(&mut fixture, value, 5).unwrap();
    let next = record(TypeRef::Tuple(vec![INT]));
    assert_eq!(fixture.state.module.bytecode, next.state.module.bytecode);
    // The old module remains live. A live owner alone is insufficient.
    let original = Arc::clone(&fixture.state.module);
    fixture.state.module = Arc::clone(&next.state.module);
    check_nested(&mut fixture, RECORD);
    fixture.state.module = original;
    let value = triple(&mut fixture, RECORD, Value::from_i64(4));
    run(&mut fixture, value, 5).unwrap();
}

#[test]
fn same_site_and_record_owner_require_the_current_concrete_witness() {
    let applied = |argument| TypeRef::Instantiated {
        base: RECORD,
        args: vec![argument],
    };
    let first = applied(INT);
    let mut fixture = prepare_generic_drop(Value::unit(), Some(first), 5);
    fixture.state.current_exception = None;
    // The function parameter and the record parameter are different binders.
    let id = TypeParamId(11);
    declare_record(&mut fixture, TypeRef::Generic(id));
    let record = &mut Arc::make_mut(&mut fixture.state.module).types[0];
    record.type_params.push(TypeParamDescriptor {
        id,
        ..Default::default()
    });
    record.size = 0;
    let value = triple(&mut fixture, RECORD, Value::from_i64(3));
    run(&mut fixture, value, 5).unwrap();
    assert!(fixture.state.drop_plans.is_some());
    fixture.state.call_stack.clear_current_generic_witnesses();
    assert!(matches!(
        run(&mut fixture, Value::unit(), 5),
        Err(InterpreterError::InvalidOperand { message })
            if message.contains("unresolved declaration witnesses")
    ));
    fixture
        .state
        .call_stack
        .set_generic_witnesses(Box::new([applied(TypeRef::Tuple(vec![INT]))]));
    check_nested(&mut fixture, RECORD);
}

#[test]
fn repeated_nested_cleanup_borrows_the_plan_but_never_the_owner_or_budget() {
    let mut fixture = record(TypeRef::Tuple(vec![INT]));
    let key = TypeRef::Concrete(RECORD);
    check_nested(&mut fixture, RECORD);
    let lookup = |f: &Fixture| {
        f.state
            .drop_plans
            .as_deref()
            .unwrap()
            .find(&f.state.module, &key)
    };
    let first = lookup(&fixture).unwrap();
    assert!(first.flat.is_none());
    check_nested(&mut fixture, RECORD);
    let again = lookup(&fixture).unwrap();
    assert!(std::ptr::eq(&*first, &*again));

    // A module with the same bytecode and ID may have changed its layout.
    // Even an Arc with a single strong owner detaches the weak cache key.
    let record = &mut Arc::make_mut(&mut fixture.state.module).types[0];
    record.fields[2].declaration_type = Some(INT);
    record.fields[2].type_ref = INT;
    assert!(lookup(&fixture).is_none());
    let value = triple(&mut fixture, RECORD, Value::from_i64(17));
    run(&mut fixture, value, 5).unwrap();
    assert!(lookup(&fixture).unwrap().flat.is_some());
    assert!(first.flat.is_none());
}

#[test]
fn plan_retention_bounds_include_empty_variants_and_witness_width() {
    use super::super::flat_drop::Prepared;
    use crate::drop_plan::DropPlan;
    let mut prepared = Prepared {
        ty: TypeRef::Concrete(RECORD),
        plan: DropPlan::Sum {
            owner: RECORD,
            variants: (0..65).map(|n| (n, Default::default())).collect(),
        },
        flat: None,
    };
    assert!(!prepared.reusable());
    prepared.plan = DropPlan::Record {
        owner: RECORD,
        owner_args: Default::default(),
        fields: [DropPlan::Ignore].into_iter().collect(),
    };
    assert!(prepared.reusable());
    prepared.ty = TypeRef::Instantiated {
        base: RECORD,
        args: vec![INT; 9],
    };
    assert!(!prepared.reusable());
    prepared.ty = TypeRef::Generic(TypeParamId(0));
    assert!(!prepared.reusable());
}

#[test]
fn warm_generic_site_checks_projection_and_survives_plan_eviction() {
    let key = TypeRef::Concrete(RECORD);
    let mut f = prepare_generic_drop(Value::unit(), Some(key.clone()), 5);
    declare_record(&mut f, INT);
    let first = triple(&mut f, RECORD, Value::from_i64(3));
    run(&mut f, first, 5).unwrap();
    let lookup = |f: &Fixture| {
        f.state
            .drop_plans
            .as_deref()
            .unwrap()
            .find(&f.state.module, &key)
    };
    let held = lookup(&f).unwrap();

    // A new witness supplied by the same generic frame still needs its
    // receiver before the VM may consume the operand, even for Unit.
    let projection = TypeRef::RecordFieldProjection {
        owner: RECORD,
        ordinal: 0,
    };
    f.state
        .call_stack
        .set_generic_witnesses(Box::new([TypeRef::Tuple(vec![projection])]));
    assert!(matches!(
        run(&mut f, Value::unit(), 5),
        Err(InterpreterError::InvalidBytecode { message, .. })
        if message.contains("requires its receiver witness")
    ));
    assert!(std::ptr::eq(&*held, &*lookup(&f).unwrap()));

    // Replace the whole 16-slot ring. Keep the first declaration live as
    // a nested destructor would, while never mutating the module.
    for ordinal in 0..16 {
        let args = (0..4)
            .map(|bit| {
                if ordinal & (1 << bit) == 0 {
                    INT
                } else {
                    TypeRef::Concrete(TypeId::BOOL)
                }
            })
            .collect();
        f.state
            .call_stack
            .set_generic_witnesses(Box::new([TypeRef::Tuple(args)]));
        run(&mut f, Value::unit(), 1).unwrap();
    }
    assert!(lookup(&f).is_none());
    assert_eq!(held.ty, key);
    assert!(
        matches!(&held.plan, crate::drop_plan::DropPlan::Record { owner, .. } if *owner == RECORD)
    );
    f.state
        .call_stack
        .set_generic_witnesses(Box::new([key.clone()]));
    let next = triple(&mut f, RECORD, Value::from_i64(4));
    budget_error(run(&mut f, next, 4));
    run(&mut f, next, 5).unwrap();
    assert!(!std::ptr::eq(&*held, &*lookup(&f).unwrap()));
}
