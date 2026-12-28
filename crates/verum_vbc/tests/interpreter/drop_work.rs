//! Declaration identity, ownership and exact work accounting for both destruction walks.
use super::{
    CleanupPlan, DropStack, DropWork, InterpreterError, InterpreterState, Value, WorkPlan,
    drop_variant, execute_typed_drop, push_drop_work, validate_typed_drop,
};
use crate::{TypeId, TypeRef, VbcModule};
use std::sync::Arc;

fn choice() -> CleanupPlan {
    let item = CleanupPlan::Record {
        owner: TypeId::TUPLE,
        owner_args: Default::default(),
        fields: [CleanupPlan::Ignore, CleanupPlan::Text]
            .into_iter()
            .collect(),
    };
    CleanupPlan::Sum {
        owner: TypeId::TUPLE,
        variants: [
            (90, [CleanupPlan::Ignore].into_iter().collect()),
            (13, [item].into_iter().collect()),
        ]
        .into_iter()
        .collect(),
    }
}

#[test]
fn borrowed_fields_keep_declaration_identity_and_do_not_spill_a_single_child() {
    let sequence = CleanupPlan::SequenceStorage {
        fixed_length: None,
        element_type: TypeRef::Concrete(TypeId::TUPLE),
        element: verum_common::Heap::new(choice()),
    };
    let CleanupPlan::SequenceStorage { element, .. } = &sequence else {
        unreachable!()
    };
    let CleanupPlan::Sum { variants, .. } = &**element else {
        unreachable!()
    };
    let parent =
        WorkPlan::Borrowed(&sequence).element(std::borrow::Cow::Borrowed(element.as_ref()));
    let selected = &variants[1].1;
    let index = drop_variant(variants.as_slice(), 13).unwrap();
    assert_eq!(index, 1);
    assert_eq!(drop_variant(variants.as_slice(), 90).unwrap(), 0);
    assert!(matches!(drop_variant(variants.as_slice(), 1), Err(InterpreterError::Panic { .. })));
    let mut work = DropStack::new();
    let mut budget = 2;
    for binding in [parent.clone(), parent.child(index, 0)] {
        push_drop_work(
            &mut work,
            DropWork::Value(Value::unit(), binding),
            &mut budget,
        )
        .unwrap();
    }
    assert_eq!(budget, 0);
    assert!(!work.spilled());
    let Some(DropWork::Value(_, item)) = work.pop() else {
        unreachable!()
    };
    assert!(std::ptr::eq(item.plan(), &selected[0]));
}

#[test]
fn generated_descendants_outlive_handles_and_share_their_original_declaration() {
    let (left, right, sibling) = {
        let root = WorkPlan::generated(choice());
        let clone = root.clone();
        let CleanupPlan::Sum { variants, .. } = root.plan() else {
            unreachable!()
        };
        let branch = drop_variant(variants.as_slice(), 13).unwrap();
        let record = root.child(branch, 0);
        (
            record.child(0, 1),
            clone.child(branch, 0).child(0, 1),
            record.child(0, 0),
        )
    };
    assert!(matches!(left.plan(), CleanupPlan::Text));
    assert!(matches!(sibling.plan(), CleanupPlan::Ignore));
    assert!(std::ptr::eq(left.plan(), right.plan()));
}

#[test]
fn empty_walk_still_charges_the_root_in_validation_and_execution() {
    let mut state = InterpreterState::new(Arc::new(VbcModule::new("cleanup".into())));
    for (value, plan) in [
        (Value::from_i64(2), CleanupPlan::Ignore),
        (Value::unit(), choice()),
    ] {
        state.config.typed_copy_limits.max_work = 0;
        for rejected in [
            validate_typed_drop(&state, value, &plan),
            execute_typed_drop(&mut state, value, &plan),
        ] {
            assert!(matches!(
                rejected, Err(InterpreterError::InvalidOperand { message })
                    if message.contains("runtime work budget")
            ));
        }
        state.config.typed_copy_limits.max_work = 1;
        validate_typed_drop(&state, value, &plan).unwrap();
        execute_typed_drop(&mut state, value, &plan).unwrap();
    }
}

#[test]
fn reused_sum_plan_selects_the_live_tag_and_refuses_a_changed_payload() {
    let mut state = InterpreterState::new(Arc::new(VbcModule::new("sum".into())));
    let plan = choice();
    let make = |state: &mut InterpreterState, tag, count| {
        let object = state.heap.alloc_variant(TypeId::TUPLE, tag, count).unwrap();
        if count == 1 {
            // SAFETY: the fresh variant includes its 8-byte tag/count
            // prefix and exactly one Value. It has not escaped.
            unsafe {
                object
                    .data_ptr()
                    .add(8)
                    .cast::<Value>()
                    .write_unaligned(Value::from_i64(25));
            }
        }
        Value::from_ptr(object.as_ptr())
    };
    let first = make(&mut state, 90, 1);
    state.config.typed_copy_limits.max_work = 2;
    assert!(matches!(
        validate_typed_drop(&state, first, &plan),
        Err(InterpreterError::InvalidOperand { message })
            if message == "typed destruction exceeds its runtime work budget"
    ));
    assert!(state.heap.contains(first.as_ptr()));
    state.config.typed_copy_limits.max_work = 3;
    validate_typed_drop(&state, first, &plan).unwrap();
    execute_typed_drop(&mut state, first, &plan).unwrap();
    assert!(!state.heap.contains(first.as_ptr()));

    for (tag, count, refusal) in [
        (1, 1, "sum tag is not declared"),
        (90, 0, "payload extent does not match"),
        // Same arity, different branch. An integer is a valid ignored
        // word for tag 90 but cannot own the nested record of tag 13.
        (13, 1, "value is not an owned object"),
    ] {
        let value = make(&mut state, tag, count);
        let before = state.heap.stats().total_frees;
        assert!(matches!(
            validate_typed_drop(&state, value, &plan),
            Err(InterpreterError::Panic { message }) if message.contains(refusal)
        ));
        assert!(state.heap.contains(value.as_ptr()));
        assert_eq!(state.heap.stats().total_frees, before);
    }
}

#[test]
fn queued_generated_elements_hold_one_cursor_independent_of_depth() {
    use std::mem::size_of;
    assert!(size_of::<super::owned_plan::OwnedPlan>() <= 2 * size_of::<usize>());
    let mut plan = choice();
    for _ in 0..32 {
        plan = CleanupPlan::SequenceStorage {
            fixed_length: None,
            element_type: TypeRef::Concrete(TypeId::TUPLE),
            element: verum_common::Heap::new(plan),
        };
    }
    let mut cursor = WorkPlan::generated(plan);
    for _ in 0..32 {
        cursor = cursor.child(0, 0);
    }
    let selected = cursor.child(1, 0).child(0, 1);
    let mut queued = verum_common::List::new();
    for _ in 0..1024 {
        queued.push(selected.clone());
    }
    drop(cursor);
    drop(selected);
    let last = queued.pop().unwrap();
    assert!(matches!(last.plan(), CleanupPlan::Text));
    for element in queued {
        assert!(std::ptr::eq(last.plan(), element.plan()));
    }
}
