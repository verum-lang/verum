use super::*;

fn key(receiver: u32, selector: u32, arity: u8) -> Key {
    Key::new(
        &TypeRef::Concrete(TypeId(receiver)),
        StringId(selector),
        arity,
        None,
        &[],
    )
    .unwrap()
}

#[test]
fn collision_replaces_a_slot_without_reusing_another_declaration() {
    let module = Arc::new(VbcModule::new("a".into()));
    let mut cache = BoundCache::default();
    let first = key(15, 42, 1);
    assert_eq!(cache.lookup(&module, first), None);
    cache.record(&module, first, FunctionId(12));
    assert_eq!(cache.lookup(&module, key(15, 42, 2)), None);
    assert_eq!(cache.lookup(&module, key(16, 42, 1)), None);
    assert_eq!(cache.lookup(&module, key(15, 43, 1)), None);
    assert_eq!(cache.lookup(&module.clone(), first), Some(FunctionId(12)));
    let collision = (43..10000)
        .map(|id| key(15, id, 1))
        .find(|k| k.slot() == first.slot())
        .unwrap();
    assert_eq!(cache.lookup(&module, collision), None);
    cache.record(&module, collision, FunctionId(45));
    assert_eq!(cache.lookup(&module, first), None);
    assert_eq!(cache.lookup(&module, collision), Some(FunctionId(45)));
    assert_eq!(cache.slots.len(), SLOTS);
}

#[test]
fn module_replacement_and_copy_on_write_invalidate_the_entire_table() {
    let mut module = Arc::new(VbcModule::new("same".into()));
    let other = Arc::new(VbcModule::new("same".into()));
    let mut cache = BoundCache::default();
    let first = key(15, 1, 1);
    let second = key(15, 1, 2);
    cache.record(&module, first, FunctionId(1));
    assert_eq!(Arc::strong_count(&module), 1);
    assert_eq!(cache.lookup(&other, first), None);
    Arc::make_mut(&mut module).name = "relinked".into();
    assert_eq!(cache.lookup(&module, first), None);
    cache.record(&module, second, FunctionId(2));
    assert_eq!(cache.lookup(&module, first), None);
    cache.record(&other, first, FunctionId(3));
    assert_eq!(cache.lookup(&other, second), None);
    assert_eq!(cache.lookup(&other, first), Some(FunctionId(3)));
}

#[test]
fn applied_protocol_and_type_arguments_always_reach_the_checker() {
    let ty = TypeRef::Concrete(TypeId(10));
    let selector = StringId(12);
    assert!(Key::new(&ty, selector, 0, Some(&ty), &[]).is_none());
    assert!(Key::new(&ty, selector, 0, None, std::slice::from_ref(&ty)).is_none());
    let applied = TypeRef::Instantiated { base: TypeId(10), args: vec![ty] };
    assert!(Key::new(&applied, selector, 0, None, &[]).is_none());
}
