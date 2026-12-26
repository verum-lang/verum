//! Strict decoding may prepare receiver IDs before a VM needs dispatch data.
//! It must retain declaration order, mutation semantics and independent checks.
use verum_vbc::{
    FunctionDescriptor, FunctionId, TypeDescriptor, TypeId, TypeKind, VbcError, VbcModule,
    deserialize::deserialize_module_validated, serialize::serialize_module,
    validate::validate_module,
};

fn fixture(count: u32, methods: u32) -> VbcModule {
    let mut module = VbcModule::new("lookup".into());
    for slot in 0..count {
        let name = module.intern_string(&format!("Type{slot}"));
        module.types.push(TypeDescriptor {
            id: TypeId(100_000 + 13 * slot),
            name,
            kind: TypeKind::Record,
            ..TypeDescriptor::default()
        });
    }
    for slot in 0..methods {
        let name = module.intern_string(&format!("fn{slot}"));
        let mut function = FunctionDescriptor::new(name);
        function.id = FunctionId(slot);
        function.parent_type = Some(module.types[count as usize - 1].id);
        module.add_function(function);
    }
    module
}

#[test]
fn both_sides_of_id_preparation_reject_invalid_parent_after_reserialization() {
    for (types, methods) in [(2, 1), (63, 32), (64, 31), (64, 32), (257, 150)] {
        let input = fixture(types, methods);
        let bytes = serialize_module(&input).unwrap();
        let mut module = deserialize_module_validated(&bytes).unwrap();
        let missing = TypeId(41_234_567);
        assert!(module.get_type(missing).is_none());
        module.functions[0].parent_type = Some(missing);
        assert!(
            matches!(validate_module(&module), Err(VbcError::InvalidTypeId(id)) if id == missing.0)
        );
        let damaged = serialize_module(&module).unwrap();
        assert!(
            matches!(deserialize_module_validated(&damaged), Err(VbcError::InvalidTypeId(id)) if id == missing.0)
        );
    }
}

#[test]
fn duplicate_sparse_ids_keep_the_first_position_across_mutation_and_clone() {
    let input = fixture(128, 64);
    let bytes = serialize_module(&input).unwrap();
    let mut module = deserialize_module_validated(&bytes).unwrap();
    let id = TypeId(u32::MAX - 123);
    let mut extra = module.types[0].clone();
    extra.id = id;
    module.types.push(extra.clone());
    assert_eq!(module.type_index_by_id(id), Some(128));
    module.types.push(extra.clone());
    assert!(std::ptr::eq(
        module.get_type(id).unwrap(),
        &module.types[128]
    ));
    let copy = module.clone();
    module.types.insert(0, extra);
    assert_eq!(module.type_index_by_id(id), Some(0));
    module.types[0].id = TypeId(41_234_567);
    assert_eq!(module.type_index_by_id(id), Some(129));
    module.types.remove(0);
    assert_eq!(module.type_index_by_id(id), Some(128));
    module.types.remove(128);
    module.types.remove(128);
    assert!(module.get_type(id).is_none());
    assert_eq!(copy.type_index_by_id(id), Some(128));
    assert!(std::ptr::eq(copy.get_type(id).unwrap(), &copy.types[128]));
}

#[test]
fn descriptor_changes_after_dispatch_cannot_retain_a_previous_receiver() {
    let mut input = fixture(128, 64);
    let owner = input.types[0].id;
    input.functions[0].parent_type = Some(owner);
    let bytes = serialize_module(&input).unwrap();
    let module = deserialize_module_validated(&bytes).unwrap();
    assert_eq!(module.type_index_by_id(owner), Some(0));
    let interpreter =
        verum_vbc::interpreter::Interpreter::try_new_validated(module.into()).unwrap();
    let mut edited = interpreter.module().clone();
    let last = edited.types.len();
    let mut extra = edited.types[1].clone();
    extra.id = TypeId(50_000_000);
    edited.types.push(extra);
    assert_eq!(edited.type_index_by_id(TypeId(50_000_000)), Some(last));
    assert_eq!(
        interpreter.module().type_index_by_id(TypeId(50_000_000)),
        None
    );
    edited.types.pop();
    edited.types[0].id = TypeId(41_234_567);
    assert!(edited.get_type(owner).is_none());
    assert_eq!(interpreter.module().type_index_by_id(owner), Some(0));
    assert!(matches!(validate_module(&edited), Err(VbcError::InvalidTypeId(id)) if id == owner.0));
}
