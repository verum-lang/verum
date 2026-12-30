//! Instance lookup is shared by CallM and its read-only graph preview.
use super::{
    Arc, BoundCache, FunctionDescriptor, FunctionId, Instance, SLOTS, StringId, VbcModule,
};
use crate::bytecode::encode_instruction;
use crate::instruction::{Instruction, Reg};
use crate::module::ParamDescriptor;
use crate::types::{TypeId, TypeRef};

fn declare(module: &mut VbcModule, selector: StringId) -> FunctionId {
    let mut body = FunctionDescriptor::new(selector);
    body.id = FunctionId(module.functions.len() as u32);
    body.has_source_body = true;
    body.params.push(ParamDescriptor {
        name: module.intern_string("self"),
        type_ref: TypeRef::Concrete(TypeId::INT),
        ..Default::default()
    });
    body.return_type = TypeRef::Concrete(TypeId::INT);
    body.register_count = 1;
    body.bytecode_offset = module.bytecode.len() as u32;
    encode_instruction(&Instruction::Ret { value: Reg(0) }, &mut module.bytecode);
    body.bytecode_length = module.bytecode.len() as u32 - body.bytecode_offset;
    module.add_function(body)
}

fn image() -> (VbcModule, [StringId; 3]) {
    let mut m = VbcModule::new("fixture".into());
    let first = m.intern_string("Sample.first");
    let mut collisions = (0..SLOTS * 32)
        .map(|i| m.intern_string(&format!("Sample.other{i}")))
        .filter(|&id| Instance::slot(id, 0) == Instance::slot(first, 0));
    let selectors = [
        first,
        collisions.next().unwrap(),
        collisions.next().unwrap(),
    ];
    (m, selectors)
}

#[test]
fn alternating_collisions_keep_both_previews_in_the_original_space() {
    let (mut m, [a, b, c]) = image();
    let [first, second, third] = [a, b, c].map(|key| declare(&mut m, key));
    let m = Arc::new(m);
    let mut cache = BoundCache::default();
    assert_eq!(cache.declared_instance(&m, a, 0).unwrap().0, first);
    assert!(cache.preview_instance(&m, b).is_none());
    for _ in 0..8 {
        for (selector, expected) in [(b, second), (a, first)] {
            assert_eq!(
                cache.declared_instance(&m, selector, 0).unwrap().0,
                expected
            );
            assert_eq!(cache.preview_instance(&m, a).unwrap().0, first);
            assert_eq!(cache.preview_instance(&m, b).unwrap().0, second);
            assert!(cache.preview_instance(&m, c).is_none());
        }
    }
    assert_eq!(cache.declared_instance(&m, c, 0).unwrap().0, third);
    assert!(cache.preview_instance(&m, a).is_none());
    assert_eq!(cache.preview_instance(&m, b).unwrap().0, second);
    assert_eq!(cache.declared_instance(&m, a, 0).unwrap().0, first);
    assert_eq!(cache.instances.len(), SLOTS);
}

#[test]
fn negative_declarations_and_neighbouring_arities_never_supply_a_target() {
    let (mut m, [a, missing, _]) = image();
    let first = declare(&mut m, a);
    let m = Arc::new(m);
    let mut cache = BoundCache::default();
    assert_eq!(cache.declared_instance(&m, a, 0).unwrap().0, first);
    assert!(cache.declared_instance(&m, missing, 0).is_none());
    assert!(cache.preview_instance(&m, missing).is_none());
    assert_eq!(cache.preview_instance(&m, a).unwrap().0, first);
    // Arity one hashes to the opposite way for this selector.
    assert_eq!(Instance::slot(a, 1), Instance::slot(a, 0) ^ 1);
    assert!(cache.declared_instance(&m, a, 1).is_none());
    assert_eq!(cache.preview_instance(&m, a).unwrap().0, first);
}

#[test]
fn replacement_invalidates_both_the_displaced_body_and_cached_miss() {
    let (mut m, [a, b, _]) = image();
    let first = declare(&mut m, a);
    let mut m = Arc::new(m);
    let mut cache = BoundCache::default();
    assert_eq!(cache.declared_instance(&m, a, 0).unwrap().0, first);
    assert!(cache.declared_instance(&m, b, 0).is_none());
    let changed = Arc::make_mut(&mut m);
    declare(changed, a); // now ambiguous
    let added = declare(changed, b);
    assert!(cache.preview_instance(&m, a).is_none());
    assert_eq!(cache.declared_instance(&m, b, 0).unwrap().0, added);
    assert!(cache.declared_instance(&m, a, 0).is_none());
    assert!(cache.preview_instance(&m, a).is_none());
    assert_eq!(cache.preview_instance(&m, b).unwrap().0, added);
}
