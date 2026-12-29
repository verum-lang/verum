use super::*;

#[test]
fn closed_application_keys_keep_all_witnesses_and_never_truncate_types() {
    let a = TypeRef::Concrete(TypeId::INT);
    let b = TypeRef::Concrete(TypeId::BOOL);
    let head = TypeId(500);
    let pair = TypeRef::instantiated(head, [a.clone(), b.clone()]);
    let nested = TypeRef::instantiated(head, [pair.clone()]);
    let selector = StringId(39);
    let make = |receiver: &TypeRef, protocol: Maybe<&TypeRef>, args: &[TypeRef]| {
        Application::new(receiver, selector, 1, protocol, args)
    };
    let key = make(&pair, Some(&a), &[a.clone(), b.clone()]).unwrap();
    for variant in [
        make(&pair, Some(&a), &[b.clone(), a.clone()]),
        make(&pair, None, &[a.clone(), b.clone()]),
        make(&pair, Some(&b), &[a.clone(), b.clone()]),
        make(&pair, Some(&a), &[a.clone()]),
        make(&TypeRef::Concrete(head), Some(&a), &[a.clone(), b.clone()]),
    ] {
        assert_ne!(key, variant.unwrap());
    }
    assert!(make(&nested, None, &[]).is_none());
    assert!(make(&pair, Some(&nested), &[]).is_none());
    assert!(make(&pair, None, &[nested.clone()]).is_none());
    let wide = [a.clone(), a.clone(), b];
    assert!(make(&pair, None, &wide).is_none());
    assert!(Specialization::new(key, FunctionId(0), &wide).is_none());
    assert!(Specialization::new(key, FunctionId(0), &[nested]).is_none());
}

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
    let applied = TypeRef::Instantiated {
        base: TypeId(10),
        args: vec![ty],
    };
    assert!(Key::new(&applied, selector, 0, None, &[]).is_none());
}

#[cfg(feature = "codegen")]
mod applied {
    use super::*;
    use crate::codegen::VbcCodegen;
    use crate::interpreter::Interpreter;
    use verum_fast_parser::Parser;

    fn compile(source: &str) -> VbcModule {
        let ast = Parser::new(source).parse_module().unwrap();
        VbcCodegen::new().compile_module(&ast).unwrap()
    }

    fn reader() -> VbcModule {
        compile(concat!(
            "module application;\n",
            include_str!("../fixtures/applied_receiver_witness.vr")
        ))
    }

    fn named(module: &VbcModule, name: &str) -> TypeId {
        module
            .types
            .iter()
            .find(|ty| module.get_string(ty.name) == Some(name))
            .unwrap()
            .id
    }

    #[test]
    fn borrowed_receivers_rebind_after_owner_hits_and_vm_reset() {
        let module = reader();
        let wire = crate::serialize::serialize_module(&module).unwrap();
        let restored = crate::deserialize::deserialize_module_validated(&wire).unwrap();
        for image in [module, restored] {
            let id = image.find_function_by_name("application.probe").unwrap();
            let mut vm = Interpreter::try_new_validated(Arc::new(image)).unwrap();
            for _ in 0..2 {
                assert!(vm.state.bound_cache.members.is_empty());
                assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(73));
                let cache = &vm.state.bound_cache;
                assert_eq!((cache.owner_scans, cache.owner_hits), (2, 2));
                assert!(cache.slots.is_empty());
                vm.reset();
            }
        }
    }

    #[test]
    fn bound_static_selector_rebinds_the_implementation_parameters() {
        let mut module = compile(concat!(
            "module consumer;\n",
            include_str!("../fixtures/static_receiver_application.vr")
        ));
        module.resolve_protocol_dispatch();
        // Probe the receiver-only bound selector directly. An applied static
        // call can choose the projection-aware path without asking for an owner.
        let selector = module.intern_string("static:consumer.Measure.width");
        let pair = named(&module, "Pair");
        let image = Arc::new(module);
        let mut cache = BoundCache::default();
        let mut resolve = |left, right| {
            let ty =
                TypeRef::instantiated(pair, [TypeRef::Concrete(left), TypeRef::Concrete(right)]);
            let found = cache.resolve(&image, &ty, selector, 0, None, &[]);
            assert_eq!(found, image.try_bound_method(&ty, selector, 0));
            found.unwrap().unwrap()
        };
        let first = resolve(TypeId::U8, TypeId::U32);
        let second = resolve(TypeId::U32, TypeId::U8);
        assert_eq!(first.0, second.0);
        assert_ne!(first.1, second.1);
        assert_eq!((cache.owner_scans, cache.owner_hits), (1, 1));

        // These receivers collide by design. Results must include a fresh
        // ordered witness array even when the selected body is the same.
        for (left, right, expected) in [
            (TypeId::U8, TypeId::U32, &first),
            (TypeId::U32, TypeId::U8, &second),
            (TypeId::U8, TypeId::U32, &first),
        ] {
            let ty =
                TypeRef::instantiated(pair, [TypeRef::Concrete(left), TypeRef::Concrete(right)]);
            for _ in 0..2 {
                let mut found = cache
                    .dispatch(&image, &ty, selector, 0, None, &[])
                    .unwrap()
                    .unwrap();
                assert_eq!(&found, expected);
                found.1.clear();
            }
        }
        assert_eq!(cache.application_hits, 3);
    }

    #[test]
    fn complete_binding_never_bypasses_rejection_or_image_replacement() {
        let mut image = Arc::new(reader());
        let mut cache = BoundCache::default();
        let head = named(&image, "Reader");
        let receiver = TypeRef::Concrete(head);
        let selector = image.strings.lookup("dyn:application.Mark.mark").unwrap();
        let mark = named(&image, "Mark");
        let int = TypeRef::instantiated(mark, [TypeRef::Concrete(TypeId::INT)]);
        let boolean = TypeRef::instantiated(mark, [TypeRef::Concrete(TypeId::BOOL)]);
        let mut compare = |module: &Arc<VbcModule>, protocol, arity, witnesses: &[TypeRef]| {
            let expected =
                module.try_applied_bound_method(&receiver, selector, arity, protocol, witnesses);
            let found = cache.dispatch(module, &receiver, selector, arity, protocol, witnesses);
            assert_eq!(found, expected);
            found
        };
        let first = compare(&image, Some(&int), 0, &[]).unwrap().unwrap();
        assert_eq!(
            compare(&image, Some(&int), 0, &[]).unwrap(),
            Some(first.clone())
        );
        assert!(compare(&image, Some(&int), 1, &[]).is_err());
        assert!(compare(&image, Some(&int), 0, &[TypeRef::Concrete(TypeId::INT)]).is_err());
        let second = compare(&image, Some(&boolean), 0, &[]).unwrap().unwrap();
        assert_ne!(first.0, second.0);
        assert_eq!(compare(&image, Some(&int), 0, &[]).unwrap(), Some(first));
        let ty = Arc::make_mut(&mut image)
            .types
            .iter_mut()
            .find(|ty| ty.id == head)
            .unwrap();
        let row = ty
            .protocols
            .iter_mut()
            .find(|row| row.methods.first() == Some(&second.0.0))
            .unwrap();
        row.application.as_mut().unwrap().arguments = vec![TypeRef::Concrete(TypeId::INT)];
        for _ in 0..2 {
            assert!(compare(&image, Some(&int), 0, &[]).is_err());
        }
        assert_eq!(cache.application_hits, 1);
    }

    #[test]
    fn one_owner_still_checks_body_arity_protocol_and_witnesses_on_every_hit() {
        let mut module = Arc::new(reader());
        let mut cache = BoundCache::default();
        let receiver = TypeRef::Concrete(named(&module, "Reader"));
        let selector = module.strings.lookup("dyn:application.Mark.mark").unwrap();
        let mark = named(&module, "Mark");
        let application = |ty| TypeRef::instantiated(mark, [TypeRef::Concrete(ty)]);
        let int = application(TypeId::INT);
        let boolean = application(TypeId::BOOL);
        let other = TypeRef::instantiated(named(&module, "Read"), [TypeRef::Concrete(TypeId::INT)]);
        let mut select =
            |module: &Arc<VbcModule>, arity, applied: Option<&TypeRef>, witnesses: &[TypeRef]| {
                let expected =
                    module.try_applied_bound_method(&receiver, selector, arity, applied, witnesses);
                let actual = cache.resolve(module, &receiver, selector, arity, applied, witnesses);
                assert_eq!(actual, expected);
                actual
            };
        let first = select(&module, 0, Some(&int), &[]).unwrap().unwrap();
        let second = select(&module, 0, Some(&boolean), &[]).unwrap().unwrap();
        assert_ne!(first.0, second.0);
        for invalid in [None, Some(&other), Some(&application(TypeId::TEXT))] {
            assert!(select(&module, 0, invalid, &[]).is_err());
        }
        assert!(select(&module, 1, Some(&int), &[]).is_err());
        assert!(select(&module, 0, Some(&int), &[TypeRef::Concrete(TypeId::INT)]).is_err());
        assert_eq!(select(&module, 0, Some(&int), &[]).unwrap(), Some(first));
        assert_eq!(Arc::strong_count(&module), 1);
        let row = Arc::make_mut(&mut module)
            .types
            .iter_mut()
            .find(|ty| Some(ty.id) == receiver.base_type_id())
            .unwrap()
            .protocols
            .iter_mut()
            .find(|row| row.methods.first() == Some(&second.0.0))
            .unwrap();
        row.application.as_mut().unwrap().arguments = vec![TypeRef::Concrete(TypeId::INT)];
        for _ in 0..2 {
            assert!(
                select(&module, 0, Some(&int), &[])
                    .unwrap_err()
                    .contains("multiple implementations")
            );
        }
        assert_eq!((cache.owner_scans, cache.owner_hits), (2, 8));
    }

    #[test]
    fn alias_steps_misses_and_collisions_do_not_manufacture_a_declaration() {
        let mut module = reader();
        let head = named(&module, "Reader");
        let mut alias = module.get_type(head).unwrap().clone();
        alias.kind = crate::types::TypeKind::Alias;
        alias.id = TypeId(99001);
        alias.name = module.intern_string("Alias");
        alias.alias_target = Some(TypeRef::Concrete(head));
        alias.protocols.clear();
        let receiver = TypeRef::Concrete(alias.id);
        module.types.push(alias);
        let selector = module.strings.lookup("dyn:application.Mark.mark").unwrap();
        let collision = (0..10000)
            .map(|id| module.intern_string(&format!("dyn:foreign{id}.Mark.mark")))
            .find(|id| slot(head, *id, 0) == slot(head, selector, 0))
            .unwrap();
        let missing = module.intern_string("dyn:application.Mark.absent");
        let mark = TypeRef::instantiated(named(&module, "Mark"), [TypeRef::Concrete(TypeId::INT)]);
        let image = Arc::new(module);
        let mut cache = BoundCache::default();
        let ordinary = key(head.0, selector.0, 0);
        for _ in 0..2 {
            let target = cache
                .resolve(&image, &receiver, selector, 0, Some(&mark), &[])
                .unwrap();
            assert!(target.is_some());
            assert_eq!(
                target,
                image
                    .try_applied_bound_method(&receiver, selector, 0, Some(&mark), &[])
                    .unwrap()
            );
            assert_eq!(cache.lookup(&image, ordinary), None);
            for wrong in [collision, missing] {
                let call = cache.resolve(&image, &receiver, wrong, 0, Some(&mark), &[]);
                assert!(call.is_err());
                assert_eq!(
                    call,
                    image.try_applied_bound_method(&receiver, wrong, 0, Some(&mark), &[])
                );
            }
        }
        // Two heads per lookup. Only the base declaration on the second valid call hits.
        assert_eq!((cache.owner_scans, cache.owner_hits), (11, 1));
        assert_eq!(cache.members.len(), SLOTS);
        let other = Arc::new((*image).clone());
        cache.record(&other, ordinary, FunctionId(44));
        assert!(cache.members.is_empty());
        assert!(
            cache
                .resolve(&image, &receiver, selector, 0, Some(&mark), &[])
                .unwrap()
                .is_some()
        );
        assert_eq!(cache.lookup(&other, ordinary), None);
        assert_eq!(cache.lookup(&image, ordinary), None);
    }
}

mod instances {
    use super::*;
    use crate::module::{FunctionDescriptor, ParamDescriptor};

    fn add(m: &mut VbcModule, owner: &str, name: &str, arity: u8) -> FunctionId {
        let mut f = FunctionDescriptor::new(m.intern_string(name));
        f.origin_module = Some(m.intern_string(owner));
        f.id = FunctionId(m.functions.len() as u32);
        f.has_source_body = true;
        for i in 0..=arity {
            f.params.push(ParamDescriptor {
                name: m.intern_string(if i == 0 { "self" } else { "value" }),
                type_ref: TypeRef::Concrete(TypeId::INT),
                ..Default::default()
            });
        }
        f.bytecode_offset = m.bytecode.len() as u32;
        crate::bytecode::encode_instruction(&crate::Instruction::RetV, &mut m.bytecode);
        f.bytecode_length = m.bytecode.len() as u32 - f.bytecode_offset;
        m.add_function(f)
    }

    #[test]
    fn exact_origin_and_arity_survive_positive_and_negative_hits() {
        let mut m = VbcModule::new("library".into());
        let first = add(&mut m, "a", "X.n", 0);
        let second = add(&mut m, "a", "X.n", 1);
        let third = add(&mut m, "b", "X.n", 1);
        let a = m.intern_string("a.X.n");
        let b = m.intern_string("b.X.n");
        let absent = m.intern_string("other.X.n");
        let mut m = Arc::new(m);
        let mut cache = BoundCache::default();
        for (selector, arity, expected) in [
            (a, 0, Some(first)),
            (a, 1, Some(second)),
            (b, 0, None),
            (b, 1, Some(third)),
            (absent, 1, None),
        ] {
            for _ in 0..2 {
                assert_eq!(
                    cache.declared_instance(&m, selector, arity).map(|r| r.0),
                    expected
                );
            }
        }
        let added = add(Arc::make_mut(&mut m), "other", "X.n", 1);
        assert_eq!(cache.declared_instance(&m, absent, 1).unwrap().0, added);
        // A full spelling competing with the exact originating module makes
        // the old answer ambiguous. Do not resurrect it on a second lookup.
        add(Arc::make_mut(&mut m), "other", "other.X.n", 1);
        for _ in 0..2 {
            assert!(cache.declared_instance(&m, absent, 1).is_none());
        }
        assert_eq!(cache.instances.iter().flatten().count(), 1);
    }

    #[test]
    fn colliding_selectors_never_inherit_a_foreign_declaration() {
        let mut m = VbcModule::new("library".into());
        let mut keys = List::new();
        for i in 0..=SLOTS {
            let spelling = format!("X.m{i}");
            let id = add(&mut m, "library", &spelling, 0);
            keys.push((m.intern_string(&spelling), id));
        }
        let m = Arc::new(m);
        let mut cache = BoundCache::default();
        for &(selector, id) in keys.iter().chain(keys.iter().rev()) {
            assert_eq!(cache.declared_instance(&m, selector, 0).unwrap().0, id);
        }
        assert_eq!(cache.instances.len(), SLOTS);
    }
}

#[path = "method_prefix.rs"]
mod method_prefix;

#[test]
fn name_answers_keep_missing_qualified_and_static_queries_separate_across_images() {
    use crate::module::FunctionDescriptor;
    use crate::types::TypeDescriptor;

    let mut image = VbcModule::new("names".into());
    let selector = image.intern_string("Other.answer");
    let mut ty = TypeDescriptor::default();
    ty.id = TypeId(TypeId::FIRST_USER);
    ty.name = image.intern_string("Actual");
    let owner = Some(ty.id);
    image.add_type(ty);
    let mut function = FunctionDescriptor::new(image.intern_string("ns.Actual.answer"));
    function.bytecode_length = 1;
    let first = image.add_function(function);
    let mut image = Arc::new(image);
    let mut cache = BoundCache::default();
    for _ in 0..3 {
        assert_eq!(cache.named_function(&image, owner, selector), Some(first));
        assert_eq!(cache.named_function(&image, None, selector), None);
    }

    // Both answers reverse even though the selector and type IDs are unchanged.
    let changed = Arc::make_mut(&mut image);
    changed.functions[first.0 as usize].name = selector;
    for _ in 0..3 {
        assert_eq!(cache.named_function(&image, None, selector), Some(first));
        assert_eq!(cache.named_function(&image, owner, selector), None);
    }
}

#[test]
fn colliding_selectors_do_not_reuse_a_miss_or_a_different_body() {
    let mut image = VbcModule::new("collision".into());
    let first = image.intern_string("found");
    let index = slot(TypeId(0), first, 0);
    let missing = (0..4096)
        .map(|i| image.intern_string(&format!("other_{i}")))
        .find(|id| slot(TypeId(0), *id, 0) == index)
        .expect("exercise a slot collision");
    let mut function = crate::module::FunctionDescriptor::new(first);
    function.bytecode_length = 1;
    let answer = image.add_function(function);
    let image = Arc::new(image);
    let mut cache = BoundCache::default();
    for _ in 0..3 {
        assert_eq!(cache.named_function(&image, None, first), Some(answer));
        assert_eq!(cache.named_function(&image, None, missing), None);
    }
    if std::env::var_os("VERUM_NO_FN_INDEX").is_some() {
        assert!(cache.names.is_empty());
    } else {
        assert_eq!(cache.names.len(), SLOTS);
    }
}
