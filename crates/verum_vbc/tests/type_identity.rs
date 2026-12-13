#![cfg(feature = "codegen")]
use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::{codegen::VbcCodegen, interpreter::Interpreter, type_identity::TypeIdentities};

#[test]
fn unchecked_type_queries_execute_locally_but_cannot_be_published() {
    // The full checked round trip lives with the cross-crate tests so this
    // crate does not need a reverse dependency on its own type checker.
    let source = include_str!("fixtures/generic_type_identity.vr");
    let ast = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    let error = verum_vbc::serialize::serialize_module(&module).unwrap_err();
    assert!(error.to_string().contains("pure write evidence"), "{error}");
    let probe = module.find_function_by_name("probe").unwrap();
    let result = Interpreter::new(Arc::new(module)).execute_function(probe).unwrap();
    assert_eq!(result.try_as_i64(), Some(73));
}

#[test]
fn unknown_vbc_operation_cannot_return_a_placeholder_identity() {
    let source = "fn probe() -> UInt64 { @vbc(NO_SUCH_TYPE_QUERY, Int) }";
    let ast = Parser::new(source).parse_module().unwrap();
    let error = VbcCodegen::new().compile_module(&ast).unwrap_err();
    assert!(error.to_string().contains("NO_SUCH_TYPE_QUERY"), "{error}");
}

#[test]
fn erased_refinements_and_callable_contracts_cannot_become_identities() {
    for argument in ["Positive", "[Positive; 2]", "fn(Int) -> Int"] {
        let source = format!("type Positive is Int {{ it > 0 }};
            meta fn identity<T>() -> UInt64 {{ @intrinsic(\"type_id\", T) }}
            fn probe() -> UInt64 {{ identity<{argument}>() }}");
        let ast = Parser::new(&source).parse_module().unwrap();
        if let Ok(module) = VbcCodegen::new().compile_module(&ast) {
            let probe = module.find_function_by_name("probe").unwrap();
            let mut vm = Interpreter::new(Arc::new(module));
            assert!(vm.execute_function(probe).is_err(), "erased semantic witness: {argument}");
        }
    }
}

#[test]
fn compact_identity_collision_is_refused_without_replacing_evidence() {
    let mut identities = TypeIdentities::default();
    assert_eq!(identities.observe(42, b"first").unwrap(), 42);
    assert!(
        identities
            .observe(42, b"second")
            .unwrap_err()
            .contains("collision")
    );
    assert_eq!(identities.observe(42, b"first").unwrap(), 42);
    assert_eq!(identities.observe(43, b"second").unwrap(), 43);
}

#[test]
fn well_known_generic_records_require_their_declaration_and_arguments() {
    use verum_vbc::{VbcModule, types::{TypeDescriptor, TypeId, TypeKind, TypeParamDescriptor, TypeRef}};
    let mut module = VbcModule::new("program".into());
    let applied = |element| TypeRef::Instantiated { base: TypeId::LIST, args: vec![TypeRef::Concrete(element)] };
    assert!(module.type_identity(&applied(TypeId::INT)).is_err());
    assert!(module.type_identity(&TypeRef::Concrete(TypeId::LIST)).is_err());
    module.types.push(TypeDescriptor { id: TypeId::LIST, kind: TypeKind::Record,
        type_params: smallvec::smallvec![TypeParamDescriptor::default()], ..Default::default() });
    assert_ne!(module.type_identity(&applied(TypeId::INT)).unwrap(), module.type_identity(&applied(TypeId::BOOL)).unwrap());
    assert!(module.type_identity(&TypeRef::Concrete(TypeId::LIST)).is_err());
}

#[test]
fn heap_callables_retain_the_declared_signature_without_publishing_a_reflection_id() {
    use verum_vbc::{VbcModule, types::{ContextRef, TypeId, TypeParamId, TypeRef}};
    let mut module = VbcModule::new("heap_contract".into());
    let logger = module.intern_string("Logger");
    module.context_names.push(logger);
    let int = TypeRef::Concrete(TypeId::INT);
    let boolean = TypeRef::Concrete(TypeId::BOOL);
    let signature = |is_async, params, result, contexts| TypeRef::Function {
        is_async, params, return_type: verum_common::Heap::new(result), contexts,
    };
    let plain = signature(false, vec![int.clone()], int.clone(), Default::default());
    let tag = module.heap_element_identity(&plain).unwrap();
    assert_eq!(tag, module.heap_element_identity(&plain).unwrap());
    assert!(module.type_identity(&plain).is_err());
    for other in [
        signature(false, vec![], int.clone(), Default::default()),
        signature(false, vec![boolean.clone()], int.clone(), Default::default()),
        signature(false, vec![int.clone()], boolean, Default::default()),
        signature(true, vec![int.clone()], int.clone(), Default::default()),
        signature(false, vec![int.clone()], int.clone(), [ContextRef(0)].as_slice().into()),
    ] {
        assert_ne!(module.heap_element_identity(&other).unwrap(), tag);
    }
    let missing_context = signature(false, vec![], int.clone(), [ContextRef(1)].as_slice().into());
    assert!(module.heap_element_identity(&missing_context).is_err());
    let generic = TypeRef::Generic(TypeParamId(0));
    let mut quantified = TypeRef::Rank2Function {
        type_param_count: 1,
        is_async: false,
        params: vec![generic.clone()],
        return_type: verum_common::Heap::new(generic.clone()),
        contexts: Default::default(),
    };
    assert_ne!(module.heap_element_identity(&quantified).unwrap(), tag);
    assert!(module.type_identity(&quantified).is_err());
    let TypeRef::Rank2Function { type_param_count, .. } = &mut quantified else { unreachable!() };
    *type_param_count = 0;
    assert!(module.heap_element_identity(&quantified).is_err());
    let unresolved = signature(false, vec![generic], int.clone(), Default::default());
    assert!(module.heap_element_identity(&unresolved).is_err());
    let mut nested = plain;
    for _ in 0..80 {
        nested = signature(false, vec![], nested, Default::default());
    }
    assert!(module.heap_element_identity(&nested).unwrap_err().contains("resource limit"));
}

#[test]
fn incomplete_and_excessively_nested_identity_never_becomes_a_number() {
    use verum_vbc::{
        VbcModule,
        types::{TypeId, TypeParamId, TypeRef},
    };
    let module = VbcModule::new("test".into());
    let mut identities = TypeIdentities::default();
    for ty in [
        TypeRef::Generic(TypeParamId(0)),
        TypeRef::Concrete(TypeId(99)),
        TypeRef::Concrete(TypeId::PTR),
        TypeRef::Concrete(TypeId(10000)),
        TypeRef::Instantiated {
            base: TypeId::UNIT,
            args: [TypeRef::Concrete(TypeId::BOOL)].into(),
        },
        TypeRef::ConstValue(42),
    ] {
        assert!(identities.query(&module, &ty).is_err(), "{ty:?}");
    }
    // Ordinary worker stack, including the rejected input and its destruction.
    std::thread::spawn(move || {
        let mut ty = TypeRef::Concrete(TypeId::INT);
        for _ in 0..32 {
            ty = TypeRef::Slice(verum_common::Heap::new(ty));
        }
        assert!(identities.query(&module, &ty).is_ok());
        for _ in 0..96 {
            ty = TypeRef::Slice(verum_common::Heap::new(ty));
        }
        assert!(
            identities
                .query(&module, &ty)
                .unwrap_err()
                .contains("resource limit")
        );
    })
    .join()
    .unwrap();
}

#[test]
fn nominal_spelling_does_not_replace_identity_and_alias_cycles_refuse() {
    use verum_vbc::{
        VbcModule,
        types::{TypeDescriptor, TypeId, TypeKind, TypeRef},
    };
    let mut module = VbcModule::new("program".into());
    let name = module.strings.intern("Byte");
    for id in [TypeId(1000), TypeId(1001)] {
        module.types.push(TypeDescriptor {
            id,
            name,
            kind: TypeKind::Record,
            ..Default::default()
        });
    }
    let first = module
        .type_identity(&TypeRef::Concrete(TypeId(1000)))
        .unwrap();
    assert_ne!(
        first,
        module
            .type_identity(&TypeRef::Concrete(TypeId(1001)))
            .unwrap()
    );
    assert_ne!(
        first,
        module
            .type_identity(&TypeRef::Concrete(TypeId::U8))
            .unwrap()
    );
    for (id, target) in [(TypeId(1002), TypeId(1003)), (TypeId(1003), TypeId(1002))] {
        module.types.push(TypeDescriptor {
            id,
            name,
            kind: TypeKind::Alias,
            alias_target: Some(TypeRef::Concrete(target)),
            ..Default::default()
        });
    }
    assert!(module
        .heap_element_matches(&TypeRef::Concrete(TypeId(1000)), &TypeRef::Concrete(TypeId(1002)))
        .unwrap_err().to_string().contains("resource limit"));
    assert!(
        module
            .type_identity(&TypeRef::Concrete(TypeId(1002)))
            .unwrap_err()
            .contains("resource limit")
    );
}

#[test]
fn heap_aliases_match_only_their_complete_declared_payload() {
    use verum_vbc::types::{TypeId, TypeRef};
    let ast = Parser::new(
        r#"
        type Tag<T> is { value: T };
        type Other<T> is { value: T };
        type Alias<T> is Tag<T>;
        type Slot<T> is { item: T };
        fn issued(item: Slot<Tag<Int>>) {}
        fn alias(item: Slot<Alias<Int>>) {}
        fn wrong_argument(item: Slot<Alias<Bool>>) {}
        fn wrong_owner(item: Slot<Other<Int>>) {}
        "#,
    ).parse_module().unwrap();
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
    let decoded = verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap();
    for image in [&module, &decoded] {
        let parameter = |name| {
            let id = image.find_function_by_name(name).unwrap();
            image.get_function(id).unwrap().semantic_parameter_types().unwrap()[0].clone().unwrap()
        };
        let issued = parameter("issued");
        let alias = parameter("alias");
        assert_ne!(issued, alias);
        assert!(image.heap_element_matches(&issued, &alias).unwrap());
        assert!(image.heap_element_matches(&alias, &issued).unwrap());
        assert_eq!(image.heap_element_identity(&alias).unwrap(), image.heap_element_identity(&issued).unwrap());
        for other in [parameter("wrong_argument"), parameter("wrong_owner")] {
            assert!(!image.heap_element_matches(&alias, &other).unwrap());
        }
        let missing = TypeRef::Concrete(TypeId(8_000_000));
        assert!(image.heap_element_matches(&issued, &missing).is_err());
    }
}
