//! T1602: declaration signatures precede ABI erasure and authorize no cleanup.
#![cfg(feature = "codegen")]
use verum_common::List;
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module,
    module::{FunctionDescriptor, FunctionId, VbcModule},
    serialize::serialize_module,
    types::{CbgrTier, Mutability, TypeId, TypeParamId, TypeRef as T},
};
fn compile(source: &str) -> VbcModule {
    VbcCodegen::new()
        .compile_module(&Parser::new(source).parse_module().unwrap())
        .unwrap()
}

#[test]
fn mounted_alias_chains_call_their_own_static_method_and_preserve_its_borrow() {
    use std::sync::Arc;
    use verum_ast::FileId;
    use verum_fast_parser::FastParser;
    use verum_vbc::interpreter::Interpreter;

    let parser = FastParser::new();
    let sources = [
        "module store; public type Entry is { value: Int };
         public type Parcel<T> is { value: T };
         implement<T> Parcel<T> { public fn wrap(value: T) -> Self { Self { value: value } } }
         implement Entry { public fn increment(n: &mut Int, by: Int = 3) -> Entry {
             *n = *n + by; Entry { value: *n }
         } }",
        "module surface; mount store.Entry; public type Ticket is Entry;
         public type Pass is Ticket; mount store.Parcel; public type Counter is Parcel<Int>;",
        "module other; public type Entry is { value: Int };
         implement Entry { public fn increment(n: Int, by: Int) -> Entry { Entry { value: 99 } } }",
        "module app; mount surface.{Pass, Counter}; fn run() -> Int {
             let mut number = 4;
             let receipt = Pass.increment(&mut number);
             Counter.wrap(number * 10 + receipt.value).value
         }",
    ];
    let modules: List<_> = sources.iter().enumerate().map(|(index, source)|
        parser.parse_module_str(source, FileId::new(index as u32 + 1)).unwrap()
    ).collect();
    for order in [[0, 1, 2, 3], [2, 0, 1, 3]] {
        let units: List<_> = order.iter().map(|index| &modules[*index]).collect();
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new("app"));
        codegen.initialize();
        codegen.collect_unit_declarations(&units).unwrap();
        codegen.resolve_pending_imports();
        codegen.compile_unit_items(&units, ItemFailurePolicy::Strict).unwrap();
        let module = codegen.finalize_module().unwrap();
        for image in [roundtrip(&module), module] {
            let entry = image.find_function_by_name("app.run").unwrap();
            let mut vm = Interpreter::try_new_validated(Arc::new(image)).unwrap();
            assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(77));
        }
    }
}
fn declaration_interface(source: &str) -> VbcModule {
    let ast = Parser::new(source).parse_module().unwrap();
    VbcCodegen::new().collect_declaration_interface(&[&ast]).unwrap()
}
fn assert_invalid_count(source: &str) {
    let ast = Parser::new(source).parse_module().unwrap();
    for error in [
        VbcCodegen::new().collect_declaration_interface(&[&ast]).unwrap_err(),
        VbcCodegen::new().compile_module(&ast).unwrap_err(),
    ] {
        assert!(error.to_string().contains("fixed array count requires an integer value parameter"), "{error}");
        let span = error.span.expect("source span of the invalid count");
        assert_eq!(&source[span.start as usize..span.end as usize], "N");
    }
}
fn open_array() -> T {
    T::instantiated(TypeId::ARRAY, [T::Concrete(TypeId::INT), T::Generic(TypeParamId(0))])
}
fn roundtrip(m: &VbcModule) -> VbcModule {
    deserialize_module(&serialize_module(m).unwrap()).unwrap()
}
fn function<'a>(m: &'a VbcModule, name: &str) -> &'a FunctionDescriptor {
    m.functions
        .iter()
        .find(|f| m.get_string(f.name) == Some(name))
        .unwrap_or_else(|| panic!("{name}"))
}
fn nominal(m: &VbcModule, name: &str) -> TypeId {
    m.types
        .iter()
        .find(|t| m.get_string(t.name) == Some(name))
        .unwrap()
        .id
}
fn reference(inner: T, tier: CbgrTier, mutable: bool) -> T {
    T::Reference {
        inner: Box::new(inner),
        tier,
        mutability: if mutable {
            Mutability::Mutable
        } else {
            Mutability::Immutable
        },
    }
}

#[test]
fn source_managed_checked_and_unsafe_record_borrows_are_not_the_abi_carriers() {
    let m = compile(
        "type Token is { value: Int }; fn receive(a: Token, b: &Token, c: &checked mut Token, d: &unsafe Token) -> Int { 7 }",
    );
    for m in [m.clone(), roundtrip(&m)] {
        let f = function(&m, "receive");
        let token = T::Concrete(nominal(&m, "Token"));
        assert_eq!(
            f.semantic_parameter_types().unwrap(),
            &[
                Some(token.clone()),
                Some(reference(token.clone(), CbgrTier::Tier0, false)),
                Some(reference(token.clone(), CbgrTier::Tier1, true)),
                Some(reference(token.clone(), CbgrTier::Tier2, false))
            ]
        );
        assert_eq!(
            f.params[1].type_ref, token,
            "managed record ABI remains erased"
        );
        assert_eq!(
            f.params[3].type_ref,
            T::Concrete(TypeId::PTR),
            "unsafe ABI remains a word"
        );
    }
}

#[test]
fn fixed_array_formals_distinguish_closed_extents_from_count_parameters() {
    let module = compile("fn consume(a: [Int; 0], b: [Int; 1 + 2]) -> [Int; 3] { b }");
    for m in [&module, &roundtrip(&module)] {
        let fixed = function(m, "consume");
        let array = |length| T::Array { element: Box::new(T::Concrete(TypeId::INT)), length };
        assert_eq!(fixed.semantic_parameter_types().unwrap(), &[Some(array(0)), Some(array(3))]);
        assert_eq!(fixed.semantic_return, Some(array(3)));
    }
    let source = "fn identity<N: meta Int>(a: [Int; N]) -> [Int; N] { a }";
    let declaration = declaration_interface(source);
    for m in [&declaration, &roundtrip(&declaration)] {
        let f = function(m, "identity");
        assert_eq!(f.semantic_parameter_types().unwrap(), &[Some(open_array())]);
        assert_eq!(f.semantic_return, Some(open_array()));
    }
    assert_invalid_count(&source.replace("N: meta Int", "N"));
}

#[test]
fn count_parameters_do_not_shift_following_formals() {
    let source = "fn inspect<N: meta Int>(a: fn<R>(R) -> R, b: [Int; N], c: *const Int, d: &Int) -> Int { 7 } fn empty() -> Int { 0 }";
    let m = declaration_interface(source);
    let expected = [
        Some(T::Rank2Function {
            is_async: false,
            type_param_count: 1,
            params: vec![T::Generic(TypeParamId(0))],
            return_type: Box::new(T::Generic(TypeParamId(0))),
            contexts: Default::default(),
        }),
        Some(open_array()),
        Some(reference(T::Concrete(TypeId::INT), CbgrTier::Tier2, false)),
        Some(reference(T::Concrete(TypeId::INT), CbgrTier::Tier0, false)),
    ];
    for m in [m.clone(), roundtrip(&m)] {
        assert_eq!(
            function(&m, "inspect").semantic_parameter_types(),
            Some(expected.as_slice())
        );
        assert_eq!(
            function(&m, "empty").semantic_parameter_types(),
            Some([].as_slice())
        );
    }
    assert_invalid_count(&source.replace("N: meta Int", "N"));
    let complete = compile("fn raw(c: *const Int, d: &Int) -> Int { 7 }");
    for m in [&complete, &roundtrip(&complete)] {
        assert_eq!(function(m, "raw").semantic_parameter_types(), Some(expected[2..].as_ref()));
    }
}

#[test]
fn exact_method_shadow_ids_and_self_owner_survive_wire() {
    let m = compile(
        "type Container<Item> is { value: Item }; implement<Item> Container<Item> { fn take<Item>(&checked mut self, value: &Item) -> Int { 1 } }",
    );
    for m in [m.clone(), roundtrip(&m)] {
        let f = function(&m, "Container.take");
        assert_eq!(
            f.semantic_parameter_types().unwrap(),
            &[
                Some(reference(
                    T::Instantiated {
                        base: nominal(&m, "Container"),
                        args: vec![T::Generic(TypeParamId(0))]
                    },
                    CbgrTier::Tier1,
                    true
                )),
                Some(reference(
                    T::Generic(TypeParamId(0x8000)),
                    CbgrTier::Tier0,
                    false
                )),
            ]
        );
    }
}

#[test]
fn inline_source_siblings_and_overloads_own_their_formal_lists_in_both_orders() {
    let a = "module alpha { public type Token is { value: Int }; public fn same(value: &Token) -> Int { 1 } public fn same(a: Int, b: Int) -> Int { 2 } }";
    let b = "module beta { public type Token is { text: Text }; public fn same(value: &Token) -> Int { 3 } }";
    for source in [format!("{a} {b}"), format!("{b} {a}")] {
        let m = roundtrip(&compile(&source));
        for owner in ["alpha", "beta"] {
            let f = m
                .functions
                .iter()
                .find(|f| {
                    m.get_string(f.name) == Some(&format!("{owner}.same")) && f.params.len() == 1
                })
                .unwrap();
            let ty = m
                .types
                .iter()
                .find(|t| {
                    t.origin_module.and_then(|id| m.get_string(id)) == Some(owner)
                        && m.get_string(t.name) == Some("Token")
                })
                .unwrap();
            assert_eq!(
                f.semantic_parameter_types().unwrap(),
                &[Some(reference(T::Concrete(ty.id), CbgrTier::Tier0, false))]
            );
        }
    }
}

#[test]
fn source_context_formals_reset_with_function_identity() {
    let mut cg = VbcCodegen::new();
    let m = cg
        .compile_module(
            &Parser::new("fn first(value: &Int) -> Int { 1 }")
                .parse_module()
                .unwrap(),
        )
        .unwrap();
    assert!(function(&m, "first").semantic_params.is_some());
    let id = cg.ctx_mut().functions["first"].id;
    assert!(cg.ctx_mut().semantic_fn_params.contains_key(&id));
    cg.ctx_mut().reset();
    assert!(cg.ctx_mut().semantic_fn_params.is_empty());
}

#[test]
fn archive_remap_preserves_semantic_owner_and_unknown_legacy_even_with_id_collisions() {
    let alpha = roundtrip(&compile(
        "module alpha; type Token is { value: Int }; fn receive(value: &Token) -> Int { 1 }",
    ));
    let beta = roundtrip(&compile(
        "module beta; type Token is { text: Text }; fn receive(value: &checked mut Token) -> Int { 2 }",
    ));
    assert_eq!(nominal(&alpha, "Token"), nominal(&beta, "Token"));
    for reverse in [false, true] {
        let mut cg = VbcCodegen::with_config(CodegenConfig::new("consumer"));
        let sources = if reverse {
            [&beta, &alpha]
        } else {
            [&alpha, &beta]
        };
        for (index, source) in sources.into_iter().enumerate() {
            cg.import_archive_module_types(source);
            let f = source
                .functions
                .iter()
                .find(|f| f.params.len() == 1 && f.semantic_params.is_some())
                .unwrap();
            let remap = [(f.id.0, FunctionId(1000 + index as u32))]
                .into_iter()
                .collect();
            cg.merge_archive_function_bodies(source, &remap);
            let slots = cg.ctx_mut().semantic_fn_params[&FunctionId(1000 + index as u32)].clone();
            let inner = match slots[0].as_ref().unwrap() {
                T::Reference { inner, .. } => inner.as_ref().clone(),
                _ => panic!(),
            };
            assert_ne!(inner, T::Concrete(TypeId::PTR));
            // Re-import is idempotent and source-owned, not a second local remap.
            cg.merge_archive_function_bodies(source, &remap);
            assert_eq!(
                cg.ctx_mut().semantic_fn_params[&FunctionId(1000 + index as u32)],
                slots
            );
        }
        let local = cg.finalize_module_from_state().unwrap();
        let a = function(&local, "alpha.receive")
            .semantic_parameter_types()
            .unwrap();
        let b = function(&local, "beta.receive")
            .semantic_parameter_types()
            .unwrap();
        assert_ne!(a, b);
        let mut legacy = alpha.clone();
        let f = legacy
            .functions
            .iter_mut()
            .find(|f| f.semantic_params.is_some())
            .unwrap();
        let id = f.id;
        f.semantic_params = None;
        let remap = [(id.0, FunctionId(1000))].into_iter().collect();
        cg.merge_archive_function_bodies(&legacy, &remap);
        assert!(
            !cg.ctx_mut()
                .semantic_fn_params
                .contains_key(&FunctionId(1000)),
            "absence never recovers from ABI or stale cache"
        );
    }
}

#[test]
fn wrong_arity_is_not_a_semantic_signature() {
    let mut m = compile("fn receive(value: &Int) -> Int { 1 }");
    let id = function(&m, "receive").id;
    m.functions[id.0 as usize].semantic_params = Some(List::new());
    assert!(
        m.functions[id.0 as usize]
            .semantic_parameter_types()
            .is_none()
    );
    assert!(serialize_module(&m).is_err());
}

#[test]
fn bootstrap_collects_nominal_dependencies_erased_from_the_abi_parameter() {
    let ast = Parser::new(
        "module alpha; type Token is { value: Int }; fn receive(p: &unsafe Token) -> Int { 1 }",
    )
    .parse_module()
    .unwrap();
    let mut producer = VbcCodegen::with_config(CodegenConfig::new("alpha"));
    let m = roundtrip(&producer.compile_module(&ast).unwrap());
    let registry = producer.export_functions();
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("consumer"));
    cg.import_functions(&registry);
    let consumer = Parser::new("mount alpha.receive; fn local() -> Int { 0 }")
        .parse_module()
        .unwrap();
    assert_eq!(
        cg.import_bootstrap_nominal_dependencies(&[&consumer], &[&m])
            .unwrap(),
        1
    );
    let id = cg.ctx_mut().functions["alpha.receive"].id;
    let actual = cg.ctx_mut().semantic_fn_params[&id].clone();
    cg.collect_unit_declarations(&[&consumer]).unwrap();
    let result = cg.compile_function_bodies(&consumer).unwrap();
    assert_eq!(
        actual.as_slice(),
        &[Some(reference(
            T::Concrete(nominal(&result, "Token")),
            CbgrTier::Tier2,
            false
        ))]
    );
}

#[test]
fn missing_archive_type_map_never_retains_a_foreign_numeric_identity() {
    let source = roundtrip(&compile(
        "type Token is { value: Int }; fn receive(p: &Token) -> Int { 1 }",
    ));
    let f = function(&source, "receive");
    let mut cg = VbcCodegen::new();
    // Occupy the same numeric type ID with an unrelated source declaration.
    cg.collect_unit_declarations(&[&Parser::new("type Stranger is { text: Text };")
        .parse_module()
        .unwrap()])
        .unwrap();
    let remap = [(f.id.0, FunctionId(7000))].into_iter().collect();
    assert_eq!(cg.merge_archive_function_bodies(&source, &remap), 0);
    assert_eq!(
        cg.ctx_mut().semantic_fn_params[&FunctionId(7000)].as_slice(),
        &[None]
    );
    let error = cg.finalize_module_from_state().unwrap_err().to_string();
    assert!(error.contains("Token") && error.contains("Stranger"), "{error}");
    assert!(!cg.ctx_mut().archive_fn_param_types.contains_key(&7000));
}

#[test]
fn same_leaf_in_another_owner_cannot_authorize_an_archive_body() {
    let alpha = roundtrip(&compile(
        "module alpha; type Token is { value: Int }; fn receive(value: &Token) -> Int { 1 }",
    ));
    let beta = roundtrip(&compile(
        "module beta; type Token is { text: Text }; fn receive(value: &Token) -> Int { 2 }",
    ));
    assert_eq!(nominal(&alpha, "Token"), nominal(&beta, "Token"));
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("consumer"));
    cg.import_archive_module_types(&alpha);
    cg.check_source_declaration_error().unwrap();
    let f = beta.functions.iter().find(|f| f.params.len() == 1).unwrap();
    let local = FunctionId(7001);
    let remap = [(f.id.0, local)].into_iter().collect();
    // Deliberately omit beta's type import. The leaf and number match alpha.
    assert_eq!(cg.merge_archive_function_bodies(&beta, &remap), 0);
    let error = cg.check_source_declaration_error().unwrap_err().to_string();
    assert!(error.contains("beta.Token") && error.contains("aliases"), "{error}");
    assert!(!cg.ctx_mut().archive_fn_param_types.contains_key(&local.0));
    assert_eq!(cg.function_count(), 0);
}

#[test]
fn a_failed_import_stops_later_body_merges_before_any_type_id_is_used() {
    let first = compile("module alpha; type Token is { value: Int };");
    let conflict = compile("module alpha; type Token is { text: Text };");
    let next = compile("module beta; type Packet is { n: Int }; fn read(p: &Packet) -> Int { 3 }");
    let mut cg = VbcCodegen::new();
    cg.import_archive_module_types(&first);
    cg.check_source_declaration_error().unwrap();
    cg.import_archive_module_types(&conflict);
    let original = cg.check_source_declaration_error().unwrap_err().to_string();
    assert!(original.contains("alpha.Token"), "{original}");
    let f = next.functions.iter().find(|f| f.params.len() == 1).unwrap();
    let local = FunctionId(7002);
    let remap = [(f.id.0, local)].into_iter().collect();
    cg.import_archive_module_types(&next);
    assert_eq!(cg.merge_archive_function_bodies(&next, &remap), 0);
    assert!(!cg.ctx_mut().semantic_fn_params.contains_key(&local));
    assert!(!cg.ctx_mut().archive_fn_param_types.contains_key(&local.0));
    assert_eq!(cg.function_count(), 0);
    assert_eq!(cg.finalize_module_from_state().unwrap_err().to_string(), original);
}

#[test]
fn actual_monomorphization_substitutes_exact_method_shadow_ids() {
    use verum_vbc::mono::{InstantiationGraph, SourceLocation, monomorphize_minimal};
    let mut m = compile(
        "type Container<Item> is { value: Item }; implement<Item> Container<Item> { fn take<Item>(&self, value: &Item) -> &Item { value } }",
    );
    for f in &mut m.functions {
        f.is_generic = !f.type_params.is_empty();
    }
    let id = function(&m, "Container.take").id;
    let mut graph = InstantiationGraph::new();
    graph.record_instantiation(
        id,
        vec![T::Concrete(TypeId::INT), T::Concrete(TypeId::BOOL)],
        SourceLocation::default(),
    );
    let result = monomorphize_minimal(m, &graph).unwrap();
    assert_eq!(result.metrics.new_specializations, 1);
    let m = roundtrip(&result.module);
    let specialized = m
        .functions
        .iter()
        .find(|f| {
            f.type_params.is_empty() && f.semantic_params.as_ref().is_some_and(|p| p.len() == 2)
        })
        .unwrap();
    assert_eq!(
        specialized.semantic_parameter_types().unwrap()[1],
        Some(reference(T::Concrete(TypeId::BOOL), CbgrTier::Tier0, false))
    );
    assert_eq!(specialized.semantic_return, specialized.semantic_parameter_types().unwrap()[1]);
    let Some(T::Reference { inner, .. }) = &specialized.semantic_parameter_types().unwrap()[0]
    else {
        panic!()
    };
    assert_eq!(
        inner.as_ref(),
        &T::Instantiated {
            base: nominal(&m, "Container"),
            args: vec![T::Concrete(TypeId::INT)]
        }
    );
}

#[test]
fn linker_remaps_semantic_types_with_their_function_and_type_owners() {
    use verum_vbc::linker::VbcLinker;
    let mut linker = VbcLinker::new("aarch64-apple-darwin");
    for owner in ["alpha", "beta"] {
        let field = if owner == "alpha" { "Int" } else { "Text" };
        let source = format!(
            "module {owner}; type Token is {{ value: {field} }}; fn receive(p: &Token) -> &Token {{ p }}"
        );
        let m = VbcCodegen::with_config(CodegenConfig::new(owner))
            .compile_module(&Parser::new(&source).parse_module().unwrap())
            .unwrap();
        linker.add_user_module(roundtrip(&m)).unwrap();
    }
    let m = roundtrip(&linker.finalize());
    let alpha = function(&m, "alpha.receive")
        .semantic_parameter_types()
        .unwrap();
    let beta = function(&m, "beta.receive")
        .semantic_parameter_types()
        .unwrap();
    assert_ne!(alpha, beta, "same source IDs must separate after linking");
    for (owner, params) in [("alpha", alpha), ("beta", beta)] {
        assert_eq!(function(&m, &format!("{owner}.receive")).semantic_return, params[0]);
        let Some(T::Reference { inner, .. }) = &params[0] else {
            panic!()
        };
        let T::Concrete(id) = inner.as_ref() else {
            panic!()
        };
        let ty = m.types.iter().find(|ty| ty.id == *id).unwrap();
        assert_eq!(
            ty.fields[0].type_ref,
            T::Concrete(if owner == "alpha" {
                TypeId::INT
            } else {
                TypeId::TEXT
            })
        );
    }
}

#[test]
fn semantic_result_roundtrips_and_legacy_abi_cannot_replace_it() {
    let original = compile("fn borrow(value: &Int) -> &Int { value }");
    let source = function(&original, "borrow");
    let expected = Some(reference(T::Concrete(TypeId::INT), CbgrTier::Tier0, false));
    assert_eq!(source.semantic_return, expected);
    let loaded = roundtrip(&original);
    assert_eq!(function(&loaded, "borrow").semantic_return, expected);
    assert!(source.semantic_callable_signature().is_some());
    let mut legacy = original.clone();
    for descriptor in &mut legacy.functions { descriptor.semantic_return = None; }
    let legacy = roundtrip(&legacy);
    let legacy = function(&legacy, "borrow");
    assert!(legacy.semantic_return.is_none());
    assert!(legacy.semantic_callable_signature().is_none(), "ABI is not a source signature");

    let mut changed = source.clone();
    changed.semantic_return = Some(T::Concrete(TypeId::BOOL));
    assert!(!source.value_uses.as_ref().unwrap().matches_signature(&changed),
        "a changed declared result invalidates the producer seal");
}

#[test]
fn higher_kinded_application_is_not_recovered_as_its_bare_generic_head() {
    let ast = Parser::new("fn receive<F<_>>(value: F<Int>, callback: fn(&Int) -> Int) -> Int { 1 }")
        .parse_module().unwrap();
    let error = VbcCodegen::new().compile_module(&ast).expect_err("missing constructor representation is explicit");
    assert!(matches!(&error.kind, verum_vbc::codegen::CodegenErrorKind::InvalidSourceSignature(message)
        if message == "unresolved nominal type 'F' in declaration scope 'main'"), "{error}");
    assert!(error.span.is_some());
}

#[test]
fn formal_signature_change_invalidates_existing_value_use_observations() {
    let mut m = compile("fn relay(value: &Int) -> &Int { let result = value; result }");
    let id = function(&m, "relay").id;
    assert!(m.value_use_receipts(id).is_some());
    m.functions[id.0 as usize].semantic_params.as_mut().unwrap()[0] =
        Some(T::Concrete(TypeId::INT));
    assert!(
        m.value_use_receipts(id).is_none(),
        "unchanged ABI/body cannot reseal a different declaration"
    );
}

#[test]
fn an_unmounted_sibling_type_is_not_a_declaration_formal() {
    let sibling = "module alpha { public type Token is { value: Int }; }";
    let consumer = "module beta { public fn receive(value: &Token) -> Int { 1 } }";
    for source in [
        format!("{sibling} {consumer}"),
        format!("{consumer} {sibling}"),
    ] {
        let ast = Parser::new(&source).parse_module().unwrap();
        let error = VbcCodegen::new().compile_module(&ast).expect_err("foreign sibling is not mounted");
        assert!(matches!(&error.kind, verum_vbc::codegen::CodegenErrorKind::InvalidSourceSignature(message)
            if message == "unresolved nominal type 'Token' in declaration scope 'beta'"), "{error}");
        assert!(error.span.is_some());
    }
}

#[test]
fn concrete_impl_receiver_uses_its_source_arguments_in_both_producers() {
    let source = "type Container<T> is { value: T }; implement Container<Int> { fn read(&self, other: &Self) -> Int { 1 } } fn later(value: &Int) -> Int { 2 }";
    for policy in [
        None,
        Some(ItemFailurePolicy::Strict),
        Some(ItemFailurePolicy::StubAndContinue),
    ] {
        let ast = Parser::new(source).parse_module().unwrap();
        let mut cg = VbcCodegen::new();
        let m = if let Some(policy) = policy {
            cg.collect_unit_declarations(&[&ast]).unwrap();
            cg.compile_unit_items(&[&ast], policy).unwrap();
            cg.finalize_module_from_state().unwrap()
        } else {
            cg.compile_module(&ast).unwrap()
        };
        for m in [m.clone(), roundtrip(&m)] {
            let expected = reference(
                T::Instantiated {
                    base: nominal(&m, "Container"),
                    args: vec![T::Concrete(TypeId::INT)],
                },
                CbgrTier::Tier0,
                false,
            );
            assert_eq!(
                function(&m, "Container.read")
                    .semantic_parameter_types()
                    .unwrap(),
                &[Some(expected.clone()), Some(expected)],
                "receiver and regular Self share the exact declared impl target"
            );
            assert_eq!(
                function(&m, "later").semantic_parameter_types().unwrap(),
                &[Some(reference(
                    T::Concrete(TypeId::INT),
                    CbgrTier::Tier0,
                    false
                ))]
            );
        }
    }
}

#[test]
fn an_explicit_type_mount_and_qualified_path_preserve_the_named_owner() {
    let sibling = "module alpha { public type Token is { value: Int }; }";
    let consumer = "module beta { mount alpha.Token; public fn receive(a: &Token, b: &alpha.Token) -> Int { 1 } }";
    for source in [
        format!("{sibling} {consumer}"),
        format!("{consumer} {sibling}"),
    ] {
        let m = roundtrip(&compile(&source));
        let expected = Some(reference(
            T::Concrete(nominal(&m, "Token")),
            CbgrTier::Tier0,
            false,
        ));
        assert_eq!(
            function(&m, "beta.receive").semantic_parameter_types(),
            Some([expected.clone(), expected].as_slice())
        );
    }
}
