//! Lifted bodies retain declaration IDs and specialize along creation edges.
#![cfg(feature = "codegen")]
use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::{
    Instruction,
    bytecode::decode_instructions,
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module,
    interpreter::Interpreter,
    module::{FunctionDescriptor, VbcModule},
    mono::{InstantiationGraph, discover_call_instantiations, monomorphize_minimal},
    serialize::serialize_module,
    types::{TypeId, TypeParamId, TypeRef},
};

fn compile(source: &str, bootstrap: bool) -> VbcModule {
    let ast = Parser::new(source).parse_module().unwrap();
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("lexical"));
    let module = if bootstrap {
        codegen.collect_unit_declarations(&[&ast]).unwrap();
        codegen.compile_unit_items(&[&ast], ItemFailurePolicy::Strict).unwrap();
        codegen.finalize_module_from_state().unwrap()
    } else { codegen.compile_module(&ast).unwrap() };
    deserialize_module(&serialize_module(&module).unwrap()).unwrap()
}

fn body(module: &VbcModule, function: &FunctionDescriptor) -> Vec<Instruction> {
    decode_instructions(&module.bytecode[function.bytecode_offset as usize
        ..(function.bytecode_offset + function.bytecode_length) as usize]).unwrap()
}

fn specialize(module: VbcModule) -> VbcModule {
    let mut graph = InstantiationGraph::new();
    for function in &module.functions {
        discover_call_instantiations(&module, &body(&module, function),
                                     function.func_id_base, &mut graph).unwrap();
    }
    assert!(!graph.is_empty());
    let module = monomorphize_minimal(module, &graph).unwrap().module;
    deserialize_module(&serialize_module(&module).unwrap()).unwrap()
}

fn execute(module: VbcModule) -> i64 {
    let probe = module.find_function_by_name("lexical.probe").unwrap();
    Interpreter::new(Arc::new(module)).execute_function(probe).unwrap().as_i64()
}

#[test]
fn nested_creations_specialize_each_lexical_instantiation() {
    let source = "fn make<T>(value: T) -> fn() -> T { || { let inner = || value; inner() } } fn probe() -> Int { let first = make(17); let second = make(true); if second() { first() } else { 0 } }";
    for bootstrap in [false, true] {
        let module = specialize(compile(source, bootstrap));
        let mut creations = 0;
        for function in &module.functions {
            if !module.get_string(function.name).unwrap().contains("$mono$") { continue; }
            for instruction in body(&module, function) {
                if let Instruction::NewClosure { func_id, lexical_types, .. } = instruction {
                    creations += 1;
                    assert!(lexical_types.is_empty(), "specialized creation retained dynamic args");
                    let target = module.get_function(verum_vbc::module::FunctionId(func_id)).unwrap();
                    assert!(target.type_params.is_empty());
                    assert!(module.get_string(target.name).unwrap().contains("$mono$"));
                }
            }
        }
        assert_eq!(creations, 4, "both creator and nested body require two instantiations");
        assert_eq!(execute(module), 17);
    }
}

#[test]
fn shadowed_receiver_ids_and_noncapturing_bodies_keep_lexical_rosters() {
    for bootstrap in [false, true] {
        let module = compile("type Factory<T> is { value: T }; implement<T> Factory<T> { fn make<T>(self, value: T) -> fn() -> T { || { let inner = || value; inner() } } } fn probe() -> Int { let factory: Factory<Bool> = Factory { value: true }; let f = factory.make<Int>(17); f() }", bootstrap);
        let closures: Vec<_> = module.functions.iter().filter(|f|
            module.get_string(f.name).unwrap().contains("$closure$")).collect();
        assert_eq!(closures.len(), 2);
        for closure in closures {
            assert_eq!(closure.type_params.iter().map(|p| p.id).collect::<Vec<_>>(),
                       vec![TypeParamId(0), TypeParamId(0x8000)]);
        }
        assert_eq!(execute(specialize(module)), 17);

        let module = compile("fn make<T>() -> fn(T) -> T { |value: T| -> T { value } } fn probe() -> Int { let f = make<Int>(); f(17) }", bootstrap);
        let creator = module.functions.iter().find(|f|
            module.get_string(f.name).unwrap().ends_with(".make")).unwrap();
        assert!(body(&module, creator).iter().any(|i| matches!(i,
            Instruction::NewClosure { captures, lexical_types, .. }
            if captures.is_empty() && lexical_types == &[TypeRef::Generic(TypeParamId(0))])));
        assert_eq!(execute(specialize(module)), 17);
    }
}

#[test]
fn creation_discovery_requires_exact_complete_lexical_arguments() {
    let module = compile("fn make<T>(value: T) -> fn() -> T { || value } fn probe() -> Int { 0 }", false);
    let creator = module.functions.iter().find(|f|
        module.get_string(f.name).unwrap().ends_with(".make")).unwrap();
    let original = body(&module, creator).into_iter().find(|i|
        matches!(i, Instruction::NewClosure { .. })).unwrap();
    for args in [vec![], vec![TypeRef::Generic(TypeParamId(0))],
                 vec![TypeRef::Concrete(TypeId::INT); 2], vec![TypeRef::Concrete(TypeId::INT)]] {
        let mut instruction = original.clone();
        if let Instruction::NewClosure { lexical_types, .. } = &mut instruction { *lexical_types = args.clone(); }
        let mut graph = InstantiationGraph::new();
        discover_call_instantiations(&module, &[instruction], creator.func_id_base, &mut graph).unwrap();
        assert_eq!(graph.len(), usize::from(args == [TypeRef::Concrete(TypeId::INT)]));
    }
}

#[test]
fn colliding_legacy_const_slots_cannot_become_lexical_authority() {
    let ast = Parser::new("fn make<const Count: Int, T>(value: T) -> fn() -> T { || value }")
        .parse_module().unwrap();
    for bootstrap in [false, true] {
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new("collision"));
        let error = if bootstrap {
            codegen.collect_unit_declarations(&[&ast]).unwrap();
            codegen.compile_unit_items(&[&ast], ItemFailurePolicy::Strict).unwrap_err()
        } else { codegen.compile_module(&ast).unwrap_err() };
        assert!(error.to_string().contains("closure lexical witness for Count collides"), "{error}");
    }
    let module = compile("fn make<T, const Count: Int>(value: T) -> fn() -> T { || value }", false);
    let closure = module.functions.iter().find(|f|
        module.get_string(f.name).unwrap().contains("$closure$")).unwrap();
    assert_eq!(closure.type_params.iter().map(|p| p.id).collect::<Vec<_>>(),
               vec![TypeParamId(0), TypeParamId(1)]);
}

#[test]
fn named_generic_callable_uses_exact_expected_signature() {
    for bootstrap in [false, true] {
        let module = compile("fn identity<T>(value: T) -> T { value } fn probe() -> Int { let f: fn(Int) -> Int = identity; f(17) }", bootstrap);
        let probe = module.functions.iter().find(|f|
            module.get_string(f.name).unwrap().ends_with(".probe")).unwrap();
        assert!(body(&module, probe).iter().any(|i| matches!(i,
            Instruction::NewClosure { lexical_types, .. }
            if lexical_types == &[TypeRef::Concrete(TypeId::INT)])));
        assert_eq!(execute(module.clone()), 17);
        assert_eq!(execute(specialize(module)), 17);
    }
}

#[test]
fn deferred_spawns_specialize_the_selected_body_and_keep_distinct_arguments() {
    let source = include_str!("fixtures/deferred_generic_spawn.vr");
    for bootstrap in [false, true] {
        let module = compile(source, bootstrap);
        assert_eq!(execute(module.clone()), 11_22_13_24);
        let specialized = specialize(module);
        let mut count = 0;
        for function in &specialized.functions {
            if !specialized.get_string(function.name).unwrap().contains("$mono$") { continue; }
            for instruction in body(&specialized, function) {
                if let Instruction::Spawn { func_id, lexical_types, .. } = instruction {
                    let target = specialized.get_function(verum_vbc::FunctionId(func_id)).unwrap();
                    assert!(lexical_types.is_empty());
                    assert!(target.type_params.is_empty());
                    count += 1;
                }
            }
        }
        assert_eq!(count, 4);
        assert_eq!(execute(specialized), 11_22_13_24);
    }
}

#[test]
fn non_generic_helper_named_like_unrelated_generic_keeps_empty_lexical_witnesses() {
    // Reproduces T5325: a 0-arity generic `identity<A>()` occupies bare `"identity"` in
    // `CodegenContext::functions` (lowest-arity winner), while a user non-generic 2-arity
    // `fn identity(xs, leaf)` lives under `"identity#2"` / scoped_functions. Closures and
    // spawns inside `fn identity` must emit the exact same empty lexical witnesses as the
    // distinctly named control `fn fold_meta_payload`.
    let provider = Parser::new(
        r#"
        module provider;
        public type Marker<A> is { tag: Int };
        public fn identity<A>() -> Marker<A> { Marker { tag: 0 } }
        "#,
    )
    .parse_module()
    .unwrap();
    let client = Parser::new(
        r#"
        module lexical;
        mount provider.identity;
        type Payload is { code: Int };
        fn apply_fold(xs: &List<Int>, init: Payload, f: fn(Payload, Int) -> Payload) -> Payload {
            let mut acc = init;
            let mut i = 0;
            while i < xs.len() {
                acc = f(acc, xs[i]);
                i = i + 1;
            }
            acc
        }
        fn identity(xs: &List<Int>, leaf: Payload) -> Payload {
            apply_fold(xs, leaf, |child, _| child)
        }
        fn fold_meta_payload(xs: &List<Int>, leaf: Payload) -> Payload {
            apply_fold(xs, leaf, |child, _| child)
        }
        fn probe() -> Int {
            let xs = [1, 2, 3];
            let a = identity(&xs, Payload { code: 41 });
            let b = fold_meta_payload(&xs, Payload { code: 32 });
            a.code + b.code
        }
        "#,
    )
    .parse_module()
    .unwrap();

    for bootstrap in [false, true] {
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new("lexical"));
        let module = if bootstrap {
            codegen.collect_unit_declarations(&[&provider, &client]).unwrap();
            codegen.resolve_pending_imports();
            codegen
                .compile_unit_items(&[&provider, &client], ItemFailurePolicy::Strict)
                .unwrap();
            codegen.finalize_module_from_state().unwrap()
        } else {
            codegen.collect_unit_declarations(&[&provider, &client]).unwrap();
            codegen.resolve_pending_imports();
            codegen
                .compile_unit_items(&[&provider, &client], ItemFailurePolicy::Strict)
                .unwrap();
            codegen.finalize_module().unwrap()
        };
        let wire = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
        for image in [module, wire] {
            let id_fn = image
                .functions
                .iter()
                .find(|f| image.get_string(f.name) == Some("lexical.identity"))
                .expect("compiled lexical.identity");
            let ctrl_fn = image
                .functions
                .iter()
                .find(|f| image.get_string(f.name) == Some("lexical.fold_meta_payload"))
                .expect("compiled lexical.fold_meta_payload");
            assert!(id_fn.type_params.is_empty(), "non-generic helper must have no type params");
            assert!(ctrl_fn.type_params.is_empty());

            let extract_closures = |f: &FunctionDescriptor| -> Vec<(Vec<TypeRef>, Vec<TypeParamId>)> {
                body(&image, f)
                    .into_iter()
                    .filter_map(|op| match op {
                        Instruction::NewClosure {
                            func_id,
                            lexical_types,
                            ..
                        } => {
                            let target = image.get_function(verum_vbc::FunctionId(func_id)).unwrap();
                            let params = target.type_params.iter().map(|p| p.id).collect();
                            Some((lexical_types, params))
                        }
                        _ => None,
                    })
                    .collect()
            };
            let id_closures = extract_closures(id_fn);
            let ctrl_closures = extract_closures(ctrl_fn);
            assert_eq!(id_closures.len(), 1);
            assert_eq!(id_closures, ctrl_closures, "identity must match fold_meta_payload witnesses");
            assert!(
                id_closures[0].0.is_empty() && id_closures[0].1.is_empty(),
                "non-generic helper closure must carry zero lexical witnesses, got {:?}",
                id_closures[0]
            );
            assert_eq!(execute(image), 73);
        }
    }
}
