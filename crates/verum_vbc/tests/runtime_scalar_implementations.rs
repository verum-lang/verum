//! Runtime scalar aliases share storage, while implementations keep their source declarations.
#![cfg(feature = "codegen")]

use verum_common::{List, Shared};
use verum_fast_parser::Parser;
use verum_vbc::{
    Value, VbcModule,
    codegen::{CodegenConfig, VbcCodegen},
    interpreter::Interpreter,
    types::{TypeId, TypeKind},
};

fn strict(owner: &str) -> VbcCodegen {
    let mut config = CodegenConfig::new(owner);
    config.strict_codegen = true;
    VbcCodegen::with_config(config)
}

fn wire(module: &VbcModule) -> VbcModule {
    let bytes = verum_vbc::serialize::serialize_module(module).unwrap();
    verum_vbc::deserialize::deserialize_module(&bytes).unwrap()
}

fn carrier(owner: &str, spelling: &str) -> VbcModule {
    let source = format!(
        "module {owner}; implement {spelling} {{ fn {owner}_marker(self) -> Int {{ 7 }} }}"
    );
    let ast = Parser::new(&source).parse_module().unwrap();
    wire(&strict(owner).compile_module(&ast).unwrap())
}

#[test]
fn imported_inherent_sources_survive_scalar_assembly_exactly_once() {
    for (first, second) in [
        ("Int", "Int64"),
        ("Float", "Float64"),
        ("UInt8", "Byte"),
        ("ISize", "USize"),
    ] {
        let id = TypeId::from_well_known_scalar_name(first).unwrap();
        let a = carrier("alpha", first);
        let b = carrier("beta", second);
        for sources in [[&a, &b], [&b, &a]] {
            let expected: List<_> = sources
                .iter()
                .map(|module| {
                    let row = module.get_type(id).unwrap();
                    assert_eq!(row.kind, TypeKind::Primitive);
                    assert_eq!(row.source_inherent_implementations.len(), 1);
                    row.source_inherent_implementations[0].clone()
                })
                .collect();
            assert_ne!(expected[0], expected[1]);
            let mut consumer = strict("client");
            for source in [sources[0], sources[1], sources[0]] {
                consumer.import_archive_module_types(source);
            }
            for _ in 0..2 {
                let runtime = wire(&consumer.finalize_module().unwrap());
                assert!(consumer.verify_global_type_table_consistency().is_clean());
                assert_eq!(runtime.types.iter().filter(|row| row.id == id).count(), 1);
                let actual = &runtime
                    .get_type(id)
                    .unwrap()
                    .source_inherent_implementations;
                assert_eq!(actual.len(), 2);
                for source in &expected {
                    assert!(actual.contains(source), "lost {first}/{second} declaration");
                }
            }
        }
    }
}

#[test]
fn an_inherent_source_is_not_permission_to_merge_incompatible_abi() {
    let a = carrier("alpha", "Int");
    let mut b = carrier("beta", "Int64");
    b.types
        .iter_mut()
        .find(|ty| ty.id == TypeId::INT)
        .unwrap()
        .alignment = 32;
    for sources in [[&a, &b], [&b, &a]] {
        let mut consumer = strict("client");
        for source in sources {
            consumer.import_archive_module_types(source);
        }
        let error = consumer.finalize_module().unwrap_err().to_string();
        assert!(error.contains("duplicate TypeId"), "{error}");
    }
}

fn clone_declaration(spelling: &str) -> VbcModule {
    let protocol = Parser::new(
        "module core.base.protocols; public type Clone is protocol { fn clone(&self) -> Self; };",
    )
    .parse_module()
    .unwrap();
    let source = format!(
        "module producer; mount core.base.protocols.Clone;
         implement Clone for {spelling} {{ public fn clone(&self) -> {spelling} {{ *self }} }}
         public fn unrelated(value: Int) -> Int {{ value }}"
    );
    let implementation = Parser::new(&source).parse_module().unwrap();
    let files = [&protocol, &implementation];
    let mut producer = strict("producer");
    producer.collect_unit_declarations(&files).unwrap();
    producer
        .compile_unit_items(&files, verum_vbc::codegen::ItemFailurePolicy::Strict)
        .unwrap();
    wire(&producer.finalize_module_from_state().unwrap())
}

fn import_clone_bodies(sources: [&VbcModule; 2], visible: bool) -> VbcCodegen {
    use verum_vbc::{FunctionId, codegen::context::FunctionInfo};
    let mut client = strict("client");
    let mut next = 5000;
    let mut remaps = List::new();
    for module in sources {
        let mut remap = verum_common::Map::new();
        for f in &module.functions {
            let id = FunctionId(next);
            next += 1;
            let owner = f
                .origin_module
                .and_then(|id| module.get_string(id))
                .unwrap_or(&module.name);
            let name =
                verum_vbc::module::qualify_module_name(owner, module.get_string(f.name).unwrap());
            if visible {
                client.ctx_mut().register_function(
                    name,
                    FunctionInfo {
                        id,
                        param_count: f.params.len(),
                        ..Default::default()
                    },
                );
            }
            client.record_archive_function_descriptor(module, f, id);
            remap.insert(f.id.0, id);
        }
        client.import_archive_module_types(module);
        client.check_source_declaration_error().unwrap();
        remaps.push(remap);
    }
    for (module, remap) in sources.into_iter().zip(remaps) {
        let count = client.merge_archive_function_bodies(module, &remap.into_iter().collect());
        client.check_source_declaration_error().unwrap();
        assert_eq!(count, module.functions.len());
    }
    client
}

#[test]
fn scalar_clone_uses_its_declared_spelling_until_runtime_assembly() {
    for (spelling, alias) in [("Int", "Int64"), ("Float", "Float64"), ("Byte", "UInt8")] {
        let producer = clone_declaration(spelling);
        let sibling = carrier("sibling", alias);
        let id = TypeId::from_well_known_scalar_name(spelling).unwrap();
        let original = producer.get_type(id).unwrap();
        let clone = producer
            .get_function(verum_vbc::FunctionId(original.clone_fn.unwrap()))
            .unwrap();
        for sources in [[&producer, &sibling], [&sibling, &producer]] {
            for visible in [true, false] {
                let mut client = import_clone_bodies(sources, visible);
                let before = wire(&client.finalize_module_from_state().unwrap());
                let claims: List<_> = before.types.iter().filter(|ty| ty.id == id).collect();
                assert_eq!(claims.len(), 2);
                for ty in claims {
                    assert_eq!(
                        ty.clone_fn.is_some(),
                        before.get_string(ty.name) == Some(spelling)
                    );
                }
                let runtime = wire(&client.finalize_module().unwrap());
                assert_eq!(runtime.types.iter().filter(|ty| ty.id == id).count(), 1);
                let ty = runtime.get_type(id).unwrap();
                let selected = ty.clone_fn.unwrap();
                let body = runtime
                    .get_function(verum_vbc::FunctionId(selected))
                    .unwrap();
                assert_eq!(body.parent_type, Some(id));
                assert_eq!(body.source_signature, clone.source_signature);
                assert!(body.bytecode_length > 0);
                assert_eq!(ty.protocols.len(), 1);
                assert_eq!(ty.protocols[0].methods.as_slice(), &[selected]);
                assert_eq!(
                    ty.protocols[0].source_implementation,
                    original.protocols[0].source_implementation
                );
                assert_eq!(
                    ty.source_inherent_implementations,
                    sibling
                        .get_type(id)
                        .unwrap()
                        .source_inherent_implementations
                );
            }
        }
    }
}

#[test]
fn type_only_reimports_keep_the_completed_scalar_method() {
    for (spelling, alias) in [("Int", "Int64"), ("Float", "Float64"), ("Byte", "UInt8")] {
        let producer = clone_declaration(spelling);
        let sibling = carrier("sibling", alias);
        let id = TypeId::from_well_known_scalar_name(spelling).unwrap();
        for visible in [false, true] {
            let mut client = import_clone_bodies([&sibling, &producer], visible);
            // A second wave of the lazy loader may import a dependency's
            // type catalog after the defining module has supplied its bodies.
            for _ in 0..2 {
                client.import_archive_module_types(&producer);
                client.check_source_declaration_error().unwrap();
            }
            let runtime = wire(&client.finalize_module().unwrap());
            let ty = runtime.get_type(id).unwrap();
            assert_eq!(ty.protocols.len(), 1, "{spelling}");
            let selected = ty.clone_fn.unwrap();
            assert_eq!(ty.protocols[0].methods.as_slice(), &[selected]);
            let body = runtime
                .get_function(verum_vbc::FunctionId(selected))
                .unwrap();
            assert_eq!(body.parent_type, Some(id));
            assert!(body.has_source_body && body.bytecode_length > 0);
        }
    }
}

fn replay_archive(client: &mut VbcCodegen, module: &VbcModule) -> usize {
    let remap = module
        .functions
        .iter()
        .map(|function| {
            let owner = function
                .origin_module
                .and_then(|id| module.get_string(id))
                .unwrap_or(&module.name);
            let name = verum_vbc::module::qualify_module_name(
                owner,
                module.get_string(function.name).unwrap(),
            );
            (
                function.id.0,
                client.lookup_archive_function_name(&name).unwrap(),
            )
        })
        .collect();
    client.import_archive_module_types(module);
    client.merge_archive_function_bodies(module, &remap)
}

#[test]
fn completed_supplemental_reimports_preserve_one_scalar_clone_owner() {
    for (spelling, alias) in [("Int", "Int64"), ("Float", "Float64"), ("Byte", "UInt8")] {
        let producer = clone_declaration(spelling);
        let sibling = carrier("sibling", alias);
        let id = TypeId::from_well_known_scalar_name(spelling).unwrap();
        for sources in [[&producer, &sibling], [&sibling, &producer]] {
            for visible in [false, true] {
                let mut client = import_clone_bodies(sources, visible);
                for _ in 0..2 {
                    assert_eq!(replay_archive(&mut client, &producer), 0);
                    client.check_source_declaration_error().unwrap();
                }
                let runtime = wire(&client.finalize_module().unwrap());
                assert_eq!(runtime.types.iter().filter(|ty| ty.id == id).count(), 1);
                let ty = runtime.get_type(id).unwrap();
                assert_eq!(ty.protocols.len(), 1);
                let selected = ty.clone_fn.unwrap();
                assert_eq!(ty.protocols[0].methods.as_slice(), &[selected]);
                assert_eq!(
                    ty.protocols[0].source_implementation,
                    producer.get_type(id).unwrap().protocols[0].source_implementation
                );
                let body = runtime
                    .get_function(verum_vbc::FunctionId(selected))
                    .unwrap();
                assert_eq!(body.parent_type, Some(id));
                assert!(body.has_source_body && body.bytecode_length > 0);
            }
        }
    }
}

#[test]
fn replaying_a_different_application_with_the_same_clone_id_still_fails() {
    let producer = clone_declaration("Int");
    let sibling = carrier("sibling", "Int64");
    let mut client = import_clone_bodies([&producer, &sibling], false);
    let mut altered = wire(&producer);
    let ty = altered
        .types
        .iter_mut()
        .find(|ty| ty.id == TypeId::INT)
        .unwrap();
    ty.protocols[0].application.as_mut().unwrap().scope[0] ^= 1;
    replay_archive(&mut client, &altered);
    assert!(client.finalize_module().is_err());
}

#[test]
fn a_foreign_application_cannot_replay_a_completed_scalar_method() {
    let producer = clone_declaration("Int");
    let sibling = carrier("sibling", "Int64");
    let mut client = import_clone_bodies([&producer, &sibling], false);
    let mut changed = wire(&producer);
    let ty = changed
        .types
        .iter_mut()
        .find(|ty| ty.id == TypeId::INT)
        .unwrap();
    ty.protocols[0].application.as_mut().unwrap().scope[0] ^= 1;
    client.import_archive_module_types(&changed);
    assert!(client.finalize_module().is_err());
}

#[test]
fn a_misdirected_scalar_clone_cannot_complete_an_alias() {
    let mut producer = clone_declaration("Int");
    let unrelated = producer
        .functions
        .iter()
        .find(|f| {
            producer
                .get_string(f.name)
                .is_some_and(|name| name.ends_with("unrelated"))
        })
        .unwrap()
        .id;
    let row = producer
        .types
        .iter_mut()
        .find(|ty| ty.id == TypeId::INT)
        .unwrap();
    assert_ne!(row.clone_fn, Some(unrelated.0));
    row.clone_fn = Some(unrelated.0);
    let sibling = carrier("sibling", "Int64");
    for sources in [[&producer, &sibling], [&sibling, &producer]] {
        let mut client = import_clone_bodies(sources, false);
        let error = client.finalize_module().unwrap_err().to_string();
        assert!(error.contains("duplicate TypeId"), "{error}");
    }
}

#[test]
fn shared_storage_is_not_a_signed_clone_implementation_for_an_unsigned_alias() {
    let producer = clone_declaration("ISize");
    let sibling = carrier("sibling", "USize");
    assert!(producer.get_type(TypeId::PTR).unwrap().clone_fn.is_some());
    for sources in [[&producer, &sibling], [&sibling, &producer]] {
        let mut client = import_clone_bodies(sources, true);
        let error = client.finalize_module().unwrap_err().to_string();
        assert!(error.contains("duplicate TypeId"), "{error}");
    }
}

#[test]
fn pointer_width_arithmetic_uses_each_declaration_after_assembly() {
    let ast = Parser::new(
        r#"
        module client;
        fn signed_less(x: ISize, y: ISize) -> Bool { x < y }
        fn unsigned_less(x: USize, y: USize) -> Bool { x < y }
        fn signed_shift(x: ISize, y: Int) -> ISize { x >> y }
        fn unsigned_shift(x: USize, y: Int) -> USize { x >> y }
        fn signed_div(x: ISize, y: ISize) -> ISize { x / y }
        fn unsigned_div(x: USize, y: USize) -> USize { x / y }
        fn signed_rem(x: ISize, y: ISize) -> ISize { x % y }
        fn unsigned_rem(x: USize, y: USize) -> USize { x % y }
    "#,
    )
    .parse_module()
    .unwrap();
    let a = carrier("alpha", "ISize");
    let b = carrier("beta", "USize");
    for sources in [[&a, &b], [&b, &a]] {
        let mut consumer = strict("client");
        for source in sources {
            consumer.import_archive_module_types(source);
        }
        consumer.collect_protocol_definitions(&ast);
        consumer.collect_unit_declarations(&[&ast]).unwrap();
        consumer.mark_user_defined_types(&ast);
        consumer.resolve_pending_imports();
        consumer.compile_pending_default_methods().unwrap();
        consumer.compile_module_items(&ast).unwrap();
        let runtime = Shared::new(wire(&consumer.finalize_module().unwrap())).into_arc();
        assert_eq!(
            runtime
                .types
                .iter()
                .filter(|row| row.id == TypeId::PTR)
                .count(),
            1
        );
        let mut vm = Interpreter::new(runtime.clone());
        // Feed identical 64-bit patterns to both declarations. The sign bit
        // changes all four operations even though the carrier ID is shared.
        let mut run = |name: &str, rhs: i64| {
            let f = runtime
                .functions
                .iter()
                .find(|f| {
                    runtime
                        .get_string(f.name)
                        .and_then(|n| n.rsplit('.').next())
                        == Some(name)
                })
                .unwrap();
            vm.execute_function_with_args(f.id, &[Value::from_i64(-3), Value::from_i64(rhs)])
                .unwrap()
        };
        assert!(run("signed_less", 1).as_bool());
        assert!(!run("unsigned_less", 1).as_bool());
        assert_eq!(run("signed_shift", 63).as_i64(), -1);
        assert_eq!(run("unsigned_shift", 63).as_i64(), 1);
        assert_eq!(run("signed_div", -7).as_i64(), 0);
        assert_eq!(run("unsigned_div", -7).as_i64(), 1);
        assert_eq!(run("signed_rem", -7).as_i64(), -3);
        assert_eq!(run("unsigned_rem", -7).as_i64(), 4);
    }
}
