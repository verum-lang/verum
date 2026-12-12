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
