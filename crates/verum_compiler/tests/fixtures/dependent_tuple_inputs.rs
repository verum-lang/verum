use super::{consumer_errors_in, errors, produce, publish};
use verum_common::Text;
use verum_types::TypeChecker;

const API: &str = r#"module archive.equalities;
    public type Catalog is protocol {
        pure fn at(n:Int)->Type;
        fn pack(&self,n:Int,w:Self.at(n)) -> (key:Int,Self.at(key)) { (n,w) }
        fn second(&self,r:(key:Int,Self.at(key))) -> Self.at(r.0) { r.1 }
    };
    public fn first(r:(key:Int,Bool)) -> Int { r.0 }
"#;
#[test]
fn tuple_inputs_survive_publication_and_refuse_retagged_bytecode() {
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path("archive.equalities");
    assert!(errors(&mut checker, API).is_empty());
    for interface in [true, false] {
        let module = produce(API, interface);
        let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
        let body = if interface { "interface" } else { "executable" };

        let clean = verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap();
        let metadata = publish(&clean).unwrap();
        let signature = metadata
            .functions
            .get(&Text::from("archive.equalities.first"))
            .unwrap()
            .source_signature
            .as_ref()
            .unwrap();
        let verum_ast::decl::FunctionParamKind::Regular { ty, .. } = &signature.params[0].kind
        else {
            panic!("missing function parameter")
        };
        let verum_ast::TypeKind::Tuple(fields) = &ty.kind else {
            panic!("missing tuple")
        };
        assert!(
            matches!(&fields[0].kind, verum_ast::TypeKind::CallableInput {name,..} if name.as_str() == "key")
        );
        for eager in [false, true] {
            for (ok, input) in [
                (
                    true,
                    "fn test<C:archive.equalities.Catalog>(c:&C,n:Int,w:C.at(n))->(j:Int,C.at(j)){c.pack(n,w)}",
                ),
                (
                    false,
                    "fn test<C:archive.equalities.Catalog>(c:&C,n:Int,m:Int,w:C.at(n))->(j:Int,C.at(j)){c.pack(m,w)}",
                ),
                (
                    true,
                    "fn test<C:archive.equalities.Catalog>(c:&C,p:(j:Int,C.at(j)))->C.at(p.0){c.second(p)}",
                ),
                (
                    false,
                    "fn test<C:archive.equalities.Catalog>(c:&C,p:(j:Int,C.at(j)),q:(k:Int,C.at(k)))->C.at(q.0){c.second(p)}",
                ),
            ] {
                let diagnostics = consumer_errors_in("client.tuples", &metadata, input, eager);
                assert_eq!(
                    diagnostics.is_empty(),
                    ok,
                    "{body} {eager} {input} {diagnostics:?}"
                );
            }
        }
        for floor in [129u16, 130, 131, 132] {
            let mut lowered = wire.clone();
            lowered[6..8].copy_from_slice(&floor.to_le_bytes());
            let error = verum_vbc::deserialize::deserialize_module_validated(&lowered).unwrap_err();
            assert!(
                error
                    .to_string()
                    .contains("named dependent tuple inputs require VBC 2.133"),
                "{floor} {error}"
            );
        }
    }
}

#[test]
fn each_distinct_tuple_declaration_site_requires_the_reader_floor() {
    for (name, source) in [
        (
            "type-only",
            "module archive.equalities; public type Catalog is protocol { pure fn at(n:Int)->Type; fn use_pair(&self,r:(key:Int,Self.at(key)))->Self.at(r.0); };",
        ),
        (
            "fn-only",
            "module archive.equalities; public fn first(r:(key:Int,Bool))->Int{r.0}",
        ),
    ] {
        for interface in [false, true] {
            let module = produce(source, interface);
            let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
            let decoded = verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap();
            publish(&decoded).unwrap();
            for minor in [128u16, 129, 130, 131, 132] {
                let mut retagged = wire.clone();
                retagged[6..8].copy_from_slice(&minor.to_le_bytes());
                let error =
                    verum_vbc::deserialize::deserialize_module_validated(&retagged).unwrap_err();
                assert!(
                    error
                        .to_string()
                        .contains("named dependent tuple inputs require VBC 2.133"),
                    "{name} {minor} {error}"
                );
            }
        }
    }
}

#[test]
fn an_owning_computed_tuple_payload_requires_a_complete_runtime_layout() {
    let source = "module archive.equalities; public type Catalog is protocol {pure fn at(n:Int)->Type;}; public fn project<C:Catalog>(r:(key:Int,C.at(key)))->C.at(r.0){r.1}";
    let interface = produce(source, true);
    let _metadata = publish(&interface).unwrap();
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(super::OWNER);
    assert!(errors(&mut checker, source).is_empty());
    let mut syntax = super::parse(source);
    checker.commit_resolved_call_targets(&mut syntax);
    let mut producer = verum_vbc::codegen::VbcCodegen::with_config(
        verum_vbc::codegen::CodegenConfig::new(super::OWNER),
    );
    let error = producer.compile_module(&syntax).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("owned parameter requires a complete declaration and binding inventory"),
        "{error}"
    );
}
