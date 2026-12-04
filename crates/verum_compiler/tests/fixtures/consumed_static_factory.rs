use super::*;
use verum_ast::ItemKind;

const DECLARATIONS: &str = r#"
    module archive.equalities;
    public type Feed is protocol {
        type Item;
        fn read(&mut self) -> Self.Item;
        fn gather<C: Factory<Self.Item>>(self) -> C { C.pack(self) }
        fn gather_where<C>(self) -> C where C: Factory<Self.Item> { C.pack(self) }
    };
    public type Factory<T> is protocol {
        fn pack<I: Feed<Item=T>>(input: I) -> Self;
    };
    public type Entry<T> is Empty | Held(T);
    public type Reading is { public kept: &Int };
    public type Ignoring<T> is { public kept: Entry<T> };
    implement Factory<Reading> for Reading {
        fn pack<I: Feed<Item=Reading>>(mut input: I) -> Reading { input.read() }
    }
    implement<T> Factory<T> for Ignoring<T> {
        fn pack<I: Feed<Item=T>>(input: I) -> Ignoring<T> { Ignoring { kept: Entry.Empty } }
    }
"#;

fn feed_declaration(module: &mut VbcModule) -> &mut verum_ast::TypeDecl {
    module
        .types
        .iter_mut()
        .filter_map(|ty| ty.source_declaration.as_mut())
        .find(|decl| decl.name.as_str() == "Feed")
        .unwrap()
}
fn gather_declaration(feed: &mut verum_ast::TypeDecl) -> &mut verum_ast::FunctionDecl {
    let verum_ast::TypeDeclBody::Protocol(protocol) = &mut feed.body else {
        panic!("Feed is a protocol");
    };
    protocol
        .items
        .iter_mut()
        .find_map(|item| match &mut item.kind {
            verum_ast::decl::ProtocolItemKind::Function { decl, .. }
                if decl.name.as_str() == "gather" =>
            {
                Some(decl)
            }
            _ => None,
        })
        .unwrap()
}

#[test]
fn selected_static_factory_keeps_the_implementation_and_the_consumed_input() {
    let mut ast = parse(DECLARATIONS);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let failures = errors(&mut checker, DECLARATIONS);
    assert!(
        failures.is_empty() && !checker.diagnostics().iter().any(|entry| entry.is_error()),
        "{failures:?} {:?}",
        checker.diagnostics()
    );
    checker.commit_resolved_call_targets(&mut ast);
    let mut marked = 0;
    for item in &ast.items {
        let members = match &item.kind {
            ItemKind::Type(decl) => match &decl.body {
                verum_ast::TypeDeclBody::Protocol(body) => &body.items,
                _ => continue,
            },
            ItemKind::Protocol(decl) => &decl.items,
            _ => continue,
        };
        for member in members {
            let verum_ast::decl::ProtocolItemKind::Function { decl, .. } = &member.kind else {
                continue;
            };
            if !matches!(decl.name.as_str(), "gather" | "gather_where") {
                continue;
            }
            let Some(Some(fact)) = verum_ast::source_signature::checked_result_factory(decl) else {
                panic!("no checked factory: {decl:?}")
            };
            assert_eq!(fact.parameter, 0);
            assert_eq!(fact.protocol.as_str(), "archive.equalities.Factory");
            assert_eq!(fact.member.as_str(), "pack");
            let mut wrong = decl.clone();
            let mut other = fact.clone();
            other.parameter = 7;
            verum_ast::source_signature::set_checked_result_factory(&mut wrong, Some(other));
            assert!(verum_ast::source_signature::validate_source_signature(&wrong, true).is_err());
            let mut duplicate = decl.clone();
            let predicates = &mut duplicate.generic_where_clause.as_mut().unwrap().predicates;
            let evidence = predicates
                .iter()
                .find(|p| {
                    matches!(
                        p.kind,
                        verum_ast::ty::WherePredicateKind::ConsumedFactoryResult(_)
                    )
                })
                .unwrap()
                .clone();
            predicates.push(evidence);
            assert!(
                verum_ast::source_signature::validate_source_signature(&duplicate, true).is_err()
            );
            marked += 1;
        }
    }
    assert_eq!(marked, 2);
    for interface in [true, false] {
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let producer = if interface {
            codegen.collect_declaration_interface(&[&ast])
        } else {
            codegen.compile_module(&ast)
        }
        .unwrap();
        for mut bytes in [
            verum_vbc::serialize::serialize_module(&producer).unwrap(),
            verum_vbc::serialize::serialize_archive_member(&producer).unwrap(),
        ] {
            verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
            bytes[6..8].copy_from_slice(
                &(verum_vbc::format::CONSUMED_FACTORY_RESULT_VERSION - 1).to_le_bytes(),
            );
            assert!(
                verum_vbc::deserialize::deserialize_module(&bytes)
                    .unwrap_err()
                    .to_string()
                    .contains("static result factory")
            );
        }
        let mut unchecked = producer.clone();
        let feed = feed_declaration(&mut unchecked);
        let method = gather_declaration(feed);
        method
            .generic_where_clause
            .as_mut()
            .unwrap()
            .predicates
            .retain(|p| {
                !matches!(
                    p.kind,
                    verum_ast::ty::WherePredicateKind::ConsumedFactoryResult(_)
                )
            });
        let missing = verum_ast::source_signature::validate_published_source_type_declaration(feed)
            .unwrap_err();
        assert!(
            missing.contains("checked static result factory"),
            "{missing}"
        );
        assert!(publish(&unchecked).is_err());
        let mut foreign = producer.clone();
        let method = gather_declaration(feed_declaration(&mut foreign));
        let fact = verum_ast::source_signature::checked_result_factory(method)
            .unwrap()
            .as_ref()
            .unwrap();
        let wrong = verum_ast::source_signature::ResultFactory {
            protocol: "archive.other.Factory".into(),
            ..fact.clone()
        };
        verum_ast::source_signature::set_checked_result_factory(method, Some(wrong));
        if let Ok(meta) = publish(&foreign) {
            let client = r#"
                mount archive.equalities.{Feed,Factory,Ignoring};
                type Number is {value:Int};
                implement Feed for Number {type Item=Int; fn read(&mut self)->Int { self.value }}
                fn inspect()->Ignoring<Int> { (Number{value:73}).gather<Ignoring<Int>>() }
            "#;
            for eager in [false, true] {
                let failures = consumer_errors(&meta, client, eager);
                assert!(
                    failures
                        .iter()
                        .any(|entry| entry.starts_with("E312") && entry.contains("static factory")),
                    "{failures:?}"
                );
            }
        }
        let meta = publish(&producer).unwrap();
        for eager in [false, true] {
            for (allowed, expression, carrier) in [
                (
                    true,
                    "(Number {value:73}).gather<Ignoring<Int>>()",
                    "Ignoring<Int>",
                ),
                (
                    true,
                    "(Stored {prior:Reading {kept:n}}).gather<Reading>()",
                    "Reading",
                ),
                (
                    true,
                    "(Inline {value:73}).gather<Ignoring<Reading>>()",
                    "Ignoring<Reading>",
                ),
                (false, "(Inline {value:73}).gather<Reading>()", "Reading"),
                (
                    true,
                    "(Stored {prior:Reading {kept:n}}).gather_where<Reading>()",
                    "Reading",
                ),
                (
                    false,
                    "(Inline {value:73}).gather_where<Reading>()",
                    "Reading",
                ),
                (
                    false,
                    "{ let temporary=73; (Stored {prior:Reading {kept:&temporary}}).gather<Reading>() }",
                    "Reading",
                ),
            ] {
                let source = format!(
                    r#"
                    mount archive.equalities.{{Feed,Factory,Reading,Ignoring,Entry}};
                    type Number is {{value:Int}};
                    implement Feed for Number {{type Item=Int; fn read(&mut self)->Int{{self.value}}}}
                    type Stored is {{prior:Reading}};
                    implement Feed for Stored {{type Item=Reading; fn read(&mut self)->Reading{{self.prior}}}}
                    type Inline is {{value:Int}};
                    implement Feed for Inline {{type Item=Reading; fn read(&mut self)->Reading{{Reading{{kept:&self.value}}}}}}
                    fn inspect(n:&Int)->{carrier} {{ {expression} }}
                "#
                );
                let failures = consumer_errors(&meta, &source, eager);
                if allowed {
                    assert!(
                        failures.is_empty(),
                        "eager={eager} {expression}: {failures:?}"
                    );
                } else {
                    assert!(
                        failures.iter().any(|msg| msg.starts_with("E312")),
                        "eager={eager} {expression}: {failures:?}"
                    );
                }
            }
        }
    }
}
