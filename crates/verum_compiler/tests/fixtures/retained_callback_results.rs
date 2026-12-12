use super::*;
use verum_ast::ItemKind;
use verum_ast::source_signature::{
    BorrowedCallbackResult, checked_borrowed_callback_results,
    set_checked_borrowed_callback_results, validate_published_source_signature,
    validate_source_signature,
};
use verum_ast::ty::WherePredicateKind;

const SOURCE: &str = r#"
    module archive.equalities;
    public fn cache<X,K,F:fn(&X)->K>(start:X, next:X, map_key:F)->Int {
        let first = start;
        let mut chosen = map_key(&first);
        {
            let item = next;
            let candidate = map_key(&item);
            chosen = candidate;
        }
        drop(chosen);
        73
    }
    public fn transient<X,K,F:fn(&X)->K>(start:X, map_key:F)->Int {
        let item = start;
        let key = map_key(&item);
        drop(key);
        73
    }
    public fn forward<X,K,F:fn(&X)->K>(map_key:F, first:X, second:X)->Int {
        cache(first, second, map_key)
    }
"#;

#[test]
fn retained_callback_keys_survive_separate_archive_publication() {
    let mut ast = parse(SOURCE);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let failures = errors(&mut checker, SOURCE);
    assert!(failures.is_empty(), "{failures:?}");
    let unchecked = VbcCodegen::with_config(CodegenConfig::new(OWNER))
        .collect_declaration_interface(&[&ast])
        .unwrap();
    assert!(publish(&unchecked).is_err());
    checker.commit_resolved_call_targets(&mut ast);
    for item in &ast.items {
        let ItemKind::Function(function) = &item.kind else {
            continue;
        };
        let expected = BorrowedCallbackResult {
            result_parameter: 1,
            callback: if function.name.as_str() == "forward" {
                0
            } else {
                2
            },
            argument: 0,
        };
        let conditions = checked_borrowed_callback_results(function).expect("checked mapper use");
        if function.name.as_str() == "transient" {
            assert!(conditions.is_empty());
            continue;
        }
        assert_eq!(
            conditions,
            std::slice::from_ref(&expected),
            "{}",
            function.name.name
        );
        let mut malformed = function.clone();
        malformed.body = None;
        set_checked_borrowed_callback_results(
            &mut malformed,
            &[BorrowedCallbackResult {
                result_parameter: 0,
                ..expected
            }],
        );
        assert!(validate_published_source_signature(&malformed, false).is_err());
    }
    for interface in [true, false] {
        let mut producer = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let product = if interface {
            producer.collect_declaration_interface(&[&ast])
        } else {
            producer.compile_module(&ast)
        }
        .unwrap();
        for mut bytes in [
            verum_vbc::serialize::serialize_module(&product).unwrap(),
            verum_vbc::serialize::serialize_archive_member(&product).unwrap(),
        ] {
            let decoded = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
            verum_vbc::validate::validate_module(&decoded).unwrap();
            bytes[6..8].copy_from_slice(
                &(verum_vbc::format::RETAINED_CALLBACK_RESULTS_VERSION - 1).to_le_bytes(),
            );
            assert!(
                verum_vbc::deserialize::deserialize_module(&bytes)
                    .unwrap_err()
                    .to_string()
                    .contains("retained callback input")
            );
        }
        let metadata = publish(&product).unwrap();
        for eager in [false, true] {
            for (method, arguments, allowed) in [
                ("cache", "first,second,previous", true),
                ("cache", "first,second,permanent", true),
                ("cache", "first,second,inline", false),
                ("cache", "first,second,early", false),
                ("cache", "first,second,shadow", false),
                ("forward", "previous,first,second", true),
                ("forward", "inline,first,second", false),
                ("transient", "first,inline", true),
            ] {
                let client = format!(
                    r#"
                    mount archive.equalities.{method};
                    type Entry is {{ value:Int, prior:&Int }};
                    type Key is {{ slot:&Int }};
                    static KEY: Int = 31;
                    fn previous(x:&Entry)->Key {{ Key {{slot:x.prior}} }}
                    fn permanent(x:&Entry)->Key {{ Key {{slot:&KEY}} }}
                    fn inline(x:&Entry)->Key {{ Key {{slot:&x.value}} }}
                    fn early(x:&Entry)->Key {{ if x.value == 0 {{ return Key {{slot:&x.value}}; }} Key {{slot:&KEY}} }}
                    fn shadow(x:&Entry)->Key {{ let KEY = x; Key {{slot:&KEY.value}} }}
                    fn call(external:&Int)->Int {{
                        let first=Entry {{value:1,prior:external}};
                        let second=Entry {{value:2,prior:external}};
                        {method}({arguments})
                    }}
                "#
                );
                let failures = consumer_errors(&metadata, &client, eager);
                if allowed {
                    assert!(
                        failures.is_empty(),
                        "{method}({arguments}) eager={eager}: {failures:?}"
                    );
                } else {
                    assert!(
                        failures
                            .iter()
                            .any(|entry| entry.starts_with("E312") && entry.contains("mapper's")),
                        "{method}({arguments}) eager={eager}: {failures:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn an_old_direct_return_header_does_not_certify_an_unexamined_second_mapper() {
    let ast = parse(
        r#"
        module archive.equalities;
        public fn mixed<X,A,B,F:fn(&X)->A,G:fn(&X)->B>(input:X,first:F,second:G)->A { first(&input) }
    "#,
    );
    let mut function = ast
        .items
        .iter()
        .find_map(|item| match &item.kind {
            ItemKind::Function(function) => Some(function.clone()),
            _ => None,
        })
        .unwrap();
    function.body = None;
    let direct = BorrowedCallbackResult {
        result_parameter: 1,
        callback: 1,
        argument: 0,
    };
    set_checked_borrowed_callback_results(&mut function, &[direct]);
    assert!(validate_published_source_signature(&function, false).is_ok());
    let predicate = function
        .generic_where_clause
        .as_mut()
        .unwrap()
        .predicates
        .last_mut()
        .unwrap();
    predicate.kind = WherePredicateKind::BorrowedCallbackResults(List::from_single(direct));
    assert!(validate_source_signature(&function, false).is_ok());
    assert!(checked_borrowed_callback_results(&function).is_none());
    assert!(validate_published_source_signature(&function, false).is_err());
}

#[test]
fn the_imported_protocol_default_uses_its_own_mapper_result_binder() {
    let source = r#"
        module archive.equalities;
        public type Search is protocol {
            fn choose<X,K,F:fn(&X)->K>(self, a:X, b:X, key:F)->Int {
                let first=a;
                let mut selected=key(&first);
                { let current=b; selected=key(&current); }
                drop(selected);
                73
            }
        };
    "#;
    let mut ast = parse(source);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let failures = errors(&mut checker, source);
    assert!(
        failures.is_empty() && !checker.diagnostics().iter().any(|entry| entry.is_error()),
        "{failures:?} {:?}",
        checker.diagnostics()
    );
    checker.commit_resolved_call_targets(&mut ast);
    for item in &ast.items {
        let members = match &item.kind {
            ItemKind::Type(owner) => match &owner.body {
                verum_ast::TypeDeclBody::Protocol(body) => &body.items,
                _ => continue,
            },
            ItemKind::Protocol(owner) => &owner.items,
            _ => continue,
        };
        for member in members {
            if let verum_ast::decl::ProtocolItemKind::Function { decl, .. } = &member.kind {
                let expected = BorrowedCallbackResult {
                    result_parameter: 1,
                    callback: 2,
                    argument: 0,
                };
                assert_eq!(
                    checked_borrowed_callback_results(decl),
                    Some(std::slice::from_ref(&expected)),
                    "published nominal method {}",
                    decl.name.name
                );
            }
        }
    }
    for interface in [true, false] {
        let mut producer = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let product = if interface {
            producer.collect_declaration_interface(&[&ast])
        } else {
            producer.compile_module(&ast)
        }
        .unwrap();
        let metadata = publish(&product).unwrap();
        for eager in [false, true] {
            for (mapper, allowed) in [("prior", true), ("project", false)] {
                let source = format!(
                    r#"
                    mount archive.equalities.Search;
                    type Picker is {{}};
                    implement Search for Picker {{}}
                    type Item is {{ number:Int, prior:&Int }};
                    fn prior(item:&Item)->&Int {{ item.prior }}
                    fn project(item:&Item)->&Int {{ &item.number }}
                    fn inspect(prior_ref:&Int)->Int {{
                        let a=Item{{number:5,prior:prior_ref}};
                        let b=Item{{number:2,prior:prior_ref}};
                        (Picker{{}}).choose(a,b,{mapper})
                    }}
                "#
                );
                let failures = consumer_errors(&metadata, &source, eager);
                if allowed {
                    assert!(failures.is_empty(), "eager={eager} {mapper}: {failures:?}");
                } else {
                    assert!(
                        failures
                            .iter()
                            .any(|entry| entry.starts_with("E312") && entry.contains("mapper's")),
                        "eager={eager} {mapper}: {failures:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn an_override_cannot_keep_a_callback_key_longer_than_its_default() {
    let prefix = r#"
        module archive.equalities;
        type Scan is protocol {
            fn observe<X,K,F:fn(&X)->K>(self, a:X, b:X, key:F)->Int {
                let current=a;
                let seen=key(&current);
                drop(seen);
                73
            }
        };
        type Product is {};
    "#;
    for (body, allowed) in [
        (
            "let current=a; let seen=key(&current); drop(seen); 73",
            true,
        ),
        (
            "let first=a; let mut chosen=key(&first); {let current=b; chosen=key(&current);} drop(chosen); 73",
            false,
        ),
        // This local callable stores the mapped value in an outer slot. It
        // shadows the disposal operation even though the call looks identical.
        (
            "let first=a; let mut chosen=key(&first); {
                let current=b; let seen=key(&current);
                let drop:fn(K)=|candidate| {chosen=candidate;};
                drop(seen);
            } drop(chosen); 73",
            false,
        ),
    ] {
        let source = format!(
            "{prefix} implement Scan for Product {{fn observe<X,K,F:fn(&X)->K>(self, a:X, b:X, key:F)->Int {{{body}}}}}"
        );
        let mut checker = TypeChecker::with_minimal_context();
        checker.register_primitives();
        checker.set_current_module_path(OWNER);
        let failures = errors(&mut checker, &source);
        if allowed {
            assert!(failures.is_empty(), "{failures:?}");
        } else {
            assert!(
                failures
                    .iter()
                    .any(|entry| entry.contains("adds a borrowed callback result requirement")),
                "{failures:?}"
            );
        }
    }
}
