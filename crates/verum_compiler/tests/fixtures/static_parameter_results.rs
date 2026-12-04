use super::*;
use verum_ast::decl::ImplItemKind;
use verum_ast::source_signature::{
    checked_borrowed_parameter_results, checked_static_borrowed_parameter_results,
    set_checked_static_borrowed_parameter_results, validate_published_source_signature,
};
use verum_ast::ty::{ReceiverResultCondition, WherePredicateKind};

const PROVIDER: &str = r#"
    module archive.equalities;
    public type Feed is protocol { type Item; fn read(&mut self) -> Self.Item; };
    public type Source<T> is { value: T };
    implement<T> Source<T> {
        public fn direct<I: Feed<Item = T>>(mut cursor: I) -> T { cursor.read() }
        public fn forwarded<I: Feed<Item = T>>(cursor: I) -> T { pull(cursor) }
        public fn keep_other<I: Feed<Item = T>>(cursor: I, other: T) -> T { other }
    }
    fn pull<I: Feed>(mut cursor: I) -> I.Item { cursor.read() }
"#;

const CLIENT: &str = r#"
    module archive.client;
    mount archive.equalities.{Feed, Source};
    type Number is { value: Int };
    implement Feed for Number { type Item = Int; fn read(&mut self) -> Int { self.value } }
    type Stored is { prior: &Int };
    implement Feed for Stored { type Item = &Int; fn read(&mut self) -> &Int { self.prior } }
    type Inline is { value: Int };
    implement Feed for Inline { type Item = &Int; fn read(&mut self) -> &Int { &self.value } }
"#;

fn checked_provider() -> Module {
    let mut ast = parse(PROVIDER);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let failures = errors(&mut checker, PROVIDER);
    assert!(failures.is_empty(), "{failures:?}");
    checker.commit_resolved_call_targets(&mut ast);
    ast
}

#[test]
fn selected_and_forwarded_static_parameters_reach_independent_importers() {
    let ast = checked_provider();
    let condition = ReceiverResultCondition {
        parameter: 0,
        protocol: "archive.equalities.Feed".into(),
        method: "read".into(),
    };
    for interface_only in [true, false] {
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let module = if interface_only {
            codegen.collect_declaration_interface(&[&ast])
        } else {
            codegen.compile_module(&ast)
        }
        .unwrap();
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let reopened = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        let imported = publish(&reopened).unwrap();
        let implementations = imported
            .inherent_implementations
            .get(&Text::from("archive.equalities.Source"))
            .expect("static constructor's declaring implementation");
        let implementation = implementations.first().unwrap().declaration().unwrap();
        let mut inspected = 0;
        for item in &implementation.items {
            let ImplItemKind::Function(function) = &item.kind else {
                continue;
            };
            let expected = match function.name.as_str() {
                "direct" | "forwarded" => std::slice::from_ref(&condition),
                "keep_other" => &[],
                name => panic!("unexpected static method {name}"),
            };
            assert_eq!(
                checked_static_borrowed_parameter_results(function),
                Some(expected)
            );
            assert!(checked_borrowed_parameter_results(function).is_none());
            assert!(validate_published_source_signature(function, false).is_err());
            let mut invalid = function.clone();
            set_checked_static_borrowed_parameter_results(
                &mut invalid,
                &[ReceiverResultCondition {
                    parameter: 1,
                    ..condition.clone()
                }],
            );
            assert!(validate_published_source_signature(&invalid, true).is_err());
            inspected += 1;
        }
        assert_eq!(inspected, 3);
        for eager in [false, true] {
            for name in ["direct", "forwarded"] {
                for (valid, caller) in [
                    (
                        true,
                        format!("fn run()->Int {{ Source<Int>.{name}(Number{{value:73}}) }}"),
                    ),
                    (
                        true,
                        format!(
                            "fn run(n:&Int)->&Int {{ Source<&Int>.{name}(Stored{{prior:n}}) }}"
                        ),
                    ),
                    (
                        false,
                        format!("fn run()->&Int {{ Source<&Int>.{name}(Inline{{value:73}}) }}"),
                    ),
                    (
                        false,
                        format!(
                            "fn run()->&Int {{ let n=73; Source<&Int>.{name}(Stored{{prior:&n}}) }}"
                        ),
                    ),
                ] {
                    let failures = consumer_errors(&imported, &format!("{CLIENT}{caller}"), eager);
                    if valid {
                        assert!(failures.is_empty(), "{caller}, eager={eager}: {failures:?}");
                    } else {
                        assert!(
                            failures.iter().any(|error| error.starts_with("E312 ")),
                            "{caller}, eager={eager}: {failures:?}"
                        );
                    }
                }
            }
            let ignored = "fn kept(n:&Int)->&Int { Source<&Int>.keep_other(Inline{value:73}, n) }";
            let failures = consumer_errors(&imported, &format!("{CLIENT}{ignored}"), eager);
            assert!(failures.is_empty(), "{failures:?}");
        }
        let mut downgraded = bytes;
        downgraded[6..8].copy_from_slice(&102u16.to_le_bytes());
        let error = verum_vbc::deserialize::deserialize_module_validated(&downgraded).unwrap_err();
        assert!(error.to_string().contains("2.103"), "{error}");
    }
}

#[test]
fn an_older_static_interface_cannot_supply_a_checked_empty_requirement() {
    let mut ast = checked_provider();
    for item in &mut ast.items {
        let verum_ast::ItemKind::Impl(implementation) = &mut item.kind else {
            continue;
        };
        for member in &mut implementation.items {
            let ImplItemKind::Function(function) = &mut member.kind else {
                continue;
            };
            function
                .generic_where_clause
                .as_mut()
                .unwrap()
                .predicates
                .retain(|predicate| {
                    !matches!(
                        predicate.kind,
                        WherePredicateKind::StaticBorrowedParameterResults(_)
                    )
                });
        }
    }
    let module = VbcCodegen::with_config(CodegenConfig::new(OWNER))
        .collect_declaration_interface(&[&ast])
        .unwrap();
    let prior = super::before_consuming_receiver_borrows(&module);
    let mut bytes = verum_vbc::serialize::serialize_module(&prior).unwrap();
    bytes[6..8].copy_from_slice(&102u16.to_le_bytes());
    let previous = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    let error = publish(&previous).unwrap_err();
    assert!(
        error.contains("lacks checked static borrowed parameter-result"),
        "{error}"
    );
}
