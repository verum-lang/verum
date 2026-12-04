use super::*;

const PROVIDER: &str = r#"
    module archive.equalities;
    public type Marked is protocol {};
    public type Produce is protocol {
        type Output;
        fn produce(self) -> Self.Output;
    };
    implement<T: Marked> Produce for T {
        type Output = T;
        fn produce(self) -> T { self }
    }
    public type Other is protocol { type Output; };
    public type Mapper is protocol {
        fn transform<U: Produce, F: fn(Int) -> U>(self, callback: F) -> U.Output {
            callback(73).produce()
        }
    };
"#;

#[test]
fn a_callback_selects_its_method_result_before_the_associated_family_is_applied() {
    let mut ast = parse(PROVIDER);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let provider_issues = errors(&mut checker, PROVIDER);
    assert!(provider_issues.is_empty(), "{provider_issues:?}");
    checker.commit_resolved_call_targets(&mut ast);

    let produce = "implement Produce for Input { type Output = Answer;
        fn produce(self) -> Answer { Answer { n: self.n } } }";
    let other = "implement Other for Input { type Output = Bool; }";
    let head = r#"module archive.client;
        mount archive.equalities.{Mapper, Other, Produce};
        type Answer is { n: Int };
        type Input is { n: Int };
        type Host is { seed: Int };
        implement Mapper for Host {}
        fn make(n: Int) -> Input { Input { n } }
    "#;
    for interface in [true, false] {
        let mut producer = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let module = if interface {
            producer.collect_declaration_interface(&[&ast]).unwrap()
        } else {
            producer.compile_module(&ast).unwrap()
        };
        let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
        let validated = verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap();
        let metadata = publish(&validated).unwrap();
        for eager in [false, true] {
            for implementations in [format!("{produce} {other}"), format!("{other} {produce}")] {
                for (client, expected) in [
                    (
                        "fn read()->Int { let answer=Host { seed:1 }.transform(make); answer.n }",
                        None,
                    ),
                    (
                        "fn wrong()->Bool { Host { seed:1 }.transform(make) }",
                        Some("E400"),
                    ),
                    (
                        "fn wrong<A>()->A { Host { seed:1 }.transform(make) }",
                        Some("E400"),
                    ),
                ] {
                    let source = format!("{head} {implementations} {client}");
                    let issues = consumer_errors(&metadata, &source, eager);
                    match expected {
                        None => assert!(issues.is_empty(), "{client}: {issues:?}"),
                        Some(code) => assert!(
                            issues.iter().any(|issue| issue.starts_with(code)),
                            "{client}: {issues:?}"
                        ),
                    }
                }
            }
        }
    }
}
