use super::{consumer_errors, produce, publish};

#[test]
fn scalar_arguments_use_the_protocol_implementation_published_for_their_type() {
    let provider = r#"
        module archive.equalities;
        public type Code is protocol { fn code(&self) -> Int; };
        public type Coded<T: Code> is { public value: T };
        implement Code for Int { fn code(&self) -> Int { *self } }
    "#;
    let imports = "module archive.client; mount archive.equalities.{Code, Coded};";
    for interface in [false, true] {
        let metadata = publish(&produce(provider, interface)).expect("scalar implementation");
        for eager in [false, true] {
            for client in [
                "fn read(x: Coded<Int>) -> Int { x.value }",
                "fn read<T: Code>(x: Coded<T>) -> T { x.value }",
            ] {
                let issues = consumer_errors(&metadata, &format!("{imports} {client}"), eager);
                assert!(issues.is_empty(), "{client}, eager={eager}: {issues:?}");
            }
            let invalid = format!("{imports} fn read(x: Coded<Bool>) -> Bool {{ x.value }}");
            let issues = consumer_errors(&metadata, &invalid, eager);
            assert!(issues.iter().any(|issue| issue.starts_with("E405")), "{issues:?}");
        }
    }
}
