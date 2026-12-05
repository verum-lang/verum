use super::*;
use verum_ast::source_signature::checked_borrowed_parameter_results;
use verum_ast::ty::ReceiverResultCondition;

const PAIRS: &str = r#"
    module archive.equalities;
    public type Step<T> is Empty | Yield(T);
    public type Feed is protocol {
        type Item;
        fn read(&mut self) -> Step<Self.Item>;
    };
    public type Number is { count: Int };
    public type Saved is { value: Step<&Int> };
    implement Number {
        fn add(&mut self, item: Int) { self.count += item; }
        fn ignore(&mut self, item: &Int) {}
    }
    implement Saved {
        fn put(&mut self, item: &Int) { self.value = Step.Yield(item); }
    }
    public fn split<I: Feed<Item = (Int, &Int)>>(mut cursor: I) -> (Number, Saved) {
        let mut numbers = Number { count: 0 };
        let mut saved = Saved { value: Step.Empty };
        while let Step.Yield((a, b)) = cursor.read() {
            numbers.add(a);
            saved.put(b);
        }
        (numbers, saved)
    }
    public fn discard<I: Feed<Item = (&Int, &Int)>>(mut cursor: I) -> (Number, Number) {
        let mut first = Number { count: 0 };
        let mut second = Number { count: 0 };
        while let Step.Yield((a, b)) = cursor.read() {
            first.ignore(a);
            second.ignore(b);
        }
        (first, second)
    }
"#;

#[test]
fn publishing_tuple_accumulators_keeps_the_selected_source_requirement() {
    let mut ast = parse(PAIRS);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let issues = errors(&mut checker, PAIRS);
    assert!(issues.is_empty(), "{issues:?}");
    checker.commit_resolved_call_targets(&mut ast);

    let requirement = ReceiverResultCondition {
        parameter: 0,
        protocol: "archive.equalities.Feed".into(),
        method: "read".into(),
    };
    for interface in [true, false] {
        let mut producer = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let program = if interface {
            producer.collect_declaration_interface(&[&ast])
        } else {
            producer.compile_module(&ast)
        }
        .expect("checked tuple accumulator");
        let bytes = verum_vbc::serialize::serialize_module(&program).unwrap();
        let decoded = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        let metadata = publish(&decoded).unwrap();
        for (name, expected) in [
            ("split", std::slice::from_ref(&requirement)),
            ("discard", &[][..]),
        ] {
            let header = metadata
                .functions
                .get(&format!("{OWNER}.{name}").into())
                .and_then(|entry| entry.source_signature.as_ref())
                .unwrap();
            assert_eq!(
                checked_borrowed_parameter_results(header),
                Some(expected),
                "{name}"
            );
        }
        let common = r#"
          mount archive.equalities.{split, discard, Feed, Number, Saved, Step};
          type External is { value: &Int };
          type Inline is { n: Int };
          type Both is { n: Int };
          implement Feed for External {
              type Item = (Int, &Int);
              fn read(&mut self) -> Step<(Int,&Int)> { Step.Yield((2,self.value)) }
          }
          implement Feed for Inline {
              type Item = (Int, &Int);
              fn read(&mut self) -> Step<(Int,&Int)> { Step.Yield((2,&self.n)) }
          }
          implement Feed for Both {
              type Item = (&Int, &Int);
              fn read(&mut self) -> Step<(&Int,&Int)> { Step.Yield((&self.n,&self.n)) }
          }
        "#;
        for eager in [false, true] {
            for (valid, caller) in [
                (
                    true,
                    "fn run(x:&Int)->(Number,Saved) { split(External{value:x}) }",
                ),
                (false, "fn run()->(Number,Saved) { split(Inline{n:12}) }"),
                (
                    false,
                    "fn run()->(Number,Saved) { let x=12; split(External{value:&x}) }",
                ),
                (true, "fn run()->(Number,Number) { discard(Both{n:12}) }"),
            ] {
                let failures = consumer_errors(&metadata, &format!("{common}{caller}"), eager);
                if valid {
                    assert!(failures.is_empty(), "{caller} {eager}: {failures:?}");
                } else {
                    assert!(
                        failures.iter().any(|err| err.starts_with("E312")),
                        "{caller} {eager}: {failures:?}"
                    );
                }
            }
        }
    }
}
