use super::*;
use verum_ast::decl::ProtocolItemKind;
use verum_ast::source_signature::checked_consumed_results;
use verum_ast::ty::{ConsumedResultCondition, ConsumedResultSubject};

const PROVIDER: &str = r#"
    module archive.equalities;
    public type Sample<T> is Empty | Held(T);
    public type Source is protocol {
        type Item;
        fn step(&mut self) -> Sample<Self.Item>;
        fn two(mut self) -> Bool {
            let first = match self.step() {
                Sample.Held(item) => item,
                Sample.Empty => { return false; }
            };
            match self.step() {
                Sample.Held(second) => { let _items = (first, second); true }
                Sample.Empty => false
            }
        }
    };
    public fn observe<S:Source>(cursor:S)->Bool {cursor.two()}
"#;

const OWNED: &str = r#"
    type Cursor is { value:Int };
    implement Source for Cursor {
        type Item=Int;
        fn step(&mut self)->Sample<Int> { self.value+=1; Sample.Held(self.value) }
    }
"#;
const EXTERNAL: &str = r#"
    type Cursor is { value:&Int };
    implement Source for Cursor {
        type Item=&Int;
        fn step(&mut self)->Sample<&Int> { Sample.Held(self.value) }
    }
"#;
const LENDING: &str = r#"
    type Cursor is { value:Int };
    implement Source for Cursor {
        type Item=&Int;
        fn step(&mut self)->Sample<&Int> { self.value+=1; Sample.Held(&self.value) }
    }
"#;

#[test]
fn retaining_consecutive_items_checks_the_selected_step_for_a_boolean_result() {
    let mut ast = parse(PROVIDER);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let issues = errors(&mut checker, PROVIDER);
    assert!(issues.is_empty(), "{issues:?}");
    checker.commit_resolved_call_targets(&mut ast);

    let overridden = LENDING.replace(
        "type Item=&Int;",
        "type Item=&Int; fn two(self)->Bool { self.value == 1 }",
    );
    let local = format!("{EXTERNAL} fn expired()->Cursor {{ let n=1; Cursor{{value:&n}} }}");
    let cases = [
        ("owned", OWNED, "Cursor{value:1}", None),
        ("external", EXTERNAL, "Cursor{value:&n}", None),
        ("lending", LENDING, "Cursor{value:1}", Some("E312")),
        ("override", overridden.as_str(), "Cursor{value:1}", None),
        ("short", local.as_str(), "expired()", Some("E312")),
    ];
    for interface in [true, false] {
        let mut producer = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let module = if interface {
            producer.collect_declaration_interface(&[&ast])
        } else {
            producer.compile_module(&ast)
        }
        .expect("checked producer");
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let decoded = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        let protocol = decoded
            .types
            .iter()
            .filter_map(|ty| ty.source_declaration.as_ref())
            .find(|ty| ty.name.as_str() == "Source")
            .expect("published Source type");
        let verum_ast::TypeDeclBody::Protocol(protocol) = &protocol.body else {
            panic!("expected Source protocol");
        };
        let method = protocol
            .items
            .iter()
            .find_map(|item| match &item.kind {
                ProtocolItemKind::Function { decl, .. } if decl.name.as_str() == "two" => {
                    Some(decl)
                }
                _ => None,
            })
            .expect("published two method");
        let expected = ConsumedResultCondition {
            subject: ConsumedResultSubject::Receiver,
            protocol: "archive.equalities.Source".into(),
            method: "step".into(),
        };
        assert_eq!(
            checked_consumed_results(method),
            Some([expected].as_slice())
        );
        let metadata = publish(&decoded).unwrap();
        let forward = metadata
            .functions
            .get(&format!("{OWNER}.observe").into())
            .and_then(|entry| entry.source_signature.as_ref())
            .expect("published consuming wrapper");
        let required = ConsumedResultCondition {
            subject: ConsumedResultSubject::Parameter(0),
            protocol: "archive.equalities.Source".into(),
            method: "two".into(),
        };
        assert_eq!(
            checked_consumed_results(forward),
            Some([required].as_slice())
        );
        for eager in [false, true] {
            for (name, implementation, initial, expected) in cases {
                for call in ["cursor.two()", "observe(cursor)"] {
                    let source = format!(
                        "module archive.client; mount archive.equalities.{{Sample,Source,observe}};
                        {implementation} fn use_cursor()->Bool {{ let n=1; let cursor={initial}; {call} }}"
                    );
                    let issues = consumer_errors(&metadata, &source, eager);
                    match expected {
                        None => assert!(issues.is_empty(), "{name} {call}: {issues:?}"),
                        Some(code) => assert!(
                            issues.iter().any(|e| e.starts_with(code)),
                            "{name} {call}: {issues:?}"
                        ),
                    }
                }
            }
        }
    }
}
