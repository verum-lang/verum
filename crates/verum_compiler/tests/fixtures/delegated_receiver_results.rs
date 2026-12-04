use super::*;
const PROVIDER: &str = r#"
module archive.equalities;
public type Source is protocol {
    type Item;
    fn step(&mut self)->Self.Item;
    fn finish<B,F:fn(B,Self.Item)->B>(mut self, initial:B, join:F)->B {
        join(initial,self.step())
    }
    fn keep<B,F:fn(B,Self.Item)->B>(self, initial:B, join:F)->B { initial }
};
public type Driver is protocol {
    type Item;
    fn apply<B,F:fn(B,Self.Item)->B>(self, initial:B, join:F)->B;
    fn preserve<B,F:fn(B,Self.Item)->B>(self, initial:B, join:F)->B;
};
public type Wrap<W> is { public inner:W };
implement<I:Source> Driver for Wrap<I> {
    type Item=I.Item;
    fn apply<B,F:fn(B,I.Item)->B>(self, initial:B, join:F)->B {
        self.inner.finish(initial,join)
    }
    fn preserve<B,F:fn(B,I.Item)->B>(self, initial:B, join:F)->B {
        self.inner.keep(initial,join)
    }
}
"#;
const CLIENT_PREFIX: &str = "module archive.client; mount archive.equalities.{Source,Driver,Wrap};";
const NUMBER: &str = r#"
    type Cursor is { value:Int };
    implement Source for Cursor {
        type Item=Int;
        fn step(&mut self)->Int { self.value }
    }
    fn add(first:Int,last:Int)->Int {first+last}
    fn run()->Int { Wrap{inner:Cursor{value:3}}.apply(70,add) }
"#;
const EXTERNAL: &str = r#"
    type Cursor is { value:&Int };
    implement Source for Cursor {
        type Item=&Int;
        fn step(&mut self)->&Int { self.value }
    }
    fn last(_first:&Int,second:&Int)->&Int { second }
    fn run(outside:&Int)->&Int { Wrap{inner:Cursor{value:outside}}.apply(outside,last) }
"#;
const LENDING: &str = r#"
    type Cursor is { value:Int };
    implement Source for Cursor {
        type Item=&Int;
        fn step(&mut self)->&Int { &self.value }
    }
    fn last(_first:&Int,second:&Int)->&Int { second }
    fn run(outside:&Int)->&Int { Wrap{inner:Cursor{value:7}}.apply(outside,last) }
"#;
fn check_delegated_header(decoded: &VbcModule) {
    use verum_ast::source_implementation::AssociatedImplementationSource;
    use verum_ast::source_signature::{
        DelegatedReceiverResult, checked_delegated_results, set_checked_delegated_results,
    };
    use verum_ast::ty::WherePredicateKind;
    let required = |name: &str, selected: &str| DelegatedReceiverResult {
        method: name.into(),
        receiver_parameter: 0,
        protocol: "archive.equalities.Source".into(),
        selected_method: selected.into(),
        arguments: 2,
    };
    let expected = [required("apply", "finish"), required("preserve", "keep")];
    let mut missing = decoded.clone();
    let mut found = 0;
    for desc in &mut missing.types {
        for implementation in &mut desc.protocols {
            let Some(source) = &implementation.source_implementation else {
                continue;
            };
            let mut declaration = source.declaration().unwrap();
            let Some(rows) = checked_delegated_results(&declaration) else {
                continue;
            };
            assert_eq!(rows, expected.as_slice());
            let mut wrong_slot = expected[0].clone();
            wrong_slot.receiver_parameter = 2;
            let mut wrong_arity = expected[0].clone();
            wrong_arity.arguments = 1;
            let absent = required("absent", "finish");
            for forged in [wrong_slot, wrong_arity, absent] {
                let mut bad = declaration.clone();
                set_checked_delegated_results(&mut bad, List::from_single(forged));
                assert!(AssociatedImplementationSource::new(OWNER.into(), &bad).is_err());
            }
            let mut duplicate = declaration.clone();
            let clause = duplicate.generic_where_clause.as_mut().unwrap();
            let claimed = clause
                .predicates
                .iter()
                .find(|p| matches!(&p.kind, WherePredicateKind::DelegatedReceiverResults(_)))
                .unwrap()
                .clone();
            clause.predicates.push(claimed);
            assert!(AssociatedImplementationSource::new(OWNER.into(), &duplicate).is_err());
            declaration
                .generic_where_clause
                .as_mut()
                .unwrap()
                .predicates
                .retain(|p| !matches!(&p.kind, WherePredicateKind::DelegatedReceiverResults(_)));
            implementation.source_implementation = Some(
                AssociatedImplementationSource::new(source.origin_module().into(), &declaration)
                    .unwrap(),
            );
            found += 1;
        }
    }
    assert_eq!(found, 1);
    assert!(publish(&missing).unwrap_err().contains("delegated results"));
}
#[test]
fn consuming_a_field_checks_the_selected_inner_method() {
    let mut ast = parse(PROVIDER);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let issues = errors(&mut checker, PROVIDER);
    assert!(issues.is_empty());
    checker.commit_resolved_call_targets(&mut ast);
    let overridden = LENDING.replace(
        "type Item=&Int;",
        "type Item=&Int; fn finish<B,F:fn(B,Self.Item)->B>(self,initial:B,join:F)->B {initial}",
    );
    let expired = EXTERNAL.replace(
        "Wrap{inner:Cursor{value:outside}}.apply(outside,last)",
        "let local=9; Wrap{inner:Cursor{value:&local}}.apply(outside,last)",
    );
    let distinct = LENDING.replace(".apply(outside,last)", ".preserve(outside,last)");
    let wrong = NUMBER.replace("implement Source for Cursor", "type Other is protocol { type Item; fn step(&mut self)->Self.Item; }; implement Other for Cursor");
    let cases = [
        ("owned", NUMBER, true),
        ("external", EXTERNAL, true),
        ("inline", LENDING, false),
        ("override", overridden.as_str(), true),
        ("expired", expired.as_str(), false),
        ("different_member", distinct.as_str(), true),
        ("wrong_protocol", wrong.as_str(), false),
    ];
    for (name, client, valid) in cases {
        let client = client.replace("archive.client", "archive.equalities");
        let combined = format!("{PROVIDER}\n{client}");
        let mut checker = TypeChecker::with_minimal_context();
        checker.register_primitives();
        checker.set_current_module_path(OWNER);
        let issues = errors(&mut checker, &combined);
        assert_eq!(issues.is_empty(), valid, "source {name}: {issues:?}");
        if !valid && name != "wrong_protocol" {
            assert!(
                issues.iter().any(|message| message.starts_with("E312")),
                "{name}: {issues:?}"
            );
        }
    }
    for interface in [true, false] {
        let mut producer = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let module = if interface {
            producer.collect_declaration_interface(&[&ast])
        } else {
            producer.compile_module(&ast)
        }
        .unwrap();
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let decoded = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        check_delegated_header(&decoded);
        let meta = publish(&decoded).unwrap();
        for eager in [false, true] {
            for (name, client, valid) in cases {
                let program = format!("{CLIENT_PREFIX} {client}");
                let issues = consumer_errors(&meta, &program, eager);
                assert_eq!(
                    issues.is_empty(),
                    valid,
                    "interface={interface} eager={eager} {name}: {issues:?}"
                );
                if !valid && name != "wrong_protocol" {
                    assert!(
                        issues.iter().any(|message| message.starts_with("E312")),
                        "{name}: {issues:?}"
                    );
                }
            }
        }
    }
}

const NOMINAL_FREE: &str = r#"
    module archive.equalities;
    public type Source is protocol { fn read(&self)->Int; };
    public type Holder<T> is { public value:T };
    public fn observe<T:Source>(holder:Holder<T>)->Int { 42 }
"#;

#[test]
fn bounded_nominal_inputs_require_the_delegated_result_version() {
    let mut ast = parse(NOMINAL_FREE);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    assert!(errors(&mut checker, NOMINAL_FREE).is_empty());
    checker.commit_resolved_call_targets(&mut ast);
    for interface in [true, false] {
        let mut cg = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let module = if interface {
            cg.collect_declaration_interface(&[&ast])
        } else {
            cg.compile_module(&ast)
        }
        .unwrap();
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let decoded = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        let declaration = decoded
            .functions
            .iter()
            .filter_map(|f| f.source_signature.as_ref())
            .find(|s| s.name.as_str() == "observe")
            .unwrap();
        let attests =
            verum_ast::source_signature::has_checked_consumed_receiver_borrows(declaration);
        assert!(attests);
        let mut earlier = bytes;
        earlier[6..8].copy_from_slice(&117u16.to_le_bytes());
        let error = verum_vbc::deserialize::deserialize_module_validated(&earlier).unwrap_err();
        assert!(error.to_string().contains("require VBC 2.118"), "{error}");
        assert!(publish(&decoded).is_ok());
    }
}
