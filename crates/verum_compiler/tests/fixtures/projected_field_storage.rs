use super::*;

#[test]
fn an_imported_projected_field_uses_its_declared_protocol_for_stored_loans() {
    let source = r#"
        module archive.equalities;
        public type Values is protocol { type Item; };
        public type References is protocol { type Item; };
        public type Cached<I: Values> is { public stored: I.Item };
        public type RefCache<I: References> is { public stored: I.Item };
    "#;
    let mut ast = parse(source);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let issues = errors(&mut checker, source);
    assert!(issues.is_empty(), "{issues:?}");
    checker.commit_resolved_call_targets(&mut ast);
    for interface in [true, false] {
        let mut producer = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let module = if interface {
            producer.collect_declaration_interface(&[&ast]).unwrap()
        } else {
            producer.compile_module(&ast).unwrap()
        };
        let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
        let decoded = verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap();
        let metadata = publish(&decoded).unwrap();
        let owned = "implement Values for Binder { type Item = Int; }";
        let borrowed = "implement References for Binder { type Item = &Int; }";
        for implementations in [format!("{owned} {borrowed}"), format!("{borrowed} {owned}")] {
            let client = format!("module archive.client; mount archive.equalities.{{Values, References, Cached, RefCache}}; type Binder is {{ flag: Bool }}; {implementations}");
            for eager in [false, true] {
                for (parameters, storage, closed) in [
                    ("", "Cached<Binder>", true),
                    ("", "RefCache<Binder>", false),
                    ("<I: Values>", "Cached<I>", false),
                ] {
                    let source = format!("{client} fn keep{parameters}(mut state: {storage}, alter: fn(&mut {storage})) -> {storage} {{ alter(&mut state); state }}");
                    let issues = consumer_errors(&metadata, &source, eager);
                    if closed {
                        assert!(issues.is_empty(), "{storage} {eager} {interface}: {issues:?}");
                    } else {
                        assert!(issues.iter().any(|issue| issue.starts_with("E312") && issue.contains("state")), "{storage} {eager} {interface}: {issues:?}");
                    }
                }
            }
        }
    }
}
