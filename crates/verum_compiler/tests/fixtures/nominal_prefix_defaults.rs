use super::*;

#[test]
fn independent_nominal_defaults_follow_the_previous_arguments_and_declared_family() {
    let source = r#"
        module archive.equalities;
        public type Boxed<T> is { public value: T };
        public type Packet<A, B = Boxed<A>, C = B> is { public first: A, public second: B, public third: C };
        public type First is protocol { type Item; };
        public type Other is protocol { type Item; };
        public type Selected<S: First, V = S.Item> is { public source: S, public value: V };
        public type Two<L: First, R: Other, A = L.Item, B = R.Item> is { public left: A, public right: B };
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
        for eager in [false, true] {
            for order in [false, true] {
                let good = "implement First for Probe { type Item = Int; }";
                let other = "implement Other for Probe { type Item = Bool; }";
                let implementations = if order {
                    format!("{good} {other}")
                } else {
                    format!("{other} {good}")
                };
                let main = format!(
                    "module archive.client; mount archive.equalities.{{Boxed, Packet, First, Other, Selected, Two}}; type Probe is (); {implementations}"
                );
                for (name, client, refusal) in [
                    (
                        "dependent prefix",
                        "fn read(p:Packet<Int>)->Int { p.third.value }",
                        false,
                    ),
                    (
                        "explicit prefix",
                        "fn read(p:Packet<Int,Bool>)->Bool { p.third }",
                        false,
                    ),
                    (
                        "original domain",
                        "fn read(p:Selected<Probe>)->Int { p.value }",
                        false,
                    ),
                    (
                        "same actual receiver",
                        "fn read(p:Two<Probe,Probe>)->Int { if p.right { p.left } else { 0 } }",
                        false,
                    ),
                    (
                        "incompatible family",
                        "fn read(p:Selected<Probe>)->Bool { p.value }",
                        true,
                    ),
                    (
                        "unrelated binder",
                        "fn read<A>(p:Packet<Int>)->A { p.third.value }",
                        true,
                    ),
                ] {
                    let problems = consumer_errors(&metadata, &format!("{main} {client}"), eager);
                    if refusal {
                        assert!(
                            problems.iter().any(|issue| issue.starts_with("E400")),
                            "{name}: {problems:?}"
                        );
                    } else {
                        assert!(problems.is_empty(), "{name}: {problems:?}");
                    }
                }
            }
        }
    }
}
