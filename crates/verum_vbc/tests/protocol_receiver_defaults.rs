#![cfg(feature = "codegen")]
//! A protocol default belongs to its subject; explicit arguments stay lexical.
use verum_fast_parser::Parser;
use verum_vbc::{
    VbcModule,
    codegen::{CodegenConfig, CodegenResult, VbcCodegen},
};

fn compile(source: &str) -> CodegenResult<VbcModule> {
    let ast = Parser::new(source)
        .parse_module()
        .expect("protocol default grammar");
    VbcCodegen::with_config(CodegenConfig::new("receiver_defaults")).compile_module(&ast)
}

#[test]
fn defaults_materialize_and_call_their_own_protocol_application() {
    let declarations = r#"
        module receiver_defaults;
        type Parcel<T> is { item: T };
        type Supply is protocol { type Item; };
        implement<T> Supply for Parcel<T> { type Item = T; }
        fn singleton<T>(item: T) -> Parcel<T> { Parcel { item } }
        type Sink is { score: Int };
        type Append<T> is protocol {
            fn append<I: Supply<Item=T>>(&mut self, items: I);
            fn measure<I: Supply<Item=T>>(&self, items: I) -> Int;
            fn append_one(&mut self, item: T) { self.append(singleton(item)); }
            fn measure_one(&self, item: T) -> Int { self.measure(singleton(item)) }
        };
    "#;
    let numbers = r#"implement Append<Int> for Sink {
        fn append<I: Supply<Item=Int>>(&mut self, items: I) { self.score += 1; }
        fn measure<I: Supply<Item=Int>>(&self, items: I) { 2 }
    }"#;
    let texts = r#"implement Append<Text> for Sink {
        fn append<I: Supply<Item=Text>>(&mut self, items: I) { self.score += 10; }
        fn measure<I: Supply<Item=Text>>(&self, items: I) { 3 }
    }"#;
    for (first, second) in [(numbers, texts), (texts, numbers)] {
        let source = format!("{declarations} {first} {second} fn main() -> Int {{
            let mut sink = Sink {{ score: 0 }};
            sink.append_one(1);
            sink.append_one(\"data\");
            sink.score * 1000 + sink.measure_one(1) * 100 + sink.measure_one(\"data\")
        }}");
        let module = compile(&source).unwrap();
        let named = |name| module.types.iter().find(|ty| module.get_string(ty.name) == Some(name)).unwrap();
        let protocol = named("Append");
        let slot = protocol.variants.iter()
            .find(|member| module.get_string(member.name) == Some("append_one")).unwrap().tag as usize;
        let ids: verum_common::List<_> = named("Sink").protocols.iter()
            .filter(|row| row.protocol.0 == protocol.id.0).map(|row| row.methods[slot]).collect();
        assert_eq!(ids.len(), 2);
        assert_ne!(ids[0], ids[1]);
        run(module, 11203);
        let mut where_bounds = source.clone();
        for item in ["Int", "Text"] {
            where_bounds = where_bounds.replace(
                &format!("fn append<I: Supply<Item={item}>>(&mut self, items: I)"),
                &format!("fn append<I>(&mut self, items: I) where I: Supply<Item={item}>"),
            );
        }
        run(compile(&where_bounds).unwrap(), 11203);
        let wrong_item = source.replace("self.append(singleton(item))", "self.append(singleton(true))");
        let error = compile(&wrong_item).expect_err("the operand does not implement the required Item");
        assert!(error.to_string().contains("no protocol implementation"), "{error}");
    }
}

fn run(module: VbcModule, expected: i64) {
    let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
    for module in [
        module,
        verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap(),
    ] {
        let entry = module
            .find_function_by_name("receiver_defaults.main")
            .expect("exact entry");
        let result = verum_vbc::interpreter::Interpreter::try_new_validated(module.into()).unwrap()
            .execute_function(entry)
            .expect("selected implementation");
        assert_eq!(result.try_as_i64(), Some(expected));
    }
}

#[test]
fn selected_implementation_defaults_receive_their_own_subject() {
    for application in ["Combines", "Combines<Self>"] {
        let source = format!(
            r#"
            module receiver_defaults;
            type Combines<Rhs = Self> is protocol {{}};
            type Base is protocol {{}};
            type Granted is protocol {{ fn flag(&self) -> Int {{ 73 }} }};
            implement<T: Base + Combines> Granted for T {{}}
            type Cell is {{ value: Int }};
            implement {application} for Cell {{}}
            implement Base for Cell {{}}
            fn main() -> Int {{ Cell {{ value: 7 }}.flag() }}
        "#
        );
        run(compile(&source).unwrap(), 73);
    }
}

#[test]
fn a_bound_default_and_an_explicit_self_argument_have_distinct_owners() {
    for shape in [
        "Self",
        "(Self, Self)",
        "&Self",
        "Envelope<Self>",
        "fn<R>(Self, R) -> Self",
        "fn<T>(Self, T) -> Self",
    ] {
        let chained = shape.replace("Self", "Carrier");
        for explicit_self in [false, true] {
            for evidence_is_receiver in [false, true] {
                let bound = if explicit_self {
                    format!("Check<Self, {shape}>")
                } else {
                    "Check".into()
                };
                let carrier = if evidence_is_receiver {
                    "Wrapper<Argument>"
                } else {
                    "Argument"
                };
                let evidence = shape.replace("Self", carrier);
                let granted = explicit_self == evidence_is_receiver;
                let action = if granted {
                    "wrapper.flag()"
                } else {
                    "wrapper.value"
                };
                let source = format!(
                    r#"
                module receiver_defaults;
                type Envelope<T> is {{ value: () }};
                type Check<Carrier = Self, Rhs = {chained}> is protocol {{}};
                type Start is protocol {{}};
                type Base is protocol {{}};
                type Granted is protocol {{ fn flag(&self) -> Int {{ 73 }} }};
                implement<X: Start + Base> Granted for X {{}}
                type Argument is ();
                type Wrapper<T> is {{ value: Int }};
                implement<T: {bound}> Base for Wrapper<T> {{}}
                implement Check<{carrier}, {evidence}> for Argument {{}}
                implement Start for Wrapper<Argument> {{}}
                fn main() -> Int {{
                    let wrapper: Wrapper<Argument> = Wrapper {{ value: 7 }};
                    {action}
                }}
            "#
                );
                let module = compile(&source).unwrap_or_else(|error| panic!("shape={shape}, explicit={explicit_self}, receiver_evidence={evidence_is_receiver}: {error:?}"));
                assert_eq!(
                    module.functions.iter().any(|function| module
                        .get_string(function.name)
                        .is_some_and(|name| name.ends_with("Wrapper.flag"))),
                    granted
                );
                run(module, if granted { 73 } else { 7 });
            }
        }
    }
}

#[test]
fn actual_add_default_is_used_when_proving_a_blanket_requirement() {
    let source = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../core/base/protocols.vr"
    ))
    .unwrap();
    let parsed = Parser::new(&source).parse_module().unwrap();
    let add = parsed
        .items
        .iter()
        .find(|item| {
            matches!(&item.kind,
        verum_ast::ItemKind::Type(declaration) if declaration.name.name == "Add")
        })
        .unwrap();
    // Copy the actual declaration verbatim into a minimal dependency tree;
    // the ordinary source compiler owns all registration/default-body phases.
    // This is separate from the unchanged full-stdlib source qualification.
    // Item spans begin at `type`; retain the original visibility prefix too.
    let start = source[..add.span.start as usize]
        .rfind('\n')
        .map_or(0, |offset| offset + 1);
    let provider_source = format!(
        "module core.base.protocols;\n{}",
        &source[start..add.span.end as usize]
    );
    let provider = Parser::new(&provider_source).parse_module().unwrap();
    let verum_ast::ItemKind::Type(original) = &add.kind else {
        unreachable!()
    };
    let reproduced = provider
        .items
        .iter()
        .find_map(|item| match &item.kind {
            verum_ast::ItemKind::Type(declaration)
                if declaration.name.name == original.name.name =>
            {
                Some(declaration)
            }
            _ => None,
        })
        .unwrap();
    assert_eq!(reproduced.visibility, original.visibility);
    let directory = tempfile::tempdir().unwrap();
    let core = directory.path().join("core");
    std::fs::create_dir_all(core.join("base")).unwrap();
    std::fs::write(core.join("mod.vr"), "module core;").unwrap();
    std::fs::write(core.join("base/mod.vr"), "module core.base;").unwrap();
    std::fs::write(core.join("base/protocols.vr"), provider_source).unwrap();
    for exact in [false, true] {
        let protocol = if exact { "Add" } else { "Add<Int>" };
        let rhs = if exact { "Cell" } else { "Int" };
        let action = if exact { "cell.flag()" } else { "cell.value" };
        let client = format!(
            r#"
            module receiver_defaults;
            mount core.base.protocols.Add;
            type Base is protocol {{}};
            type Granted is protocol {{ fn flag(&self) -> Int {{ 73 }} }};
            implement<T: Base + Add> Granted for T {{}}
            type Cell is {{ value: Int }};
            implement {protocol} for Cell {{
                type Output = Cell;
                fn add(self, rhs: {rhs}) -> Cell {{ self }}
            }}
            implement Base for Cell {{}}
            fn main() -> Int {{ let cell = Cell {{ value: 7 }}; {action} }}
        "#
        );
        let path = directory.path().join("probe.vr");
        std::fs::write(&path, &client).unwrap();
        let client = Parser::new(&client).parse_module().unwrap();
        let module = VbcCodegen::with_config(CodegenConfig::new("receiver_defaults"))
            .compile_module_with_mounts(&client, path.to_str().unwrap(), core.to_str().unwrap())
            .unwrap_or_else(|error| panic!("exact={exact}: {error:?}"));
        run(module, if exact { 73 } else { 7 });
    }
}

#[test]
fn associated_member_calls_use_their_declaring_protocol() {
    let source = include_str!("fixtures/associated_member_receiver.vr");
    run(compile(source).unwrap(), 0);

    let unbounded = source.replace("type Failure: Render;", "type Failure;");
    let error = compile(&unbounded).expect_err("a method name does not establish a bound");
    assert!(error.to_string().contains("no declared protocol method"), "{error}");

    let other = "type OtherRender is protocol { fn status(self) -> Int; }; type Source is protocol";
    let ambiguous = source.replace("type Source is protocol", other)
        .replace("type Failure: Render;", "type Failure: Render + OtherRender;");
    let error = compile(&ambiguous).expect_err("two declarations provide the same method");
    assert!(error.to_string().contains("ambiguous protocol method"), "{error}");
}

#[test]
fn concrete_default_and_inherent_overload_retain_distinct_source_bodies() {
    let definitions = r#"module receiver_defaults;
        type Device is { n:Int };
        type Pollable is protocol {
            fn await_value(&self, amount: Int, limit: Int) -> Int;
            fn poll(&self) -> Int { self.await_value(1, 2) }
        };
    "#;
    let inherent = r#"implement Device {
        fn await_value(&self, ticks: Int) -> Int { self.n + ticks }
    }"#;
    let implementation = r#"implement Pollable for Device {
        fn await_value(&self, amount: Int, limit: Int) -> Int { self.n + amount + limit }
    }"#;
    for (first, second) in [(inherent, implementation), (implementation, inherent)] {
        let source = format!(
            "{definitions} {first} {second}
        fn main() -> Int {{
            let device = Device {{ n: 4 }};
            device.poll() * 10 + device.await_value(5)
        }}"
        );
        run(compile(&source).expect("selected nominal methods"), 79);
        let bad = source.replace("self.await_value(1, 2)", "self.await_value(1, 2, 3)");
        let error = compile(&bad).unwrap_err().to_string();
        assert!(
            error.contains("await_value") && error.contains("in inherited default"),
            "{error}"
        );
    }
}

#[test]
fn wrong_owner_or_static_sibling_cannot_satisfy_a_missing_instance_arity() {
    let source = r#"module receiver_defaults;
        type Device is { n:Int };
        type Other is { n:Int };
        implement Device {
            fn await_value(&self, amount: Int) -> Int { self.n + amount }
            fn await_value(a:Int,b:Int,c:Int)->Int { a + b + c }
        }
        implement Other {
            fn await_value(&self, amount:Int, limit:Int) -> Int { self.n + amount + limit }
        }
        fn main() -> Int { Device { n:4 }.await_value(1,2) }
    "#;
    let error = compile(source).unwrap_err().to_string();
    assert!(error.contains("await_value"), "{error}");
}
