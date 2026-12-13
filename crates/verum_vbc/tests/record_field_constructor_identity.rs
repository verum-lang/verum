#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::interpreter::Interpreter;

fn run(source: &str) -> i64 {
    let ast = Parser::new(source).parse_module().expect("parse");
    run_module(&ast)
}

fn run_module(ast: &verum_ast::Module) -> i64 {
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("codec"));
    let module = codegen.compile_module(ast).expect("declared field owner resolves");
    execute(module)
}

fn run_with_result(source: &str) -> i64 {
    use verum_ast::ItemKind;
    use verum_vbc::codegen::ItemFailurePolicy;

    let mut provider = Parser::new(include_str!("../../../core/base/result.vr"))
        .parse_module().unwrap();
    provider.items.retain(|item| matches!(&item.kind, ItemKind::Module(m) if m.items.is_none())
        || item.kind.type_or_protocol_name().is_some_and(|n| n.as_str() == "Result"));
    let client = Parser::new(source).parse_module().unwrap();
    let units = [&provider, &client];
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new(""));
    codegen.initialize();
    codegen.collect_unit_declarations(&units).unwrap();
    codegen.resolve_pending_imports();
    codegen.compile_unit_items(&units, ItemFailurePolicy::Strict).unwrap();
    execute(codegen.finalize_module().unwrap())
}

fn execute(module: verum_vbc::VbcModule) -> i64 {
    let module = verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(&module).unwrap(),
    )
    .unwrap();
    let entry = module
        .functions
        .iter()
        .find(|f| {
            module
                .get_string(f.name)
                .is_some_and(|name| name.ends_with(".probe"))
        })
        .expect("probe")
        .id;
    Interpreter::new(Arc::new(module))
        .execute_function(entry)
        .expect("execute")
        .as_i64()
}

#[test]
fn mounted_unit_constructor_owns_an_empty_affine_payload() {
    use verum_ast::ItemKind;
    use verum_vbc::codegen::ItemFailurePolicy;

    let mut maybe = Parser::new(include_str!("../../../core/base/maybe.vr"))
        .parse_module().unwrap();
    maybe.items.retain(|item| matches!(&item.kind, ItemKind::Module(module) if module.items.is_none())
        || item.kind.type_or_protocol_name().is_some_and(|name| name.as_str() == "Maybe"));
    let facade = Parser::new("module core.base; public mount core.base.maybe.Maybe;")
        .parse_module().unwrap();
    for mount in ["core.base.maybe.Maybe", "core.base.Maybe"] {
        let source = format!(r#"
            module client;
            mount {mount};
            type affine Ticket is {{ value: Int }};
            type Holder is {{ choice: Maybe<Ticket> }};
            fn probe() -> Int {{
                let holder = Holder {{ choice: Maybe.None }};
                match holder.choice {{ Maybe.None => 73, Maybe.Some(_) => 0 }}
            }}
        "#);
        let compile = |source: &str| {
            let client = Parser::new(source).parse_module().unwrap();
            let units = [&maybe, &facade, &client];
            let mut generator = VbcCodegen::with_config(CodegenConfig::new(""));
            generator.initialize();
            generator.collect_unit_declarations(&units)?;
            generator.resolve_pending_imports();
            generator.compile_unit_items(&units, ItemFailurePolicy::Strict)?;
            generator.finalize_module()
        };
        let module = compile(&source).expect("fresh empty variant");
        let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
        for module in [module, verum_vbc::deserialize::deserialize_module(&wire).unwrap()] {
            let probe = module.find_function_by_name("client.probe").unwrap();
            assert_eq!(Interpreter::new(Arc::new(module)).execute_function(probe).unwrap().try_as_i64(), Some(73));
        }

        let shadow = format!("{source}
            type Source is {{ None: Maybe<Ticket> }};
            fn copy(Maybe: &Source) -> Holder {{ Holder {{ choice: Maybe.None }} }}");
        let error = compile(&shadow).expect_err("a shadowing value owns its field");
        assert!(error.to_string().contains("exclusive borrowed owner"), "{mount}: {error}");
    }
}

#[test]
fn record_field_owns_bare_unit_constructor_in_a_named_module() {
    for types in [
        "type ErrorKind is InvalidByte | InvalidLength; type Other is InvalidLength | Valid;",
        "type Other is InvalidLength | Valid; type ErrorKind is InvalidByte | InvalidLength;",
    ] {
        assert_eq!(
            run_with_result(&format!(
                r#"
module codec;
mount core.base.result.Result;
{types}
type Error is {{ kind: ErrorKind }};
fn make() -> Result<Int, Error> {{ Result.Err(Error {{ kind: InvalidLength }}) }}
fn probe() -> Int {{
    match make() {{
        Result.Err(error) => match error.kind {{ ErrorKind.InvalidLength => 42, _ => -1 }},
        _ => -2,
    }}
}}
"#
            )),
            42
        );
    }
}

#[test]
fn record_field_owns_bare_tuple_constructor_in_a_named_module() {
    assert_eq!(
        run(r#"
module codec;
type ErrorKind is InvalidByte | InvalidLength(Int);
type Other is InvalidLength(Int) | Valid;
type Error is { kind: ErrorKind };
fn probe() -> Int {
    let error = Error { kind: InvalidLength(42) };
    match error.kind { ErrorKind.InvalidLength(value) => value, _ => -1 }
}
"#),
        42
    );
}

#[test]
fn qualified_record_field_does_not_select_another_modules_same_leaf_sum() {
    assert_eq!(
        run(r#"
module codec;
module alpha {
    public type Kind is Padding | InvalidLength;
    public type Error is { public kind: Kind };
    public fn make() -> Error { Error { kind: InvalidLength } }
}
module beta {
    public type Kind is InvalidLength | Padding;
    public type Error is { public kind: Kind };
    public fn make() -> Error { Error { kind: InvalidLength } }
}
fn probe() -> Int {
    let a = alpha.make();
    let b = beta.make();
    let first = match a.kind { alpha.Kind.InvalidLength => 40, _ => -100 };
    first + match b.kind { beta.Kind.InvalidLength => 2, _ => -100 }
}
"#),
        42
    );
}

#[test]
fn a_bound_generic_operand_selects_the_declared_record_variant_and_checks_its_fields() {
    let definitions = r#"
type Command is Stop { ack: Int } | Open;
type Pipe<T> is { initial: T };
implement<T> Pipe<T> { fn send(&self, value: T) -> T { value } }
"#;
    let positive = format!(r#"{definitions}
fn probe() -> Int {{
    let pipe: Pipe<Command> = Pipe {{ initial: Command.Open }};
    match pipe.send(Stop {{ ack: 73 }}) {{ Command.Stop {{ ack }} => ack, _ => 0 }}
}}
"#);
    assert_eq!(run(&positive), 73);

    for (other, argument) in [
        ("", "Command.Stop { ack: false }"),
        ("type Other is Stop { ack: Int } | Closed;", "Other.Stop { ack: 73 }"),
    ] {
        let source = format!(r#"{definitions}
{other}
fn probe() -> Command {{
    let pipe: Pipe<Command> = Pipe {{ initial: Command.Open }};
    pipe.send({argument})
}}
"#);
        let ast = Parser::new(&source).parse_module().unwrap();
        let error = VbcCodegen::with_config(CodegenConfig::new("codec").with_strict_codegen())
            .compile_module(&ast).expect_err("operand must match the selected nominal and its fields");
        assert!(error.to_string().contains("source argument evidence"), "{argument}: {error}");
    }
}

#[test]
fn nested_named_constructor_operands_keep_the_selected_field_and_value() {
    for constructor in [
        "Envelope(item: Leaf(value: 7))",
        "Envelope<Leaf>(item: Leaf(value: 7))",
        "Envelope(Leaf(7))",
    ] {
        let source = format!(
            r#"
module codec;
type Leaf is {{ value: Int }};
type Envelope<T> is {{ item: T }};
fn supply() -> Envelope<Leaf> {{ {constructor} }}
fn probe() -> Int {{
    let envelope = supply();
    envelope.item.value
}}
"#
        );
        assert_eq!(run(&source), 7, "{constructor}");
    }

    assert_eq!(
        run(r#"
module codec;
type Leaf is { value: Int, code: Int };
type Envelope<T> is { item: T, extra: Int };
fn supply() -> Envelope<Leaf> {
    Envelope(extra: 3, item: Leaf(code: 5, value: 7))
}
fn probe() -> Int {
    let envelope = supply();
    envelope.item.value * 100 + envelope.item.code * 10 + envelope.extra
}
"#),
        753
    );
}

#[test]
fn named_constructor_labels_cannot_certify_values_or_change_the_selected_nominal() {
    let failure = |constructor: &str| {
        let source = format!(
            r#"
module codec;
type Leaf is {{ value: Int }};
type Other is {{ value: Int }};
type Envelope<T> is {{ item: T }};
fn supply() -> Envelope<Leaf> {{ {constructor} }}
"#
        );
        let ast = Parser::new(&source)
            .parse_module()
            .expect("parse constructor");
        VbcCodegen::with_config(CodegenConfig::new("codec").with_strict_codegen())
            .compile_module(&ast)
            .expect_err("invalid constructor must fail before emission")
            .to_string()
    };
    for constructor in [
        "Envelope(item: Other(value: 7))",
        "Envelope(item: Leaf(value: false))",
        "Envelope(item: Leaf(other: 7))",
        "Envelope(item: Leaf(false))",
    ] {
        let error = failure(constructor);
        assert!(
            error.contains("source argument evidence for `item`")
                && error.contains("expected codec.Leaf"),
            "{constructor}: {error}"
        );
    }
    let error = failure("Envelope(missing_field: Leaf(value: 7))");
    assert!(
        error.contains("unknown constructor field `missing_field`"),
        "{error}"
    );

    let ast = Parser::new(
        r#"
module codec;
type Pair<T> is { first: T, second: T };
fn supply() -> Pair<Int> { Pair(first: 7, first: 9) }
"#,
    )
    .parse_module()
    .expect("parse duplicate arguments");
    let error = VbcCodegen::with_config(CodegenConfig::new("codec").with_strict_codegen())
        .compile_module(&ast)
        .expect_err("two arguments must not occupy the same field");
    assert!(
        error
            .to_string()
            .contains("duplicate constructor field `first`"),
        "{error}"
    );
}
