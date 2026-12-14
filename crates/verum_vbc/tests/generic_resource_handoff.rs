//! T1807: generic aggregate handoffs preserve declared resource ownership.
#![cfg(feature = "codegen")]
#[path = "fixtures/canonical_drop.rs"]
mod canonical_drop;

use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::{
    VbcModule,
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    interpreter::Interpreter,
};
const DECLARATIONS: &str = r#"
mount core.base.protocols.Drop;
type Count is { value: Int };
type affine Handle is { counter: &mut Count, digit: Int };
implement Drop for Handle { fn drop(&mut self) { self.counter.value = self.counter.value * 10 + self.digit; } }
type Envelope<T> is { value: T };
type Named<T> is Held { value: T } | Empty;
type Choice<T> is Held(T) | Empty;
"#;
fn compile_source(body: &str, bootstrap: bool) -> VbcModule {
    let ast = Parser::new(&format!("{DECLARATIONS}\n{body}"))
        .parse_module()
        .unwrap();
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("generic_transfer"));
    canonical_drop::initialize(&mut codegen);
    if bootstrap {
        codegen.collect_unit_declarations(&[&ast]).unwrap();
        codegen
            .compile_unit_items(&[&ast], ItemFailurePolicy::Strict)
            .unwrap();
        codegen.finalize_module_from_state().unwrap()
    } else {
        codegen.compile_additional_module(&ast).unwrap()
    }
}

fn roundtrip(mut module: VbcModule) -> VbcModule {
    for f in &mut module.functions {
        f.value_uses = None;
    }
    verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(&module).unwrap(),
    )
    .unwrap()
}

fn compile(body: &str, bootstrap: bool) -> VbcModule {
    roundtrip(compile_source(body, bootstrap))
}

fn run(body: &str, bootstrap: bool) -> i64 {
    let module = compile(body, bootstrap);
    let id = module
        .find_function_by_name("generic_transfer.probe")
        .unwrap();
    Interpreter::new(Arc::new(module))
        .execute_function(id)
        .unwrap()
        .as_i64()
}
#[test]
fn generic_local_and_aggregate_transfers_keep_the_resource_alive() {
    for (ty, constructor) in [
        ("Envelope<T>", "Envelope { value: local }"),
        ("Envelope<T>", "Envelope(local)"),
        ("Choice<T>", "Choice.Held(local)"),
        ("Named<T>", "Named.Held { value: local }"),
    ] {
        for mutable in ["", "mut "] {
            for ret in ["", "return "] {
                let source = format!(
                    r#"
fn wrap<T>({mutable}item: T) -> {ty} {{
    let local: T = item;
    {ret}{constructor}
}}
fn probe() -> Int {{
    let mut counter = Count {{ value: 0 }};
    {{ let owner = wrap<Handle>(Handle {{ counter: &mut counter, digit: 7 }}); if counter.value != 0 {{ return 99; }} }}
    counter.value
}}
"#
                );
                for bootstrap in [false, true] {
                    assert_eq!(
                        run(&source, bootstrap),
                        7,
                        "{ty}, {mutable}, {ret}, bootstrap={bootstrap}"
                    );
                }
            }
        }
    }
}
#[test]
fn ordinary_generic_local_still_copies_a_mutable_value() {
    let source = r#"
type Plain is { value: Int };
fn copied<T>(item: T) -> T { let local: T = item; local }
fn probe() -> Int {
    let original = Plain { value: 4 };
    let mut changed = copied<Plain>(original);
    changed.value = 9;
    original.value * 10 + changed.value
}
"#;
    for bootstrap in [false, true] {
        assert_eq!(run(source, bootstrap), 49);
    }
}
#[test]
fn borrowed_generic_local_keeps_the_original_owner() {
    let source = r#"
fn copied<T>(item: T) -> T { let local: T = item; local }
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    { let handle = Handle { counter: &mut counter, digit: 6 };
      { let borrowed = copied<&Handle>(&handle); }
      if counter.value != 0 { return 99; }
    }
    counter.value
}
"#;
    for bootstrap in [false, true] {
        assert_eq!(run(source, bootstrap), 6);
    }
}

#[test]
fn missing_generic_witness_refuses_copy_and_transfer() {
    use verum_common::ResourceDiscipline;
    use verum_vbc::{TypeRef, Value, interpreter::InterpreterError, types::TypeParamId};

    for bootstrap in [false, true] {
        let module = compile_source(
            "fn unresolved<T>(item: T) -> T { let local: T = item; local }
             fn probe() -> Int { unresolved<Int>(42) }",
            bootstrap,
        );
        let archived = roundtrip(module.clone());
        for image in [module, archived] {
            // A missing declaration authorizes neither branch of the handoff.
            // The exception handler must also refuse to retire the untyped input.
            let unknown = TypeRef::Generic(TypeParamId(0));
            assert_eq!(
                image.resource_discipline(&unknown),
                ResourceDiscipline::Unknown
            );
            assert!(verum_vbc::copy_plan::build(&image, &unknown).is_err());
            assert!(verum_vbc::drop_plan::build(&image, &unknown).is_err());

            let entry = image
                .find_function_by_name("generic_transfer.probe")
                .unwrap();
            let id = image
                .find_function_by_name("generic_transfer.unresolved")
                .unwrap();
            let image = Arc::new(image);
            let mut bound = Interpreter::try_new_validated(image.clone()).unwrap();
            assert_eq!(
                bound.execute_function(entry).unwrap().try_as_i64(),
                Some(42)
            );

            let error = Interpreter::try_new_validated(image)
                .unwrap()
                .execute_function_with_args(id, &[Value::from_i64(42)])
                .expect_err("unbound generic declaration must not authorize a handoff");
            assert!(
                matches!(&error, InterpreterError::InvalidOperand { message }
                    if message.contains("typed destruction has unresolved declaration witnesses for T0")
                        && message.contains("generic_transfer.unresolved")),
                "{error:?}"
            );
        }
    }
}

#[test]
fn generic_transfer_clears_only_the_executed_branch() {
    for flag in ["true", "false"] {
        let source = format!(
            r#"
fn consume<T>(item: T) {{
    let local: T = item;
    if {flag} {{ let owner = Envelope {{ value: local }}; }}
}}
fn probe() -> Int {{
    let mut counter = Count {{ value: 0 }};
    consume<Handle>(Handle {{ counter: &mut counter, digit: 8 }});
    counter.value
}}
"#
        );
        for bootstrap in [false, true] {
            assert_eq!(run(&source, bootstrap), 8, "branch={flag}");
        }
    }
}

#[test]
fn applied_affine_fields_retire_once_on_construction_and_replacement() {
    let source = r#"
type affine Packet<T> is { counter: &mut Count, digit: Int };
implement<T> Drop for Packet<T> {
    fn drop(&mut self) { self.counter.value = self.counter.value * 10 + self.digit; }
}
type Holder<T> is { packet: Packet<T> };
fn packet<T>(counter: &mut Count, digit: Int) -> Packet<T> { Packet { counter, digit } }
fn shorthand<T>(packet: Packet<T>) -> Holder<T> { Holder { packet } }
fn explicit<T>(item: Packet<T>) -> Holder<T> { Holder { packet: item } }
fn updated<T>(original: Holder<T>, next: Packet<T>) -> Holder<T> {
    Holder { packet: next, ..original }
}
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    {
        let first = shorthand<Int>(packet<Int>(&mut counter, 7));
        if counter.value != 0 { return -1; }
        let second = updated<Int>(first, packet<Int>(&mut counter, 3));
        if counter.value != 7 || second.packet.digit != 3 { return -2; }
    }
    if counter.value != 73 { return -3; }
    { let third = explicit<Int>(packet<Int>(&mut counter, 4)); }
    counter.value
}
"#;
    for bootstrap in [false, true] {
        assert_eq!(run(source, bootstrap), 734, "bootstrap={bootstrap}");
    }
}
