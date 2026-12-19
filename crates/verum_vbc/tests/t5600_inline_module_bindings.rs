//! Regression tests for T5600: archived inline modules (e.g.
//! `core.base.iterator.Transducer`) must retain enclosing-module lexical type
//! declarations and mounts in `declaration_type_bindings` (mirroring source-file
//! T4910) while respecting shadowing by the inline module's own declarations.
#![cfg(feature = "codegen")]

use verum_common::Text;
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module,
    serialize::serialize_module,
    validate::validate_module,
};

const INLINE_MODULE_SOURCE: &str = r#"
public type Boxed<A> is { value: A };
public type Stateful<A, S> is { state: S, value: A };
public type Shadow is { parent_only: Int };

public module Boxed {
    public type Shadow is { child_only: Bool };

    public fn wrap<A>(a: A) -> Boxed<A> {
        Boxed { value: a }
    }

    public fn with_state<A>(a: A, s: Int) -> Stateful<A, Int> {
        Stateful { state: s, value: a }
    }

    public fn child_shadow() -> Shadow {
        Shadow { child_only: true }
    }
}
"#;

#[test]
fn t5600_inline_module_retains_enclosing_lexical_type_bindings_and_shadowing() {
    let ast = Parser::new(INLINE_MODULE_SOURCE)
        .parse_module()
        .expect("parse inline module source");
    let config = CodegenConfig::new("demo.iter");
    let compiled = VbcCodegen::with_config(config)
        .compile_module(&ast)
        .expect("compile VBC");
    let wire = deserialize_module(&serialize_module(&compiled).expect("serialize"))
        .expect("deserialize");
    validate_module(&wire).expect("validate");

    let child_bindings = wire
        .declaration_type_bindings
        .get(&Text::from("demo.iter.Boxed"))
        .expect("T5600: inline module demo.iter.Boxed must publish declaration_type_bindings");

    assert_eq!(
        child_bindings.get(&Text::from("Boxed")).cloned(),
        Some(Some(Text::from("demo.iter.Boxed"))),
        "inline module must inherit enclosing Boxed type"
    );
    assert_eq!(
        child_bindings.get(&Text::from("Stateful")).cloned(),
        Some(Some(Text::from("demo.iter.Stateful"))),
        "inline module must inherit enclosing Stateful type"
    );
    assert!(
        !child_bindings.contains_key(&Text::from("Shadow")),
        "inline module's own Shadow declaration must shadow enclosing Shadow (got {:?})",
        child_bindings.get(&Text::from("Shadow"))
    );
}
