//! A scalar witness is checked in the selected declaration's integer domain.
#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::{
    VbcModule,
    codegen::{CodegenConfig, CodegenError, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
};

fn compile(source: &str) -> Result<VbcModule, CodegenError> {
    let ast = Parser::new(source)
        .parse_module()
        .expect("parse scalar witnesses");
    VbcCodegen::with_config(CodegenConfig::new("dimensions").with_validation()).compile_module(&ast)
}

fn assert_runs(source: &str, expected: i64) {
    let compiled = compile(source).expect("compile exact witnesses");
    let bytes = serialize_module(&compiled).unwrap();
    for module in [compiled, deserialize_module_validated(&bytes).unwrap()] {
        let entry = module.find_function_by_name("dimensions.main").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        assert_eq!(
            vm.execute_function(entry).unwrap().try_as_i64(),
            Some(expected)
        );
    }
}

#[test]
fn receiver_and_forwarded_witnesses_keep_both_dimensions() {
    assert_runs(
        r#"
        module dimensions;
        type Pair<R: meta UInt64, C: meta UInt64> is { tag: Int };
        implement<R: meta UInt64, C: meta UInt64> Pair<R, C> {
            fn create() -> Self { Self { tag: 1 } }
            fn width(&self) -> UInt64 { C }
        }
        fn width<R: meta UInt64, C: meta UInt64>(m: &Pair<R, C>) -> UInt64 { m.width() }
        fn main() -> Int {
            let first: Pair<2, 3> = Pair.create();
            let second: Pair<3, 2> = Pair.create();
            (width(&first) as Int) * 10 + (width(&second) as Int)
        }
    "#,
        32,
    );
}

#[test]
fn declared_unsigned_and_signed_scalars_survive_round_trip() {
    assert_runs(
        r#"
        module dimensions;
        fn small<N: meta UInt8>() -> UInt8 { N }
        fn signed<N: meta Int16>() -> Int16 { N }
        fn main() -> Int { (small<255_u8>() as Int) + (signed<-3>() as Int) }
    "#,
        252,
    );
}

#[test]
fn out_of_range_wrong_suffix_and_foreign_symbol_are_rejected() {
    for value in [
        "256",
        "-1",
        "7_i64",
        "7_u32",
        "wrong",
        "Bool",
        "(255_u8 + 1_u8 - 1_u8)",
        "(255_i64 - 1)",
    ] {
        let body = format!(
            "module dimensions; const wrong: Int = 3; fn width<N: meta UInt8>() -> UInt8 {{ N }} fn main() -> UInt8 {{ width<{value}>() }}"
        );
        assert!(
            compile(&body).is_err(),
            "accepted {value} as a UInt8 witness"
        );
    }
}

#[test]
fn matching_named_and_computed_witnesses_keep_their_declaration() {
    assert_runs(
        r#"
        module dimensions;
        const width: UInt8 = 8;
        fn read<N: meta UInt8>() -> UInt8 { N }
        fn main() -> Int { (read<width>() as Int) + (read<(2 + 3)>() as Int) }
    "#,
        13,
    );
}

#[test]
fn named_initializers_cannot_certify_foreign_or_unchecked_integer_sorts() {
    for declaration in [
        "const n: UInt8 = 7_i64;",
        "const n: UInt8 = (255_u8 + 1_u8 - 1_u8);",
        "const n: UInt8 = n;",
    ] {
        let source = format!(
            "module dimensions; {declaration} fn read<N: meta UInt8>() -> UInt8 {{ N }} fn main() -> UInt8 {{ read<n>() }}"
        );
        assert!(compile(&source).is_err(), "accepted {declaration}");
    }
}

#[test]
fn unsupported_representations_and_unsigned_overflow_refuse() {
    for (domain, value) in [
        ("UInt64", "18446744073709551615_u64"),
        ("UInt128", "1"),
        ("Bool", "1"),
    ] {
        let source = format!(
            "module dimensions; fn witness<N: meta {domain}>() -> Int {{ 1 }} fn main() -> Int {{ witness<{value}>() }}"
        );
        assert!(
            compile(&source).is_err(),
            "accepted {value} in unsupported {domain} representation"
        );
    }
}
