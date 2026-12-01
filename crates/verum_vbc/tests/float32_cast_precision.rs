//! Binary32 rounds before its observable value is widened back to binary64.
use verum_fast_parser::Parser;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::interpreter::Interpreter;
use verum_vbc::{deserialize::deserialize_module_validated, serialize::serialize_module};

const SOURCE: &str = r#"module precision;
fn narrow(x: Float) -> Float32 { x as Float32 }
fn wide(x: Float32) -> Float { x as Float }
fn returned() -> Float32 { -16777217.0 }
fn sample() -> Int {
    if wide(narrow(16777217.0)) != 16777216.0 { return 1; }
    if wide(narrow(16777219.0)) != 16777220.0 { return 2; }
    if wide(narrow(-16777217.0)) != -16777216.0 { return 3; }
    if (16777217.0f32 as Float) != 16777216.0 { return 4; }
    let typed: Float32 = 16777217.0;
    if wide(typed) != 16777216.0 { return 5; }
    let full: Float = 16777217.0;
    if full != 16777217.0 { return 6; }
    if wide(narrow(0.0000000000000000000000000000000000000001)) == 0.0 { return 7; }
    if wide(returned()) != -16777216.0 { return 8; }
    if wide(16777219.0) != 16777220.0 { return 9; }
    let negative: Float32 = -(16777217.0);
    if wide(negative) != -16777216.0 { return 10; }
    0
}
fn main() -> Int { sample() }
"#;

#[test]
fn casts_and_literals_round_to_binary32_at_the_conversion() {
    let ast = Parser::new(SOURCE).parse_module().unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::new("precision"))
        .compile_module(&ast)
        .unwrap();
    let serialized = serialize_module(&module).unwrap();
    let decoded = deserialize_module_validated(&serialized).unwrap();
    for image in [module, decoded] {
        let entry = image.find_function_by_name("precision.sample").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(0));
    }
}
