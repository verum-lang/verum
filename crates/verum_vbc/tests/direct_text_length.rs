//! Only a declared Text receiver can skip the dynamic Len protocol.
#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::{
    Instruction, VbcModule, bytecode::decode_instructions, codegen::VbcCodegen,
    deserialize::deserialize_module_validated, instruction::TextSubOpcode,
    interpreter::Interpreter, serialize::serialize_module,
};

fn checked_module(source: &str) -> VbcModule {
    let ast = Parser::new(source).parse_module().unwrap();
    let original = VbcCodegen::new().compile_module(&ast).unwrap();
    deserialize_module_validated(&serialize_module(&original).unwrap()).unwrap()
}

fn op_count(module: &VbcModule, name: &str, exact: bool) {
    let id = module.find_function_by_name(name).unwrap();
    let f = module.get_function(id).unwrap();
    let start = f.bytecode_offset as usize;
    let ops =
        decode_instructions(&module.bytecode[start..start + f.bytecode_length as usize]).unwrap();
    let counts=ops.iter().filter(|op|matches!(op,Instruction::TextExtended{sub_op,..} if *sub_op==TextSubOpcode::ByteLen.to_byte())).count();
    assert_eq!(counts, usize::from(exact), "{name} {ops:?}");
    if exact {
        assert!(
            !ops.iter().any(|op| matches!(op, Instruction::Len { .. })),
            "{ops:?}"
        );
    }
}
fn check_exit(module: VbcModule) {
    let entry = module.find_function_by_name("main").unwrap();
    let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
    assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
}

#[test]
fn a_declared_text_projection_observes_utf8_bytes() {
    let module = checked_module(include_str!("fixtures/text_length.vr"));
    for name in ["measured", "observed", "projected"] {
        op_count(&module, name, true);
    }
    check_exit(module);
}

#[test]
fn a_nominal_receiver_keeps_its_own_length_method() {
    let module = checked_module(
        r#"
        type Label is { file: Text };
        implement Label { fn len(&self) -> Int { 73 } }
        fn inspect(label: &Label) -> Int { label.len() }
        fn main() -> Int { let label = Label { file: "x" }; inspect(&label) }
    "#,
    );
    op_count(&module, "inspect", false);
    check_exit(module);
}
