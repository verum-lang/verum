//! A constant's initializer and its shared projection must agree on storage.
#![cfg(feature = "codegen")]

use verum_common::{List, Shared};
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::VbcCodegen,
    instruction::{CbgrSubOpcode, Instruction, MemSubOpcode},
    interpreter::Interpreter,
    module::VbcModule,
};

fn compile(source: &str) -> VbcModule {
    let syntax = Parser::new(source).parse_module().expect("syntax");
    let module = VbcCodegen::new().compile_module(&syntax).expect("compile");
    let bytes = verum_vbc::serialize::serialize_module(&module).expect("serialize");
    verum_vbc::deserialize::deserialize_module(&bytes).expect("deserialize")
}

fn body(module: &VbcModule, name: &str) -> List<Instruction> {
    let id = module.find_function_by_name(name).expect("declaration");
    let f = module.get_function(id).unwrap();
    let start = f.bytecode_offset as usize;
    let end = start + f.bytecode_length as usize;
    verum_vbc::bytecode::decode_instructions(&module.bytecode[start..end])
        .unwrap()
        .into()
}

fn projected(instruction: &Instruction) -> bool {
    matches!(instruction, Instruction::CbgrExtended { sub_op, .. }
        if *sub_op == CbgrSubOpcode::RefSlice as u8)
}

#[test]
fn fixed_constant_literals_pass_a_whole_shared_projection() {
    for init in ["[0, 25, 37]", "[37; 3]"] {
        let module = compile(&format!(
            "const DATA: [Byte; 3] = {init};
             fn last(raw: &[Byte; 3]) -> Int {{ raw[2] as Int }}
             fn probe() -> Int {{ last(&DATA) }}"
        ));
        assert!(body(&module, "DATA").iter().any(|op| matches!(op,
            Instruction::MemExtended { sub_op, .. } if *sub_op == MemSubOpcode::NewByteArray as u8
        )));
        assert!(body(&module, "probe").iter().any(projected));
        let entry = module.find_function_by_name("probe").unwrap();
        let mut vm = Interpreter::new(Shared::new(module).into_arc());
        assert_eq!(vm.execute_function(entry).unwrap().as_i64(), 37);
    }
}

#[test]
fn a_shadowing_local_does_not_borrow_constant_storage() {
    let module = compile(
        "const DATA: [Byte; 3] = [4, 5, 6];
         fn read(number: &Int) -> Int { *number }
         fn probe() -> Int { let DATA = 71; read(&DATA) }",
    );
    assert!(!body(&module, "probe").iter().any(projected));
    let entry = module.find_function_by_name("probe").unwrap();
    let mut vm = Interpreter::new(Shared::new(module).into_arc());
    assert_eq!(vm.execute_function(entry).unwrap().as_i64(), 71);
}

#[test]
fn constant_extents_are_checked_before_emitting_a_packed_store() {
    for init in ["[3, 4]", "[1, 2, 3, 4]", "[1; 2]"] {
        let source = format!("const DATA: [Byte; 3] = {init};");
        let syntax = Parser::new(&source).parse_module().expect("syntax");
        let error = VbcCodegen::new()
            .compile_module(&syntax)
            .err()
            .expect("extent mismatch");
        assert!(error.to_string().contains("declared extent"), "{error}");
    }
}
