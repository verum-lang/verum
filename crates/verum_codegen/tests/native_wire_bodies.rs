//! Native entry selection and calls must see the same bodies after a VBC round trip.
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_fast_parser::Parser;
use verum_llvm::{context::Context, values::AnyValue};
use verum_vbc::{
    Instruction, VbcModule, bytecode, codegen::VbcCodegen,
    deserialize::deserialize_module_validated, serialize::serialize_module,
};

fn images() -> [VbcModule; 2] {
    let source = r#"
        fn adjust(n: Int) -> Int {
            if n < 4 { n + 1 } else { n - 1 }
        }
        fn main() -> Int { adjust(3) + adjust(7) }
    "#;
    let module = VbcCodegen::new()
        .compile_module(&Parser::new(source).parse_module().unwrap())
        .unwrap();
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    assert!(wire.functions.iter().all(|f| f.instructions.is_none()));
    [module, wire]
}

#[test]
fn native_entry_calls_the_same_branching_body_after_deserialization() {
    let [source, wire] = images();
    let lower = |module: &VbcModule| {
        let context = Context::create();
        let mut llvm = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("wire-bodies").with_debug_info(false),
        );
        llvm.lower_module(module).unwrap();
        llvm.module().verify().unwrap();
        ["verum_main", "adjust"].map(|name| {
            let function = llvm.module().get_function(name).expect(name);
            assert!(
                function.count_basic_blocks() > 0,
                "missing definition for {name}"
            );
            verum_common::Text::from(function.print_to_string().to_str().unwrap())
        })
    };
    let expected = lower(&source);
    assert!(expected[0].contains("@adjust("));
    assert!(expected[1].contains("br i1"));
    assert_eq!(lower(&wire), expected);
    assert!(wire.functions.iter().all(|f| f.instructions.is_none()));
}

#[test]
fn reject_invalid_wire_bodies_before_declaring_an_entry() {
    let [_, original] = images();
    let idx = original
        .functions
        .iter()
        .position(|function| original.get_string(function.name) == Some("adjust"))
        .unwrap();
    for fault in ["range", "truncated", "branch"] {
        let mut wire = original.clone();
        let function = &mut wire.functions[idx];
        let start = function.bytecode_offset as usize;
        match fault {
            "range" => function.bytecode_offset = u32::MAX,
            "truncated" => function.bytecode_length = 1,
            _ => {
                let mut bytes = vec![];
                bytecode::encode_instruction(&Instruction::Jmp { offset: -1 }, &mut bytes);
                wire.bytecode[start..start + bytes.len()].copy_from_slice(&bytes);
                function.bytecode_length = bytes.len() as u32;
            }
        }
        let context = Context::create();
        let mut llvm = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("bad-wire").with_debug_info(false),
        );
        let error = llvm.lower_module(&wire).expect_err(fault);
        assert!(
            error.to_string().contains("Invalid VBC"),
            "{fault}: {error}"
        );
        assert!(llvm.module().get_function("verum_main").is_none());
    }
}
