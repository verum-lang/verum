//! Tier-0 and bytecode-wire tests for `verum.io.write_stderr` (`ExtendedSubOpcode::WriteStderr`, T5590).
#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::{
    bytecode::decode_instructions,
    codegen::VbcCodegen,
    deserialize::deserialize_module,
    instruction::{ExtendedSubOpcode, Instruction},
    interpreter::Interpreter,
    serialize::serialize_module,
    validate::validate_module,
};

const SOURCE: &str = r#"
@intrinsic("verum.io.write_stderr")
fn write_stderr(s: &Text);

type Holder is { msg: Text };

fn log_forwarded(s: &Text) {
    write_stderr(s)
}

fn main() -> Int {
    write_stderr(&"lit|");
    let local: Text = "local|";
    write_stderr(&local);
    let holder = Holder { msg: "field|" };
    write_stderr(&holder.msg);
    let mut mutable: Text = "mut|";
    write_stderr(&mut mutable);
    log_forwarded(&"wrap");
    73
}
"#;

#[test]
fn write_stderr_roundtrips_wire_bytecode_and_captures_all_ref_shapes_in_tier0() {
    let ast = Parser::new(SOURCE).parse_module().expect("parse source");
    let compiled = VbcCodegen::new().compile_module(&ast).expect("compile VBC");
    let encoded = serialize_module(&compiled).expect("serialize module");
    let wire = deserialize_module(&encoded).expect("deserialize module");
    validate_module(&wire).expect("validate module");

    let mut saw_write_stderr = false;
    for func in &wire.functions {
        let start = func.bytecode_offset as usize;
        let end = start + func.bytecode_length as usize;
        let instrs = decode_instructions(&wire.bytecode[start..end]).expect("decode body");
        if instrs.iter().any(|op| {
            matches!(
                op,
                Instruction::Extended { sub_op, .. }
                    if *sub_op == ExtendedSubOpcode::WriteStderr.to_byte()
            )
        }) {
            saw_write_stderr = true;
        }
    }
    assert!(saw_write_stderr, "expected ExtendedSubOpcode::WriteStderr in wire VBC");

    let mut interp = Interpreter::new(Arc::new(wire));
    interp.state.capture_output = true;
    let main_id = interp
        .state
        .module
        .functions
        .iter()
        .find(|f| interp.state.module.get_string(f.name) == Some("main"))
        .expect("main function")
        .id;
    let result = interp.execute_function(main_id).expect("execute main");
    assert_eq!(result.as_i64(), 73);
    assert_eq!(interp.state.stderr_buffer, "lit|local|field|mut|wrap");
    assert!(
        interp.state.stdout_buffer.is_empty(),
        "unexpected stdout: {:?}",
        interp.state.stdout_buffer
    );
}
