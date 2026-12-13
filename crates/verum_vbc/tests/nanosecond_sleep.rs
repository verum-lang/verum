//! The OS entry point has a status. The VBC sleep opcode itself has no destination.
#![cfg(feature = "codegen")]

use std::time::{Duration, Instant};
use verum_fast_parser::Parser;
use verum_vbc::{
    Instruction, VbcModule,
    bytecode::decode_instructions,
    codegen::{CodegenConfig, VbcCodegen},
    instruction::TimeSubOpcode,
    interpreter::Interpreter,
    value::Value,
};

fn build(source: &str) -> Result<VbcModule, verum_common::Text> {
    let ast = Parser::new(source).parse_module().unwrap();
    VbcCodegen::with_config(CodegenConfig::new("clock").with_strict_codegen())
        .compile_module(&ast)
        .map_err(|error| error.to_string().into())
}

#[test]
fn status_is_separate_from_the_one_operand_duration_in_memory_and_on_wire() {
    let module = build(
        r#"
        module clock;
        @intrinsic("time_sleep_nanos")
        fn wait_for(nanos: Int) -> Int;
        fn probe(nanos: Int) -> Int { wait_for(nanos) }
        fn __time_sleep_nanos_raw(nanos: Int) -> Int { nanos + 3 }
        fn unrelated() -> Int { __time_sleep_nanos_raw(14) }
    "#,
    )
    .unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let decoded = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for image in [module, decoded] {
        let probe = image.find_function_by_name("clock.probe").unwrap();
        let unrelated = image.find_function_by_name("clock.unrelated").unwrap();
        let code = decode_instructions(&image.bytecode).unwrap();
        let mut sleeps = code.windows(2).filter(|pair| {
            matches!(&pair[0],
            Instruction::TimeExtended { sub_op, .. } if *sub_op == TimeSubOpcode::SleepNanos as u8)
        });
        let pair = sleeps.next().expect("registered nanosecond sleep");
        assert!(
            matches!(&pair[0], Instruction::TimeExtended { operands, .. } if operands.len() == 1)
        );
        assert!(matches!(pair[1], Instruction::LoadI { value: 0, .. }));
        let mut vm = Interpreter::new(image.into());
        assert_eq!(
            vm.execute_function_with_args(unrelated, &[])
                .unwrap()
                .as_i64(),
            17
        );
        for ns in [0, -1, 12_000_000] {
            let start = Instant::now();
            let result = vm
                .execute_function_with_args(probe, &[Value::from_i64(ns)])
                .unwrap();
            assert_eq!(result, Value::from_i64(0));
            if ns > 0 {
                assert!(start.elapsed() >= Duration::from_millis(11));
            }
        }
    }
}

#[test]
fn status_sleep_rejects_an_incompatible_declaration() {
    let result = build(
        r#"
        module clock;
        @intrinsic("time_sleep_nanos")
        fn bad(nanos: Int) -> Bool;
        fn probe() -> Bool { bad(0) }
    "#,
    );
    assert!(result.is_err(), "a Bool result cannot carry the OS status");
}
