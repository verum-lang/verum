//! The pipeline's value, order of evaluation and closure environment survive
//! serialization, interpreter dispatch and emission of the same native program.
#![cfg(target_os = "macos")]

#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

use verum_vbc::{Instruction, bytecode::decode_instructions, interpreter::Interpreter};

#[test]
fn pipeline_uses_declared_calls_and_preserves_order() {
    let wire = source_image::module(
        r#"
        fn twice(x: Int) -> Int { x * 2 }
        fn direct() -> Int { 3 |> twice }
        fn empty() -> Int { 3 |> (|x: Int| x + 7) }
        fn shadow() -> Int {
            let offset = 7;
            let twice = |x: Int| x + offset;
            3 |> twice
        }
        fn capture() -> Int {
            let offset = 4;
            3 |> (|x: Int| x + offset)
        }
        fn chain() -> Int {
            let offset = 7;
            3 |> (|x: Int| x + offset) |> twice
        }
        fn ordered() -> Int {
            let mut n = 1;
            let result = ({ n = n + 1; n }) |> ({ n = n * 10; |x: Int| x + n });
            result * 100 + n
        }
        fn saved() -> Int {
            let mut n = 3;
            let result = n |> ({ n = 8; |x: Int| x + 1 });
            result * 10 + n
        }
        fn main() -> Int {
            if direct() != 6 { return 1; }
            if empty() != 10 { return 2; }
            if capture() != 7 { return 3; }
            if chain() != 20 { return 4; }
            if ordered() != 2220 { return 5; }
            if saved() != 48 { return 6; }
            if shadow() != 10 { return 7; }
            73
        }
        "#,
    );
    for (name, expected) in [
        ("direct", 6),
        ("empty", 10),
        ("shadow", 10),
        ("capture", 7),
        ("chain", 20),
        ("ordered", 2220),
        ("saved", 48),
        ("main", 73),
    ] {
        let id = wire.find_function_by_name(name).unwrap();
        let desc = wire.get_function(id).unwrap();
        let start = desc.bytecode_offset as usize;
        let body =
            decode_instructions(&wire.bytecode[start..start + desc.bytecode_length as usize])
                .unwrap();
        assert!(
            !body
                .iter()
                .any(|i| matches!(i, Instruction::CallR { .. } | Instruction::Push { .. }))
        );
        if name == "direct" {
            assert!(
                body.iter()
                    .any(|i| matches!(i, Instruction::Call { args, .. } if args.count == 1))
            );
        } else if name != "main" {
            assert!(body.iter().any(|i| matches!(i,
                Instruction::CallClosure { args, .. } | Instruction::CallClosureTyped { args, .. }
                    if args.count == 1
            )), "{name}: {body:?}");
        }
        let mut vm = Interpreter::try_new_validated(wire.clone().into()).unwrap();
        assert_eq!(
            vm.execute_function(id).unwrap().try_as_i64(),
            Some(expected),
            "{name}"
        );
    }
    source_image::run_module(wire, |_| {});
}
