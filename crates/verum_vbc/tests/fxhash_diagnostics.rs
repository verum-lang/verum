//! A raw opcode call has no source declaration to check its operands for it.
#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::{
    Instruction, VbcModule,
    bytecode::decode_instructions,
    codegen::{CodegenErrorKind, SkipClass, VbcCodegen},
    instruction::{ArithSubOpcode, TextSubOpcode},
};

fn compile(source: &str) -> VbcModule {
    let parsed = Parser::new(source).parse_module().unwrap();
    VbcCodegen::new().compile_module(&parsed).unwrap()
}

fn folds(module: &VbcModule, name: &str) -> usize {
    let function = module
        .get_function(module.find_function_by_name(name).unwrap())
        .unwrap();
    let start = function.bytecode_offset as usize;
    decode_instructions(&module.bytecode[start..start + function.bytecode_length as usize])
        .unwrap()
        .iter()
        .filter(|op| {
            matches!(op, Instruction::ArithExtended { sub_op, .. }
            if *sub_op == ArithSubOpcode::FxHashBytes.to_byte())
        })
        .count()
}

#[test]
fn direct_arity_is_checked_before_arguments_are_emitted() {
    for (call, function, expected, found) in [
        (r#"@intrinsic("fxhash_bytes")"#, "fxhash_bytes", 2, 0),
        (r#"@intrinsic("fxhash_bytes", 17)"#, "fxhash_bytes", 2, 1),
        (
            r#"@intrinsic("fxhash_bytes", 17, b"a", missing)"#,
            "fxhash_bytes",
            2,
            3,
        ),
        ("@vbc(fxhash_bytes, 17)", "fxhash_bytes", 2, 1),
        (r#"@intrinsic("clamp", 17, 1)"#, "clamp", 3, 2),
        (r#"@intrinsic("zeroed", missing)"#, "zeroed", 0, 1),
        (r#"@intrinsic("uninit", missing)"#, "uninit", 0, 1),
        ("@vbc(zeroed, missing)", "zeroed", 0, 1),
        ("@vbc(uninit, missing)", "uninit", 0, 1),
    ] {
        let source = format!("fn f() -> Int {{ {call} }}");
        let parsed = Parser::new(&source).parse_module().unwrap();
        for recovery in [false, true] {
            let mut codegen = VbcCodegen::new();
            let error = if recovery {
                codegen.collect_unit_declarations(&[&parsed]).unwrap();
                codegen.compile_module_items_lenient(&parsed).unwrap_err()
            } else {
                codegen.compile_module(&parsed).unwrap_err()
            };
            assert_eq!(error.skip_class(), SkipClass::Fatal);
            let diagnostic = format!("{function} expected {expected} operands, found {found}");
            assert!(
                matches!(&error.kind, CodegenErrorKind::InvalidSourceSignature(message)
                    if message == &diagnostic),
                "{call}: {error}"
            );
            let span = error.span.unwrap();
            assert_eq!(&source[span.start as usize..span.end as usize], call);
        }
    }
}

#[test]
fn wrong_type_is_reported_at_the_actual_operand_or_result() {
    for (params, actual, returns, invalid) in [
        ("seed: Bool, input: &[Byte]", "seed, input", "Int", "seed"),
        ("seed: Int, input: &[Int]", "seed, input", "Int", "input"),
        (
            "seed: Int, input: &mut [Byte]",
            "seed, input",
            "Int",
            "input",
        ),
        ("seed: Int, input: Text", "seed, input", "Int", "input"),
        ("seed: Int, input: &[Byte]", "input, seed", "Int", "input"),
        ("seed: Int, input: &[Byte]", "seed, input", "Bool", ""),
    ] {
        let call = format!(r#"@intrinsic("fxhash_bytes", {actual})"#);
        let source = format!("fn f({params}) -> {returns} {{ {call} }}");
        let error = VbcCodegen::new()
            .compile_module(&Parser::new(&source).parse_module().unwrap())
            .unwrap_err();
        assert!(
            matches!(&error.kind, CodegenErrorKind::InvalidSourceSignature(message)
            if message.contains("fxhash_bytes") && message.contains("&[Byte]")),
            "{source}: {error}"
        );
        let span = error.span.unwrap();
        assert_eq!(
            &source[span.start as usize..span.end as usize],
            if invalid.is_empty() {
                call.as_str()
            } else {
                invalid
            }
        );
    }
}

#[test]
fn literal_borrow_text_projection_and_nested_call_retain_their_signatures() {
    let image = compile(
        r#"
        fn probe(seed: Int, text: Text) -> Int {
            let prefix = @intrinsic("fxhash_bytes", seed, b"a\0b");
            @intrinsic("fxhash_bytes", @intrinsic("fxhash_bytes", prefix, text.as_bytes()), b"")
        }
    "#,
    );
    assert_eq!(folds(&image, "probe"), 3);
}

#[test]
fn protocol_implementation_uses_its_own_field_and_parameter_declarations() {
    let protocols = include_str!("../../../core/base/protocols.vr");
    let start = protocols.find("public type Hasher is protocol").unwrap();
    let end = protocols[start..].find("// Clone Protocol").unwrap();
    let source = &protocols[start..start + end];
    let image = compile(source);
    let write = image
        .functions
        .iter()
        .filter_map(|f| image.get_string(f.name))
        .find(|name| name.contains("DefaultHasher") && name.ends_with(".write"))
        .unwrap();
    assert_eq!(folds(&image, write), 1);
    let wrong = source.replace("state: Int,", "state: Bool,");
    let error = VbcCodegen::new()
        .compile_module(&Parser::new(&wrong).parse_module().unwrap())
        .unwrap_err();
    assert!(error.to_string().contains("invalid operand 1"), "{error}");
}

#[test]
fn only_well_formed_as_bytes_producers_supply_slice_evidence() {
    let producer = |operands| Instruction::TextExtended {
        sub_op: TextSubOpcode::AsBytes as u8,
        operands,
    };
    let (dst, _) = producer(vec![0x81, 1, 0x80, 128])
        .intrinsic_result_type()
        .unwrap();
    assert_eq!(dst.0, 257);
    for operands in [vec![0], vec![0, 1, 2], vec![0x80, 0, 1], vec![0, 0xc0, 0]] {
        assert!(producer(operands).intrinsic_result_type().is_none());
    }
}
