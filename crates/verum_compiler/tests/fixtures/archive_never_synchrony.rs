//! The unit return generated after PanicValue or PanicAt must have no incoming path.
use super::{produce, publish};
use verum_types::core_metadata::ArchiveSynchrony;
use verum_vbc::{
    Instruction, TypeId, TypeRef, VbcModule,
    bytecode::{
        decode_instructions, encode_instructions_with_fixup, jump_offsets_to_instr_indices,
    },
};

#[test]
fn a_never_returning_operation_checks_both_cleanup_paths_and_the_handler_target() {
    check_retirement(
        r#"
        module archive.equalities;
        public fn raise(message: Text, file: Text, line: Int, column: Int) -> ! {
            @intrinsic("panic_impl", message, file, line, column)
        }
        public fn invoke(callback: fn()) { callback(); }
    "#,
        true,
    );
}

#[test]
fn a_message_panic_requires_its_text_input_and_both_cleanup_paths() {
    check_retirement(
        r#"
        module archive.equalities;
        public fn raise(message: Text) -> ! { @intrinsic("panic", message) }
        public fn invoke(callback: fn()) { callback(); }
    "#,
        false,
    );
}

fn check_retirement(source: &str, located: bool) {
    use Instruction::*;
    let module = produce(source, false);
    let mut metadata = publish(&module).unwrap();
    let id = module
        .find_function_by_name("archive.equalities.raise")
        .unwrap();
    let f = module.get_function(id).unwrap();
    let span = f.source_signature.as_ref().unwrap().span;
    let key = (
        "archive.equalities".into(),
        span.file_id.raw(),
        span.start,
        span.end,
    );
    let mut check = |body: &VbcModule, expected: bool, reason: &str| {
        let mut graph = ArchiveSynchrony::default();
        graph.observe(body);
        graph.publish(&mut metadata);
        assert_eq!(
            metadata.synchronous_bodies.contains_key(&key),
            expected,
            "{reason}"
        );
    };
    let code = |f: &verum_vbc::FunctionDescriptor| {
        let start = f.bytecode_offset as usize;
        decode_instructions(&module.bytecode[start..start + f.bytecode_length as usize]).unwrap()
    };
    let mut ops = code(f);
    jump_offsets_to_instr_indices(&mut ops);
    let callback = code(
        module
            .get_function(
                module
                    .find_function_by_name("archive.equalities.invoke")
                    .unwrap(),
            )
            .unwrap(),
    )
    .into_iter()
    .find(|op| matches!(op, CallClosureTyped { .. }))
    .unwrap();
    let shape = if located {
        matches!(
            ops.as_slice(),
            [
                TryBegin { .. },
                PanicAt { .. },
                ..,
                TryEnd,
                RetV,
                DropTyped { .. },
                DropTyped { .. },
                RethrowException
            ]
        )
    } else {
        matches!(
            ops.as_slice(),
            [
                TryBegin { .. },
                PanicValue { .. },
                DropTyped { .. },
                TryEnd,
                RetV,
                DropTyped { .. },
                RethrowException
            ]
        )
    };
    assert!(shape, "{ops:?}");
    check(&module, true, "original");
    let ret = ops.iter().position(|op| matches!(op, RetV)).unwrap();
    for mutation in [
        "fallthrough",
        "target",
        "skip-cleanup",
        "wrong-operand",
        "wrong-input",
        "missing-input",
        "wrong-trap",
        "call",
        "normal-drop",
        "unwind-drop",
        "semantic",
        "abi",
    ] {
        let mut altered = module.clone();
        let mut changed = ops.clone();
        match mutation {
            "fallthrough" => changed[1] = Nop,
            "target" => {
                changed[0] = TryBegin {
                    handler_offset: ret as i32,
                }
            }
            "skip-cleanup" => {
                changed[0] = TryBegin {
                    handler_offset: (ret + 2) as i32,
                }
            }
            "wrong-operand" => match &mut changed[1] {
                PanicAt { line, .. } => line.0 = 0,
                PanicValue { message } => message.0 = 1,
                _ => unreachable!(),
            },
            "wrong-input" => {
                altered.get_function_mut(id).unwrap().params[0].type_ref =
                    TypeRef::Concrete(TypeId::INT)
            }
            "missing-input" => altered.get_function_mut(id).unwrap().semantic_params = None,
            "wrong-trap" => {
                changed[1] = match &ops[1] {
                    PanicAt { message, .. } => PanicValue { message: *message },
                    PanicValue { message } => PanicAt {
                        message: *message,
                        file: *message,
                        line: *message,
                        column: *message,
                    },
                    _ => unreachable!(),
                }
            }
            "call" => changed[ret + 1] = callback.clone(),
            "normal-drop" => changed[2] = Nop,
            "unwind-drop" => changed[ret + 1] = Nop,
            "semantic" => altered.get_function_mut(id).unwrap().semantic_return = None,
            "abi" => {
                altered.get_function_mut(id).unwrap().return_type = TypeRef::Concrete(TypeId::UNIT)
            }
            _ => unreachable!(),
        }
        let offset = altered.bytecode.len() as u32;
        encode_instructions_with_fixup(&changed, &mut altered.bytecode);
        let length = altered.bytecode.len() as u32 - offset;
        let desc = altered.get_function_mut(id).unwrap();
        desc.bytecode_offset = offset;
        desc.bytecode_length = length;
        check(&altered, false, mutation);
    }
}
