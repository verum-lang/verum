//! Array-storage diagnostics belong to the caller performing the transfer.
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

use verum_codegen::llvm::{
    LlvmLoweringError, LoweringConfig, VbcToLlvmLowering, verum_llvm::context::Context,
};
use verum_vbc::{Instruction, VbcModule, instruction::MemSubOpcode};

fn image(source: &str) -> VbcModule {
    source_image::specialize(source_image::module(source))
}

fn lower(image: &VbcModule) -> Result<(), LlvmLoweringError> {
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("array_storage_diagnostic").with_debug_info(false),
    );
    lowering.lower_module(image)?;
    lowering.verify()
}

#[test]
fn incompatible_storage_at_a_join_names_the_active_producer_instruction() {
    // The branches yield the same declared type with incompatible physical
    // representations. The packed producer is either local or a selected call.
    for (producer, reason) in [
        ("packed()", "array call result"),
        ("let raw: [Byte; 2] = [7, 9]; raw", "packed array read"),
    ] {
        let image = image(&format!(
            "fn packed() -> [Byte; 2] {{ let raw: [Byte; 2] = [7, 9]; raw }}
             fn listed() -> [Byte; 2] {{ [2 as Byte, 5 as Byte] }}
             fn choose(flag: Bool) -> Int {{
                 let bytes = if flag {{ {producer} }} else {{ listed() }};
                 bytes[1] as Int
             }}"
        ));
        let packed = image.find_function_by_name("packed").unwrap();
        let caller = image.find_function_by_name("choose").unwrap();
        let body = image
            .get_function(caller)
            .unwrap()
            .instructions
            .as_ref()
            .unwrap();
        let index = body
            .iter()
            .position(|op| match op {
                Instruction::Call { func_id, .. } => *func_id == packed.0,
                Instruction::MemExtended { sub_op, .. } => {
                    *sub_op == MemSubOpcode::NewByteArray.to_byte()
                }
                _ => false,
            })
            .expect("packed branch");
        let err = lower(&image).expect_err("ambiguous array storage");
        let LlvmLoweringError::UnprovenArrayStorage(detail) = err else {
            panic!("{err}")
        };
        assert!(
            detail.starts_with(&format!("choose at VBC instruction {index}: {reason}")),
            "{detail}"
        );
        assert_eq!(detail.matches("at VBC instruction").count(), 1);
    }
}

#[test]
fn parameter_admission_has_no_instruction_index() {
    let input = image("fn read(bytes: [Byte; 2]) -> Int { bytes[1] as Int }");
    let err = lower(&input).expect_err("no incoming storage contract");
    let LlvmLoweringError::UnprovenArrayStorage(detail) = err else {
        panic!("{err}")
    };
    assert!(
        detail.starts_with("read while checking parameters: fixed-array parameter"),
        "{detail}"
    );
    assert!(!detail.contains("VBC instruction"), "{detail}");
}

#[test]
fn a_selected_packed_result_lowers_without_a_diagnostic() {
    let input = image(
        "fn packed() -> [Byte; 2] { let raw: [Byte; 2] = [7, 9]; raw }
         fn read() -> Int { let bytes = packed(); bytes[1] as Int }",
    );
    lower(&input).unwrap();
}

#[test]
fn text_length_across_a_branch_requires_a_selected_text_producer() {
    use verum_vbc::types::TypeId;
    let input = image(
        r#"fn word() -> Text { "abc" }
           fn read(flag: Bool) -> Int {
               let scratch: [Byte; 2] = [7, 9];
               let label: Text = word();
               if flag { label.len() } else { 0 }
           }"#,
    );
    let caller = input.find_function_by_name("read").unwrap();
    let callee = input.find_function_by_name("word").unwrap();
    let body = input.get_function(caller).unwrap().instructions.as_ref().unwrap();
    assert!(body.iter().any(|op| matches!(op, Instruction::MemExtended { sub_op, .. }
        if *sub_op == MemSubOpcode::NewByteArray.to_byte())));
    let length = body.iter().position(|op| matches!(op, Instruction::Len { type_hint: 5, .. }))
        .expect("Text length");
    assert!(body[..length].iter().any(|op| matches!(op,
        Instruction::JmpIf { .. } | Instruction::JmpNot { .. })));
    lower(&input).expect("length uses Text on every incoming path");

    // Neither a Text hint nor a matching display name attests a producer.
    for missing in [true, false] {
        let mut changed = input.clone();
        let producer = changed.functions.iter_mut().find(|f| f.id == callee).unwrap();
        if missing {
            producer.has_source_body = false;
        } else {
            producer.semantic_return = Some(verum_vbc::TypeRef::Concrete(TypeId::INT));
        }
        assert!(matches!(lower(&changed), Err(LlvmLoweringError::UnprovenArrayStorage(_))));
    }
}
