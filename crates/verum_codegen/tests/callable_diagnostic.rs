//! Native diagnostics must identify the caller and any actually selected producer.
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

use verum_codegen::llvm::{
    LlvmLoweringError, LoweringConfig, VbcToLlvmLowering, verum_llvm::context::Context,
};
use verum_vbc::{Instruction, TypeId, TypeRef, types::TypeParamId};

const SOURCE: &str = r#"
    fn twice(n: Int) -> Int { n + n }
    type Slot is { action: fn(Int) -> Int };
    fn indirect(slot: &Slot, n: Int) -> Int { let f = slot.action; f(n) }
    fn apply(action: fn(Int) -> Int, n: Int) -> Int { action(n) }
    fn direct(n: Int) -> Int {
        let action: fn(Int) -> Int = twice;
        action(n)
    }
    fn main() -> Int {
        let slot = Slot { action: twice };
        indirect(&slot, 3) + apply(twice, 16) + direct(2)
    }
"#;

fn check(caller: &str, change: Option<TypeRef>, reason: &str, selected: bool) {
    let mut image = source_image::specialize(source_image::module(SOURCE));
    let id = image.find_function_by_name(caller).unwrap();
    let function = image.get_function_mut(id).unwrap();
    let (index, call) = function
        .instructions
        .as_mut()
        .unwrap()
        .iter_mut()
        .enumerate()
        .find(|(_, op)| matches!(op, Instruction::CallClosureTyped { .. }))
        .expect(caller);
    let Instruction::CallClosureTyped {
        closure, type_ref, ..
    } = call
    else {
        unreachable!()
    };
    let suffix = if selected { ", producer twice" } else { "" };
    let site = format!(
        "{caller} at VBC instruction {index} (CallClosureTyped, r{}{suffix})",
        closure.0
    );
    if let Some(new_type) = change {
        let TypeRef::Function { return_type, .. } = type_ref else {
            unreachable!()
        };
        **return_type = new_type;
    }
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("closure_diagnostic").with_debug_info(false),
    );
    let result = lowering.lower_module(&image);
    if reason.is_empty() {
        result.unwrap();
        lowering.module().verify().unwrap();
        return;
    }
    let err = result.expect_err("an invalid closure contract reached LLVM");
    assert!(
        matches!(err, LlvmLoweringError::UnsupportedInstruction(_)),
        "{err}"
    );
    let message = err.to_string();
    assert!(message.contains(reason), "{message}");
    assert!(message.contains(&site), "{message}");
    assert_eq!(
        message.matches("at VBC instruction").count(),
        1,
        "{message}"
    );
    assert_eq!(message.contains(", producer "), selected, "{message}");
    assert!(!message.contains("TypeParamId"), "{message}");
}

#[test]
fn the_unmodified_contract_still_lowers() {
    check("apply", None, "", false);
}

#[test]
fn an_open_result_names_the_call_site_without_guessing_a_producer() {
    check(
        "indirect",
        Some(TypeRef::Generic(TypeParamId(1))),
        "unresolved semantic signature (return type: unbound type parameter)",
        false,
    );
}

#[test]
fn an_incompatible_selected_producer_is_distinct_from_the_caller() {
    check(
        "direct",
        Some(TypeRef::Concrete(TypeId::BOOL)),
        "signature",
        true,
    );
}
