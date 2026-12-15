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

const INDEXED: &str = r#"
    fn below(value: &Int, limit: Int) -> Bool { *value < limit }
    fn boundary(limit: Int) -> Int {
        let xs: List<Int> = [1, 2, 3, 4, 5];
        let mut left = 0;
        let mut right = 5;
        while left < right {
            let mid = left + (right - left) / 2;
            let item: &Int = &xs[mid];
            let predicate: fn(&Int, Int) -> Bool = below;
            if predicate(item, limit) { left = mid + 1; } else { right = mid; }
        }
        left
    }
    fn main() -> Int {
        if boundary(3) == 2 && boundary(1) == 0 && boundary(6) == 5 { 73 } else { 1 }
    }
"#;

#[test]
fn indexed_shared_reference_reaches_only_the_borrowed_callback_parameter() {
    let wire = source_image::module(INDEXED);
    let entry = wire.find_function_by_name("main").unwrap();
    let mut vm =
        verum_vbc::interpreter::Interpreter::try_new_validated(wire.clone().into()).unwrap();
    assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    // The source-image harness links against the Darwin system ABI.
    #[cfg(target_os = "macos")]
    source_image::run_module(wire, |_| {});
}

#[test]
fn an_indexed_borrow_cannot_change_the_selected_predicate_signature() {
    let mut image = source_image::specialize(source_image::module(INDEXED));
    let id = image.find_function_by_name("boundary").unwrap();
    let ops = image
        .get_function_mut(id)
        .unwrap()
        .instructions
        .as_mut()
        .unwrap();
    assert!(ops.iter().any(|op| matches!(op,
        Instruction::CbgrExtended { sub_op, operands }
            if *sub_op == verum_vbc::instruction::CbgrSubOpcode::RefListElement.to_byte()
                && matches!(verum_vbc::encoding::decode_element_projection(operands, &mut 0),
                    Ok((_, verum_vbc::encoding::ElementProjectionAccess::Shared)))
    )));
    let (pc, contract) = ops
        .iter_mut()
        .enumerate()
        .find_map(|(pc, op)| match op {
            Instruction::CallClosureTyped {
                type_ref: TypeRef::Function { params, .. },
                ..
            } => Some((pc, params)),
            _ => None,
        })
        .expect("typed predicate");
    assert!(
        matches!(&contract[0], TypeRef::Reference { inner, .. } if inner.as_ref() == &TypeRef::Concrete(TypeId::INT))
    );
    contract[0] = TypeRef::Concrete(TypeId::INT);
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("indexed_callback").with_debug_info(false),
    );
    let error = lowering
        .lower_module(&image)
        .expect_err("lost reference in the predicate contract")
        .to_string();
    assert!(
        error.contains(&format!(
            "boundary at VBC instruction {pc} (CallClosureTyped,"
        )),
        "{error}"
    );
    assert!(
        error.contains("producer below") && error.contains("signature"),
        "{error}"
    );
}

const ALTERNATING_BORROWS: &str = r#"
    type Sample is { number: Int };
    fn read(cell: &Int, add: Int) -> Int { *cell + add }
    fn main() -> Int {
        let values: List<Int> = [7, 3];
        let sample = Sample { number: 13 };
        let callback: fn(&Int, Int) -> Int = read;
        let mut i = 0;
        let mut total = 0;
        while i < 4 {
            let selected: &Int = if i % 2 == 0 { &values[0] } else { &sample.number };
            total = total * 2 + callback(selected, i);
            i = i + 1;
        }
        if total == 146 { 73 } else { 1 }
    }
"#;

/// Replace the identity move into the borrowed parameter, leaving all
/// branch targets and the second (by-value) argument intact.
fn reborrow_image() -> verum_vbc::VbcModule {
    use verum_vbc::{bytecode, encoding::encode_reg, instruction::CbgrSubOpcode};
    let mut image = source_image::module(ALTERNATING_BORROWS);
    let entry = image.find_function_by_name("main").unwrap();
    let fd = image.get_function(entry).unwrap();
    let start = fd.bytecode_offset as usize;
    let mut ops =
        bytecode::decode_instructions(&image.bytecode[start..start + fd.bytecode_length as usize])
            .unwrap();
    bytecode::jump_offsets_to_instr_indices(&mut ops);
    for required in [CbgrSubOpcode::RefListElement, CbgrSubOpcode::RefField] {
        assert!(ops.iter().any(|op| matches!(op, Instruction::CbgrExtended { sub_op, .. } if *sub_op == required.to_byte())));
    }
    let (pc, target) = ops
        .iter()
        .enumerate()
        .find_map(|(pc, op)| match op {
            Instruction::CallClosureTyped { args, .. } => Some((pc, args.start)),
            _ => None,
        })
        .expect("typed read callback");
    let movement = ops[..pc]
        .iter_mut()
        .rev()
        .find(|op| matches!(op, Instruction::Mov { dst, .. } if *dst == target))
        .expect("borrow operand move");
    let Instruction::Mov { dst, src } = *movement else {
        unreachable!()
    };
    assert_ne!(dst, src);
    let mut operands = Default::default();
    encode_reg(dst, &mut operands);
    encode_reg(src, &mut operands);
    *movement = Instruction::CbgrExtended {
        sub_op: CbgrSubOpcode::Reborrow.to_byte(),
        operands,
    };
    let start = image.bytecode.len();
    let length = bytecode::encode_instructions_with_fixup(&ops, &mut image.bytecode);
    let main = image.get_function_mut(entry).unwrap();
    main.bytecode_offset = start as u32;
    main.bytecode_length = length as u32;
    main.instructions = Some(ops);
    let bytes = verum_vbc::serialize::serialize_module(&image).unwrap();
    verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap()
}
#[test]
fn field_and_indexed_borrows_replace_each_other_on_every_backedge() {
    // *2 makes alternation order observable. A stale cell on either arm,
    // or passing the scalar as an address, cannot produce the expected result.
    for wire in [source_image::module(ALTERNATING_BORROWS), reborrow_image()] {
        let entry = wire.find_function_by_name("main").unwrap();
        let mut vm =
            verum_vbc::interpreter::Interpreter::try_new_validated(wire.clone().into()).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("borrow_join").with_debug_info(false),
        );
        lowering
            .lower_module(&source_image::specialize(wire.clone()))
            .expect("valid projection join");
        #[cfg(target_os = "macos")]
        source_image::run_module(wire, |_| {});
    }
}

#[test]
fn malformed_reborrow_cannot_select_a_callback_address() {
    let mut image = source_image::specialize(reborrow_image());
    let entry = image.find_function_by_name("main").unwrap();
    let body = image
        .get_function_mut(entry)
        .unwrap()
        .instructions
        .as_mut()
        .unwrap();
    let bytes = body
        .iter_mut()
        .find_map(|op| match op {
            Instruction::CbgrExtended { sub_op, operands }
                if *sub_op == verum_vbc::instruction::CbgrSubOpcode::Reborrow.to_byte() =>
            {
                Some(operands)
            }
            _ => None,
        })
        .expect("reborrow into the callback operand");
    bytes.push(0);
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("invalid_borrow").with_debug_info(false),
    );
    let error = lowering
        .lower_module(&image)
        .expect_err("trailing register must be rejected")
        .to_string();
    assert!(
        error.contains("unexpected trailing register operands"),
        "{error}"
    );
}
