//! Producer observations on typed copies and affine return edges (T6392).
#![cfg(feature = "codegen")]

use verum_common::value_use::{
    DuplicationOperation as CopyOp, ValueUseOperation as Op, ValueUseSite as Site,
};
use verum_fast_parser::Parser;
use verum_vbc::{
    FunctionId, Instruction, TypeRef, VbcModule,
    bytecode::decode_instructions,
    codegen::{CodegenConfig, VbcCodegen},
    types::TypeId,
    value_use::{ValueUsePlan, ValueUseReceipt},
};

fn compile(source: &str) -> (VbcModule, FunctionId) {
    let ast = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::new("observations"))
        .compile_module(&ast)
        .unwrap();
    let id = module
        .find_function_by_name("observations.pass")
        .or_else(|| module.find_function_by_name("pass"))
        .unwrap();
    (module, id)
}

fn instruction(module: &VbcModule, id: FunctionId, index: u32) -> Instruction {
    let f = module.get_function(id).unwrap();
    let start = f.bytecode_offset as usize;
    decode_instructions(&module.bytecode[start..start + f.bytecode_length as usize]).unwrap()
        [index as usize]
        .clone()
}

// Give each mutant a valid signature seal. A stale hash would not exercise
// operand, operation or semantic type checks against the actual bytecode.
fn reject(
    original: &VbcModule,
    id: FunctionId,
    receipt: &ValueUseReceipt,
    mutate: impl FnOnce(&mut ValueUseReceipt),
) {
    let mut module = original.clone();
    let f = module.functions.iter_mut().find(|f| f.id == id).unwrap();
    let mut plan = f.value_uses.take().unwrap();
    let site = &mut plan.uses[receipt.event.id.0 as usize];
    mutate(site);
    assert_ne!(site, receipt);
    plan.signature_hash = ValueUsePlan::signature_hash(f, &plan.uses).unwrap();
    f.value_uses = Some(plan);
    assert!(module.value_use_receipts(id).is_none());
    assert!(module.value_use_cfg(id).is_none());
}

#[test]
fn typed_copy_checks_the_operand_and_exact_witness_even_after_resealing() {
    let (module, id) =
        compile("type Cell is { value: Int }; fn pass(a: Cell) -> Cell { let b = a; return b; }");
    let receipt = module
        .value_use_receipts(id)
        .unwrap()
        .iter()
        .find(|u| u.event.operation == Op::Copy(CopyOp::ValueCopy))
        .unwrap();
    let Instruction::CloneTyped { src, dst, type_ref } =
        instruction(&module, id, receipt.instruction)
    else {
        panic!("expected a typed copy");
    };
    assert_ne!(src, dst);
    assert_eq!(receipt.operand, src);
    assert_eq!(receipt.declaration_type.as_ref(), Some(&type_ref));
    assert_eq!(receipt.event.site, Site::Local);
    reject(&module, id, receipt, |r| r.operand = dst);
    reject(&module, id, receipt, |r| {
        r.declaration_type = Some(TypeRef::Concrete(TypeId::INT))
    });
    reject(&module, id, receipt, |r| r.declaration_type = None);
    reject(&module, id, receipt, |r| r.event.operation = Op::Transfer);
    reject(&module, id, receipt, |r| {
        r.event.operation = Op::Copy(CopyOp::Carrier)
    });
}

#[test]
fn a_conditional_generic_clone_is_not_a_permission() {
    let (module, id) = compile("fn pass<T>(a: T) -> T { let b = a; return b; }");
    let receipt = module
        .value_use_receipts(id)
        .unwrap()
        .iter()
        .find(|r| {
            matches!(
                instruction(&module, id, r.instruction),
                Instruction::CloneTyped {
                    type_ref: TypeRef::Generic(_),
                    ..
                }
            )
        })
        .unwrap();
    assert_eq!(receipt.event.operation, Op::Unknown);
    reject(&module, id, receipt, |r| {
        r.event.operation = Op::Copy(CopyOp::ValueCopy)
    });
}

#[test]
fn affine_return_names_the_actual_exit_slot_after_leaving_handlers() {
    let (module, id) = compile(
        "type affine Cell is { value: Int }; fn pass(a: Cell) -> Cell { let b = a; return b; }",
    );
    let uses = module.value_use_receipts(id).unwrap();
    let mut exits = uses.iter().filter(|r| r.event.site == Site::Return);
    let exit = exits.next().unwrap();
    assert!(exits.next().is_none());
    assert_eq!(exit.event.operation, Op::Unknown);
    assert!(uses.iter().any(|r| r.event.site == Site::Local && r.event.destination == Some(exit.event.binding)));
    assert!(matches!(
        instruction(&module, id, exit.instruction - 1),
        Instruction::TryEnd
    ));
    assert!(
        matches!(instruction(&module,id,exit.instruction), Instruction::Ret { value } if value == exit.operand)
    );
    assert!(
        module.value_use_cfg(id).is_none(),
        "exceptional CFG support is separate"
    );
    reject(&module, id, exit, |r| r.instruction -= 1);
    reject(&module, id, exit, |r| r.event.operation = Op::Transfer);
}

#[test]
fn an_unproved_return_with_deferred_cleanup_still_fails() {
    let ast = Parser::new("type affine Cell is { value: Int }; fn pass(a: Cell) -> Cell { defer { assert(true); } return a; }")
        .parse_module().unwrap();
    let err = VbcCodegen::with_config(CodegenConfig::new("observations"))
        .compile_module(&ast)
        .expect_err("deferred cleanup requires its own handoff proof");
    assert!(
        err.to_string()
            .contains("deferred cleanup has no result-preservation contract"),
        "{err}"
    );
}
