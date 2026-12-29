//! T6652. Exercise ordinary lowering and the final post-adaptation plan.
//! Reuse the old physical call snapshot to ensure its handles are never
//! trusted after either the producer or the consumer changes.
use super::{LoweringConfig, VbcToLlvmLowering};
use crate::llvm::{native_call::ResultView, object_storage};
use verum_common::layout::{OBJECT_HEADER_SIZE, VALUE_SLOT_SIZE, VARIANT_PAYLOAD_OFFSET};
use verum_llvm::{
    context::Context,
    values::{
        BasicValue, BasicValueEnum, CallSiteValue, InstructionOpcode as Op, InstructionValue,
        PointerValue,
    },
};
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction as I, VbcModule, bytecode,
    instruction::{Reg, RegRange, SysSubOpcode as Sys},
    iteration_step::private_scalar_step,
    types::{TypeId, TypeRef},
};

#[path = "../../../verum_vbc/tests/support/stdlib_client.rs"]
mod stdlib_client;

#[path = "iteration_slot.rs"]
mod iteration_slot;
#[path = "iteration_ssa.rs"]
mod iteration_ssa;

fn image() -> VbcModule {
    let module = stdlib_client::module(
        "base/maybe.vr Maybe\n\
         base/iterator.vr range Iterator Iterator#next IntoIterator IntoIterator#into_iter \
         Range IntoIterator@Range<Int>.into_iter Iterator@Range<Int>.next",
        r#"
        fn main() -> Int {
            let mut total = 0;
            for i in 0..6 {
                if i == 1 { continue; }
                if i == 4 { break; }
                total = total + i;
            }
            total
        }
        "#,
    );
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    let mut loaded = super::prepare_wire_bodies(&wire).unwrap();
    for descriptor in &mut loaded.functions {
        descriptor.is_generic = !descriptor.type_params.is_empty();
    }
    let graph = verum_vbc::mono::module_instantiations(&loaded).unwrap();
    verum_vbc::mono::monomorphize_minimal(loaded, &graph)
        .unwrap()
        .module
}

fn operand(op: InstructionValue<'_>, n: u32) -> InstructionValue<'_> {
    op.get_operand(n)
        .unwrap()
        .value()
        .unwrap()
        .as_instruction_value()
        .unwrap()
}

#[test]
fn ordinary_iteration_keeps_the_selected_producer_and_both_transfer_edges() {
    let module = image();
    let caller = module.find_function_by_name("main").unwrap();
    let body = module
        .get_function(caller)
        .unwrap()
        .instructions
        .as_deref()
        .unwrap();
    let pc = body
        .windows(4)
        .position(|window| {
            matches!(
                window,
                [
                    I::CallM { .. },
                    I::IsVar { .. },
                    I::JmpIf { .. },
                    I::GetVariantData { .. },
                ]
            )
        })
        .unwrap();
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("iteration_step").with_debug_info(false),
    );
    lower.lower_module(&module).unwrap();
    lower.verify().unwrap();
    let live = lower.native_calls.resolve(lower.module());
    let declarations = lower.native_calls.declarations();
    let (source, target, edge) = live
        .iter()
        .filter(|(id, _)| declarations[*id] == caller)
        .flat_map(|(id, calls)| calls.iter().map(move |(target, call)| (*id, *target, call)))
        .find(|(_, _, call)| call.instruction == pc)
        .unwrap();
    let plan = |vbc| {
        lower
            .native_calls
            .iteration_plan(lower.module(), vbc, &live, lower.target_machine.as_ref())
    };
    let original = plan(&module);
    let [step] = original.as_slice() else {
        panic!("one private scalar step expected");
    };
    assert_eq!(step.caller, declarations[&source]);
    assert_eq!(step.producer, declarations[&target]);
    assert_eq!(step.call_pc, pc);
    assert_eq!(
        step.proof,
        private_scalar_step(&module, caller, pc, step.producer).unwrap()
    );
    assert_eq!(edge.result_view, ResultView::Word);
    assert_eq!(edge.result, Some(step.result));
    assert_eq!(step.branch.get_opcode(), Op::CondBr);
    let empty = step.branch.get_operand(1).unwrap().block().unwrap();
    let projected = step.branch.get_operand(2).unwrap().block().unwrap();
    assert_ne!(empty, projected);
    assert!(
        empty
            .get_first_use()
            .and_then(|u| u.get_next_use())
            .is_some(),
        "the break and empty edges share cleanup"
    );
    let transfer = step.transfer;
    assert_eq!(transfer.get_opcode(), Op::Store);
    let projected_end = projected.get_terminator().unwrap();
    assert_eq!(
        transfer.get_parent(),
        projected_end.get_operand(1).unwrap().block()
    );
    let phi = operand(transfer, 0);
    assert_eq!(phi.get_opcode(), Op::Phi);

    // A different linked image or an inconsistent cached caller cannot
    // acquire authority by reusing the same names and selected native call.
    let mut wrong = module.clone();
    let start = wrong.get_function(step.producer).unwrap().bytecode_offset as usize;
    wrong.bytecode[start] ^= 1;
    assert!(plan(&wrong).is_empty());
    let mut wrong = module.clone();
    wrong
        .get_function_mut(caller)
        .unwrap()
        .instructions
        .as_mut()
        .unwrap()[pc + 3] = I::Nop;
    assert!(plan(&wrong).is_empty());
    assert!(
        lower
            .native_calls
            .iteration_plan(lower.module(), &module, &live, None)
            .is_empty()
    );

    // Even though both VBC bodies remain unchanged, a native read after
    // projection invalidates the caller seal.
    let call = edge
        .call
        .try_as_basic_value()
        .basic()
        .unwrap()
        .as_instruction_value()
        .unwrap();
    let store = call
        .get_parent()
        .unwrap()
        .get_instructions()
        .find(|op| {
            op.get_opcode() == Op::Store && op.get_operand(0).unwrap().value() == Some(step.result)
        })
        .unwrap();
    // Re-index each edited LLVM graph. A stale seal alone must not be
    // responsible for rejecting the late load on either continuation.
    let cell = operand(store, 1);
    let slot = PointerValue::try_from(cell).unwrap();
    let project_word = |end| operand(operand(operand(end, 0), 0), 0);
    let test = project_word(call.get_parent().unwrap().get_terminator().unwrap());
    let payload = project_word(projected_end);
    let physical = || {
        use crate::llvm::native_call::iteration_step::iteration_ssa::closed;
        if closed(
            lower.module(),
            call,
            step.result.as_instruction_value().unwrap(),
            test,
            payload,
            step.branch,
        ) != Some((cell, transfer))
        {
            return false;
        }

        use crate::llvm::native_call::iteration_step::iteration_slot::Flow;
        let owner = call.get_parent().unwrap().get_parent().unwrap();
        let handlers = body
            .iter()
            .filter(|op| matches!(op, I::TryBegin { .. }))
            .count();
        let mut budget = 100_000;
        let index = Flow::index(&owner.get_basic_blocks(), handlers, &mut budget).unwrap();
        index
            .unread(cell, step.branch, transfer, &mut budget)
            .is_some()
    };
    assert!(physical());
    let builder = context.create_builder();
    builder.position_before(&transfer.get_next_instruction().unwrap());
    // A store of the old SSA value is not an overwrite. The spill-only
    // path would see a kill, even if another load follows the store.
    let stale = builder.build_store(slot, step.result).unwrap();
    lower.verify().unwrap();
    assert!(!physical());
    stale.erase_from_basic_block();
    assert!(physical());
    builder.position_before(&operand(test, 0));
    let alias = builder
        .build_load(context.i64_type(), slot, "early_wrapper_read")
        .unwrap()
        .as_instruction_value()
        .unwrap();
    lower.verify().unwrap();
    assert!(!physical());
    alias.erase_from_basic_block();
    assert!(physical());
    builder.position_before(&transfer.get_next_instruction().unwrap());
    let extra = builder
        .build_load(context.i64_type(), slot, "late_wrapper_read")
        .unwrap()
        .as_instruction_value()
        .unwrap();
    lower.verify().unwrap();
    assert!(plan(&module).is_empty());
    assert!(!physical());
    extra.erase_from_basic_block();
    assert!(physical());
    assert_eq!(plan(&module).len(), 1);

    let first = empty
        .get_instructions()
        .find(|op| op.get_opcode() != Op::Phi)
        .unwrap();
    builder.position_before(&first);
    let terminal_read = builder
        .build_load(context.i64_type(), slot, "empty_wrapper_read")
        .unwrap()
        .as_instruction_value()
        .unwrap();
    lower.verify().unwrap();
    assert!(!physical());
    terminal_read.erase_from_basic_block();
    assert!(physical());
    assert_eq!(plan(&module).len(), 1);

    // Check each actual allocation size independently, including the empty
    // case. The nominal owner can stay identical while storage changes.
    let producer = edge.call.get_called_fn_value().unwrap();
    let allocator = lower.module().get_function("verum_checked_malloc").unwrap();
    let mut variants = [false; 2];
    for block in producer.get_basic_blocks() {
        for allocation in block.get_instructions().filter(|op| {
            CallSiteValue::try_from(*op)
                .ok()
                .and_then(|c| c.get_called_fn_value())
                == Some(allocator)
        }) {
            let size = allocation.get_operand(0).unwrap().value().unwrap();
            let BasicValueEnum::IntValue(bytes) = size else {
                panic!("integer extent");
            };
            let bytes = bytes.get_zero_extended_constant().unwrap();
            if bytes == VARIANT_PAYLOAD_OFFSET {
                variants[0] = true;
            } else if bytes == VARIANT_PAYLOAD_OFFSET + VALUE_SLOT_SIZE {
                variants[1] = true;
            } else {
                continue;
            }
            assert!(allocation.set_operand(0, context.i64_type().const_int(8, false)));
            assert!(plan(&module).is_empty());
            assert!(allocation.set_operand(0, size));
            assert_eq!(plan(&module).len(), 1);
        }
    }
    assert_eq!(variants, [true, true]);
    let replacement = lower
        .module()
        .add_function("another_step", producer.get_type(), None);
    let callee = call.get_num_operands() - 1;
    assert!(call.set_operand(callee, replacement.as_global_value().as_pointer_value()));
    assert!(plan(&module).is_empty());
    assert!(call.set_operand(callee, producer.as_global_value().as_pointer_value()));
    assert_eq!(plan(&module).len(), 1);
    lower.verify().unwrap();
}

#[test]
fn receipt_uses_a_u32_header_word_and_rejects_unrepresentable_extents() {
    let header_slot = OBJECT_HEADER_SIZE - u64::from(u32::BITS / 8);
    for size in [
        VARIANT_PAYLOAD_OFFSET,
        VARIANT_PAYLOAD_OFFSET + VALUE_SLOT_SIZE,
    ] {
        let (offset, receipt) = object_storage::exact_os_receipt(size).unwrap();
        assert_eq!(offset, header_slot);
        assert_eq!(u64::from(receipt), size | (1 << 31));
    }
    for size in [0, OBJECT_HEADER_SIZE - 1, 1 << 31, 1 << 32, u64::MAX] {
        assert!(object_storage::exact_os_receipt(size).is_err());
    }
}

#[test]
fn counted_lowering_preserves_ticks_on_each_side_of_the_plan() {
    // A reachable observer outside the loop requests accounting for all
    // selected bodies. Keep the iterator and all of its successors unchanged.
    let mut module = image();
    let caller = module.find_function_by_name("main").unwrap();
    let mut query = FunctionDescriptor::new(module.intern_string("count_observer"));
    query.id = FunctionId(module.functions.len() as u32);
    // This nullary observer has a complete body and no owned inputs to
    // destroy. Use the same source ABI as its compiled caller.
    query.has_source_body = true;
    query.owned_value_parameters = module.get_function(caller).unwrap().owned_value_parameters;
    query.register_count = 1;
    query.return_type = TypeRef::Concrete(TypeId::INT);
    query.instructions = Some(
        [
            I::SysExtended {
                sub_op: Sys::DebugInstructionCount as u8,
                operands: [0].into(),
            },
            I::Ret { value: Reg(0) },
        ]
        .into(),
    );
    query.bytecode_offset = module.bytecode.len() as u32;
    query.bytecode_length = bytecode::encode_instructions_with_fixup(
        query.instructions.as_deref().unwrap(),
        &mut module.bytecode,
    ) as u32;
    let observer = module.add_function(query);
    let original = module.get_function(caller).unwrap();
    let mut code = original.instructions.clone().unwrap();
    code.insert(
        0,
        I::Call {
            dst: Reg(original.register_count),
            func_id: observer.0 - original.func_id_base,
            args: RegRange {
                start: Reg(0),
                count: 0,
            },
        },
    );
    let offset = module.bytecode.len() as u32;
    let length = bytecode::encode_instructions_with_fixup(&code, &mut module.bytecode) as u32;
    let caller = module.get_function_mut(caller).unwrap();
    caller.bytecode_offset = offset;
    caller.bytecode_length = length;
    caller.register_count += 1;
    caller.instructions = Some(code);

    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("counted_iteration").with_debug_info(false),
    );
    lower.lower_module(&module).unwrap();
    lower.verify().unwrap();
    let live = lower.native_calls.resolve(lower.module());
    let plans = lower.native_calls.iteration_plan(
        lower.module(),
        &module,
        &live,
        lower.target_machine.as_ref(),
    );
    let [step] = plans.as_slice() else {
        panic!("expected a counted step");
    };
    let counter = lower
        .module()
        .get_global("__verum_vbc_instruction_count")
        .unwrap();
    let ticks = |block: verum_llvm::basic_block::BasicBlock<'_>| {
        block
            .get_instructions()
            .filter(|op| {
                op.get_opcode() == Op::Store
                    && op.get_operand(1).unwrap().value() == Some(counter.as_pointer_value().into())
            })
            .count()
    };
    assert_eq!(ticks(step.branch.get_parent().unwrap()), 1, "JmpIf");
    assert_eq!(
        ticks(step.branch.get_operand(2).unwrap().block().unwrap()),
        1,
        "GetVariantData only on the present edge"
    );
    let next = step.transfer.get_next_instruction().unwrap();
    assert_eq!(
        next.get_opcode(),
        Op::Load,
        "next tick follows the transfer"
    );
    assert_eq!(
        next.get_operand(0).unwrap().value(),
        Some(counter.as_pointer_value().into())
    );
}
