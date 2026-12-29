//! T6652: compare the private VBC step with the *selected* ordinary LLVM
//! emission. The observation hook emits no code. The test mutates frozen
//! instructions only after verification to challenge the recorded seals.
use super::{LoweringConfig, VbcToLlvmLowering};
use crate::llvm::native_call::{NativeCallReceipt, ReferenceSiteKind, ResultView};
use verum_common::{
    List, Map, Maybe,
    layout::{OBJECT_HEADER_SIZE, VALUE_SLOT_SIZE, VARIANT_PAYLOAD_OFFSET, VARIANT_TAG_OFFSET},
};
use verum_llvm::{
    basic_block::BasicBlock,
    context::Context,
    values::{
        BasicValue, BasicValueEnum, CallSiteValue, FunctionValue, InstructionOpcode as Op,
        InstructionValue, PhiValue, PointerValue,
    },
};
use verum_vbc::{
    FunctionId, Instruction as I, VbcFunction, VbcModule, bytecode,
    iteration_step::private_scalar_step,
};

#[path = "../../../verum_vbc/tests/support/stdlib_client.rs"]
mod stdlib_client;

// Record only in the requesting test. Block identities are opaque until
// recovered from a live, sealed implementation after runtime replacement.
#[derive(Default)]
pub(super) struct Emission<'ctx>(Map<FunctionValue<'ctx>, Plan>);
struct Plan {
    declaration: FunctionId,
    body: List<I>,
    starts: Map<usize, usize>,
}

impl<'ctx> Emission<'ctx> {
    pub(super) fn record(
        &mut self,
        function: FunctionValue<'ctx>,
        source: &VbcFunction,
        pc: usize,
        op: &I,
        block: BasicBlock<'ctx>,
    ) {
        let plan = self.0.entry(function).or_insert_with(|| Plan {
            declaration: source.descriptor.id,
            body: source.instructions.clone().into(),
            starts: Map::new(),
        });
        // Include any per-instruction substitution in the lowering loop.
        plan.body[pc] = op.clone();
        assert!(
            plan.starts
                .insert(pc, block.as_mut_ptr() as usize)
                .is_none()
        );
    }

    fn check(&self, module: &VbcModule, function: FunctionValue<'ctx>, id: FunctionId) {
        let plan = &self.0[&function];
        assert_eq!(plan.declaration, id);
        let descriptor = module.get_function(id).unwrap();
        let bytes = &module.bytecode[descriptor.bytecode_offset as usize..]
            [..descriptor.bytecode_length as usize];
        assert_eq!(
            descriptor.instructions.as_deref(),
            Some(plan.body.as_slice())
        );
        assert_eq!(
            bytecode::decode_relocatable(bytes).unwrap().as_slice(),
            plan.body.as_slice()
        );
    }

    fn start(&self, function: FunctionValue<'ctx>, pc: usize) -> BasicBlock<'ctx> {
        let key = self.0[&function].starts[&pc];
        function
            .get_basic_blocks()
            .into_iter()
            .find(|b| b.as_mut_ptr() as usize == key)
            .expect("emitted instruction still starts in a live block")
    }
}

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

fn integer(op: InstructionValue<'_>, index: u32) -> Maybe<u64> {
    let BasicValueEnum::IntValue(value) = op.get_operand(index)?.value()? else {
        return None;
    };
    value.get_zero_extended_constant()
}

fn operand(op: InstructionValue<'_>, index: u32) -> InstructionValue<'_> {
    op.get_operand(index)
        .unwrap()
        .value()
        .unwrap()
        .as_instruction_value()
        .unwrap()
}

// LLVM 23 stores the true and false destinations in successor order.
fn branches(block: BasicBlock<'_>) -> (BasicBlock<'_>, BasicBlock<'_>) {
    let branch = block.get_terminator().unwrap();
    assert_eq!(branch.get_opcode(), Op::CondBr);
    let target = |n| branch.get_operand(n).unwrap().block().unwrap();
    (target(1), target(2))
}

fn step_edge<'ctx>(
    lower: &VbcToLlvmLowering<'ctx>,
    caller: FunctionId,
    pc: usize,
) -> Maybe<(u32, FunctionId, NativeCallReceipt<'ctx>)> {
    let live = lower.native_calls.resolve(lower.module());
    let declarations = lower.native_calls.declarations();
    let mut matches = live
        .iter()
        .filter(|(id, _)| declarations[*id] == caller)
        .flat_map(|(id, calls)| calls.iter().map(move |(target, call)| (*id, *target, call)))
        .filter(|(_, _, call)| call.instruction == pc);
    let (source, target, call) = matches.next()?;
    matches
        .next()
        .is_none()
        .then(|| (source, declarations[&target], call.clone()))
}

// Match each actual typed constructor to its allocation, tag and domain
// receipt. A scalar payload transfers the word; it does not release the cursor.
fn constructors<'ctx>(
    lower: &VbcToLlvmLowering<'ctx>,
    producer: FunctionValue<'ctx>,
) -> List<InstructionValue<'ctx>> {
    let trace = lower.iteration_emission.as_ref().unwrap();
    let allocator = lower.module().get_function("verum_checked_malloc").unwrap();
    let mut allocations = List::new();
    let mut variants = [false; 2];
    for (pc, op) in trace.0[&producer].body.iter().enumerate() {
        let I::MakeVariantTyped {
            type_id,
            tag,
            field_count,
            ..
        } = *op
        else {
            continue;
        };
        let extent = VARIANT_PAYLOAD_OFFSET + VALUE_SLOT_SIZE * u64::from(field_count);
        let block = trace.start(producer, pc);
        let allocation = block
            .get_instructions()
            .find(|instruction| {
                CallSiteValue::try_from(*instruction)
                    .ok()
                    .and_then(|call| call.get_called_fn_value())
                    == Some(allocator)
            })
            .expect("typed shell allocated in the selected producer");
        assert_eq!(integer(allocation, 0), Some(extent));
        let (_, initialized) = branches(block);
        let written = |offset, value| {
            initialized.get_instructions().any(|store| {
                if store.get_opcode() != Op::Store || integer(store, 0) != Some(value) {
                    return false;
                }
                let address = operand(store, 1);
                if offset == 0 {
                    address == allocation
                } else {
                    address.get_opcode() == Op::GetElementPtr
                        && operand(address, 0) == allocation
                        && integer(address, 1) == Some(offset)
                }
            })
        };
        assert!(written(0, u64::from(type_id)));
        assert!(written(VARIANT_TAG_OFFSET, u64::from(tag)));
        assert!(written(OBJECT_HEADER_SIZE - 4, (1 << 31) | extent));
        variants[field_count as usize] = true;
        allocations.push(allocation);
    }
    assert_eq!(variants, [true, true]);
    allocations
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
        .expect("ordinary protocol loop");
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("iteration_step").with_debug_info(false),
    );
    lower.iteration_emission = Some(Emission::default());
    lower.lower_module(&module).unwrap();
    lower.verify().unwrap();
    let trace = lower.iteration_emission.as_ref().unwrap();
    let (source, target, edge) = step_edge(&lower, caller, pc).expect("one live method call");
    let proof = private_scalar_step(&module, caller, pc, target).unwrap_or_else(|| {
        panic!("no private scalar step for {caller:?} at {pc} -> {target:?}: {body:?}")
    });
    let I::CallM { dst, receiver, .. } = body[pc] else {
        unreachable!()
    };
    assert_eq!(proof.result, dst);
    assert_eq!(proof.none_branch, pc + 2);
    assert_eq!(proof.projection, pc + 3);
    assert_eq!(edge.destination, dst.0);
    assert_eq!(edge.arguments.len(), 1);
    assert_eq!(edge.arguments[0].carrier_register(), Some(receiver));
    assert_eq!(edge.result_view, ResultView::Word);
    let result = edge.result.unwrap();
    let call = edge.call.try_as_basic_value().basic().unwrap();
    assert!(
        result == call
            || crate::llvm::native_call::preserves_address_word(
                call.into(),
                result.into(),
                lower.target_machine.as_ref(),
            )
    );
    let instruction = call.as_instruction_value().unwrap();
    let function = instruction.get_parent().unwrap().get_parent().unwrap();
    let producer = edge.call.get_called_fn_value().unwrap();
    trace.check(&module, function, caller);
    trace.check(&module, producer, target);
    let allocations = constructors(&lower, producer);

    // The true edge enters cursor cleanup, also reachable by break. The
    // false edge alone may read the payload. Never release at a shared target.
    let I::JmpIf { offset, .. } = body[proof.none_branch] else {
        unreachable!()
    };
    let cleanup = proof
        .none_branch
        .checked_add_signed(offset as isize)
        .unwrap();
    let (empty, projected) = branches(trace.start(function, proof.none_branch));
    assert_eq!(empty, trace.start(function, cleanup));
    assert_eq!(projected, trace.start(function, proof.projection));
    assert_ne!(empty, projected);
    assert!(
        empty
            .get_first_use()
            .and_then(|u| u.get_next_use())
            .is_some(),
        "break and the empty case must share a cursor cleanup"
    );
    let I::GetVariantData { dst: item, .. } = body[proof.projection] else {
        unreachable!()
    };
    let live = lower.native_calls.resolve(lower.module());
    let sites = lower.native_calls.resolve_reference_sites(&live);
    let reads = &sites[&source];
    assert!(reads.iter().any(|site| site.instruction == proof.projection
        && site.kind
            == ReferenceSiteKind::PayloadOutput {
                register: item.0,
                raw_word: true
            }));
    let load = |index| {
        let anchor = reads
            .iter()
            .find(|site| {
                site.instruction == index && site.kind == ReferenceSiteKind::ValueInput(dst.0)
            })
            .unwrap()
            .anchor
            .unwrap();
        assert_eq!(anchor.get_parent(), Some(trace.start(function, index)));
        let read = operand(anchor, 0);
        assert_eq!(read.get_opcode(), Op::Load);
        operand(read, 0)
    };
    let slot = load(pc + 1);
    assert_eq!(load(proof.projection), slot);
    assert_eq!(slot.get_opcode(), Op::Alloca);
    assert!(
        trace
            .start(function, pc)
            .get_instructions()
            .any(|store| store.get_opcode() == Op::Store
                && store.get_operand(0).unwrap().value() == Some(result)
                && operand(store, 1) == slot)
    );
    let (merged, payload) = branches(projected);
    let phi = PhiValue::try_from(merged.get_first_instruction().unwrap()).unwrap();
    let (word, _) = phi
        .get_incomings()
        .find(|(_, block)| *block == payload)
        .unwrap();
    let read = word.as_instruction_value().unwrap();
    assert_eq!(read.get_opcode(), Op::Load);
    let address = operand(read, 0);
    assert_eq!(address.get_opcode(), Op::GetElementPtr);
    assert_eq!(integer(address, 1), Some(VARIANT_PAYLOAD_OFFSET));
    let transfer = merged
        .get_instructions()
        .find(|store| {
            store.get_opcode() == Op::Store
                && store.get_operand(0).unwrap().value() == Some(phi.as_basic_value())
        })
        .expect("the scalar word must reach its destination before retirement");

    // A backend-only read inserted after the scalar transfer invalidates
    // the caller seal, even though both VBC bodies still match their bytes.
    let builder = context.create_builder();
    builder.position_before(&transfer.get_next_instruction().unwrap());
    let extra = builder
        .build_load(
            context.i64_type(),
            PointerValue::try_from(slot).unwrap(),
            "late_wrapper_read",
        )
        .unwrap()
        .as_instruction_value()
        .unwrap();
    lower.verify().unwrap();
    assert!(step_edge(&lower, caller, pc).is_none());
    extra.erase_from_basic_block();
    assert!(step_edge(&lower, caller, pc).is_some());

    // Changed constructor and changed physical call, independently. No
    // invalidated implementation may lend its old proof to another body.
    let allocation = allocations[0];
    let extent = allocation.get_operand(0).unwrap().value().unwrap();
    assert!(allocation.set_operand(0, context.i64_type().const_int(8, false)));
    assert!(step_edge(&lower, caller, pc).is_none());
    assert!(allocation.set_operand(0, extent));
    assert!(step_edge(&lower, caller, pc).is_some());
    let replacement = lower
        .module()
        .add_function("another_step", producer.get_type(), None);
    let callee = instruction.get_num_operands() - 1;
    assert!(instruction.set_operand(callee, replacement.as_global_value().as_pointer_value()));
    assert!(step_edge(&lower, caller, pc).is_none());
    assert!(instruction.set_operand(callee, producer.as_global_value().as_pointer_value()));
    assert!(step_edge(&lower, caller, pc).is_some());
    lower.verify().unwrap();
}
