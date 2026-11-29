//! Native callable ownership uses exact formation evidence and the shared
//! checked counter transitions. Capture copies and destruction use ordinary
//! declaration plans; an erased function signature is never ownership proof.
use super::*;

fn counter<'ctx>(ctx: &FunctionContext<'_, 'ctx>, value: BasicValueEnum<'ctx>)
    -> Result<(PointerValue<'ctx>, PointerValue<'ctx>)>
{
    let pointer = as_ptr(ctx, value, "callable_owner")?;
    // SAFETY: callers carry the exact owned NewClosure producer, which allocates
    // the complete prefix and initializes this aligned UInt32 counter.
    let slot = unsafe { ctx.builder().build_in_bounds_gep(ctx.types().i8_type(), pointer,
        &[ctx.types().i64_type().const_int(RuntimeLowering::CLOSURE_OWNER_OFFSET, false)],
        "callable_owner_count").or_llvm_err()? };
    Ok((pointer, slot))
}

pub(super) fn guard(ctx: &FunctionContext<'_, '_>, valid: IntValue<'_>, message: &str) -> Result<()> {
    let accepted = ctx.llvm_context().append_basic_block(ctx.function(), "callable_owner_valid");
    let refused = ctx.llvm_context().append_basic_block(ctx.function(), "callable_owner_refused");
    ctx.builder().build_conditional_branch(valid, accepted, refused).or_llvm_err()?;
    ctx.builder().position_at_end(refused);
    emit_runtime_abort(ctx, message, "callable_ownership")?;
    ctx.builder().build_unreachable().or_llvm_err()?;
    ctx.builder().position_at_end(accepted);
    Ok(())
}

pub(super) fn retain(ctx: &FunctionContext<'_, '_>, src: Reg) -> Result<()> {
    let producer = ctx.callable_producer(src)
        .or_internal("callable retain requires its checked producer")?;
    if producer.owned_captures.is_none() { return Ok(()); }
    let (_, slot) = counter(ctx, ctx.get_register(src.0)?)?;
    let (retain, _) = ctx.retained_counters.as_ref()
        .or_internal("callable retain requires module-owned counters")?.get()?;
    let valid = ctx.builder().build_call(retain, &[slot.into()], "callable_retained")
        .or_llvm_err()?.basic_value_or("callable retain result")?.into_int_value();
    guard(ctx, valid, "callable owner count is zero or would overflow")
}

/// The first release consumes the register. Nested releases follow the
/// exact certificates carried by the selected enclosing formation.
pub(super) fn release<'ctx>(ctx: &mut FunctionContext<'_, 'ctx>, src: Reg,
    expected: &TypeRef) -> Result<bool>
{
    use crate::llvm::context::CallableProducer;
    use verum_llvm::basic_block::BasicBlock;
    use verum_vbc::drop_plan::DropPlan;
    enum Work<'ctx> {
        Release(BasicValueEnum<'ctx>, CallableProducer),
        Field(PointerValue<'ctx>, usize, DropPlan, Option<usize>),
        Finish(PointerValue<'ctx>, u64, BasicBlock<'ctx>),
    }
    let Some(producer) = ctx.callable_producer(src) else { return Ok(false); };
    if producer.owned_captures.is_none() { return Ok(false); }
    ctx.require_callable_copy(src, expected)?;
    let module = ctx.vbc_module().or_internal("callable cleanup requires declarations")?;
    let value = ctx.get_register(src.0)?;
    ctx.set_register(src.0, ctx.types().i64_type().const_zero().into());
    let mut pending = verum_common::List::from_iter([Work::Release(value, producer)]);
    let mut visits = 0usize;
    while let Some(step) = pending.pop() {
        visits += 1;
        if visits > 65_536 {
            return Err(LlvmLoweringError::unsupported("native callable cleanup plan limit"));
        }
        match step {
            Work::Release(value, producer) => {
                let declarations = producer.owned_captures.as_ref()
                    .or_internal("captured callable lacks its owned environment receipt")?;
                let (pointer, slot) = counter(ctx, value)?;
                let release = ctx.retained_counters.as_ref()
                    .or_internal("callable release requires module-owned counters")?.owner_release()?;
                let previous = ctx.builder().build_call(release, &[slot.into()], "callable_released")
                    .or_llvm_err()?.basic_value_or("callable release result")?.into_int_value();
                let integer = ctx.llvm_context().i32_type();
                let live = ctx.builder().build_int_compare(IntPredicate::NE, previous,
                    integer.const_zero(), "callable_had_owner").or_llvm_err()?;
                guard(ctx, live, "callable cleanup has no live owner")?;
                let final_owner = ctx.builder().build_int_compare(IntPredicate::EQ, previous,
                    integer.const_int(1, false), "callable_last_owner").or_llvm_err()?;
                let destroy = ctx.llvm_context().append_basic_block(ctx.function(), "callable_destroy");
                let done = ctx.llvm_context().append_basic_block(ctx.function(), "callable_release_done");
                ctx.builder().build_conditional_branch(final_owner, destroy, done).or_llvm_err()?;
                ctx.builder().position_at_end(destroy);
                let bytes = RuntimeLowering::OWNED_CLOSURE_PREFIX + declarations.len() as u64 * 8;
                pending.push(Work::Finish(pointer, bytes, done));
                for (index, declared) in declarations.iter().enumerate().rev() {
                    let plan = verum_vbc::drop_plan::build(module, declared)
                        .map_err(LlvmLoweringError::UnprovenOwnedDestruction)?;
                    if matches!(plan, DropPlan::Ignore) { continue; }
                    let nested = producer.captured.iter().find(|(reg, _)| usize::from(reg.0) == index)
                        .map(|(_, receipt)| *receipt);
                    pending.push(Work::Field(pointer, index, plan, nested));
                }
            }
            Work::Field(pointer, index, plan, nested) => {
                // SAFETY: the selected live producer owns this exact capture telescope.
                let field = unsafe { ctx.builder().build_in_bounds_gep(ctx.types().i8_type(), pointer,
                    &[ctx.types().i64_type().const_int(RuntimeLowering::OWNED_CLOSURE_PREFIX + index as u64 * 8, false)],
                    "callable_drop_capture").or_llvm_err()? };
                let value = ctx.builder().build_load(ctx.types().i64_type(), field, "callable_owned_capture")
                    .or_llvm_err()?;
                ctx.builder().build_store(field, ctx.types().i64_type().const_zero()).or_llvm_err()?;
                if let (DropPlan::Callable { signature }, Some(nested)) = (&plan, nested) {
                    let receipt = ctx.callable_entries.or_internal("captured producer inventory is absent")?
                        .borrow().producer(nested);
                    module.validate_callable_contract(&ctx.producer_signature(&receipt)?, signature)
                        .map_err(LlvmLoweringError::unsupported)?;
                    if receipt.owned_captures.is_some() {
                        pending.push(Work::Release(value, receipt));
                    }
                } else {
                    super::drop_typed::emit(ctx, value, &plan)?;
                }
            }
            Work::Finish(pointer, bytes, done) => {
                super::super::object_storage::release_os(ctx.llvm_context(), ctx.builder(),
                    ctx.get_module(), pointer, bytes)?;
                ctx.builder().build_unconditional_branch(done).or_llvm_err()?;
                ctx.builder().position_at_end(done);
            }
        }
    }
    Ok(true)
}
