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

/// A checked empty environment has no user destructor to invoke. The ordinary
/// lifecycle still owns its reference count and the carrier allocation.
pub(super) fn try_release_slot<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
    slot: PointerValue<'ctx>,
    signature: &TypeRef,
) -> Result<IntValue<'ctx>> {
    let registry = ctx.callable_entries.and_then(|entries| entries.borrow().registry)
        .or_internal("conditional Heap callable release requires formation evidence")?;
    let word = ctx.types().i64_type();
    let value = ctx.builder().build_load(word, slot, "heap_callback").or_llvm_err()?;
    let pointer = as_ptr(ctx, value, "heap_callback_carrier")?;
    let issued = ctx.builder().build_call(registry.lookup, &[pointer.into()], "issued_callback")
        .or_llvm_err()?.basic_value_or("callable formation identity")?.into_int_value();
    super::check_registered_signature(ctx, issued, signature, None)?;
    let environment = RuntimeLowering::closure_environment(ctx.llvm_context(), ctx.builder(), pointer)?;
    let empty = ctx.builder().build_is_null(environment, "callback_has_no_captures").or_llvm_err()?;
    let release = ctx.llvm_context().append_basic_block(ctx.function(), "release_heap_callback");
    let done = ctx.llvm_context().append_basic_block(ctx.function(), "heap_callback_result");
    ctx.builder().build_conditional_branch(empty, release, done).or_llvm_err()?;
    ctx.position_at_end(release);
    transition(ctx, value, signature, false)?;
    ctx.builder().build_store(slot, word.const_zero()).or_llvm_err()?;
    ctx.builder().build_unconditional_branch(done).or_llvm_err()?;
    ctx.position_at_end(done);
    Ok(empty)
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
    ctx.require_callable_copy(src, expected)?;
    if producer.owned_captures.is_none() {
        // The exact producer has no environment and no owner counter.
        ctx.set_register(src.0, ctx.types().i64_type().const_zero().into());
        return Ok(true);
    }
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
                if let Some(registry) = ctx.callable_entries.and_then(|entries| entries.borrow().registry) {
                    ctx.builder().build_call(registry.revoke, &[pointer.into()], "").or_llvm_err()?;
                }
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
                let prefix = if ctx.callable_entries.is_some_and(|entries| entries.borrow().registry.is_some()) {
                    super::super::callable_registry::PREFIX
                } else { 0 };
                // SAFETY: this owned NewClosure allocated exactly this module's prefix.
                let base = unsafe { ctx.builder().build_in_bounds_gep(ctx.types().i8_type(), pointer,
                    &[ctx.types().i64_type().const_int(0u64.wrapping_sub(prefix), true)], "closure_allocation").or_llvm_err()? };
                super::super::object_storage::release_os(ctx.llvm_context(), ctx.builder(),
                    ctx.get_module(), base, bytes + prefix)?;
                ctx.builder().build_unconditional_branch(done).or_llvm_err()?;
                ctx.builder().position_at_end(done);
            }
        }
    }
    Ok(true)
}

/// The emitter publishes this address only after constructing the exact captured
/// environment. Code outside this module can ask for the live adapter but cannot
/// install an ownership recipe for a declared signature.
pub(super) fn adapter<'ctx>(ctx: &FunctionContext<'_, 'ctx>, producer: &super::super::context::CallableProducer)
    -> Result<PointerValue<'ctx>> {
    let ptr = ctx.types().ptr_type();
    if producer.owned_captures.is_none() { return Ok(ptr.const_null()); }
    let c = ctx.llvm_context();
    let ty = c.void_type().fn_type(&[ptr.into(), c.bool_type().into(), c.bool_type().into()], false);
    let f = ctx.get_module().add_function("verum.closure.ownership", ty, Some(verum_llvm::module::Linkage::Private));
    let mut issued = ctx.formation_context(f)?;
    let entry = c.append_basic_block(f, "entry");
    let increment = c.append_basic_block(f, "retain");
    let decrement = c.append_basic_block(f, "release");
    let value = f.get_first_param().or_internal("callable ownership carrier")?;
    let more = f.get_nth_param(1).or_internal("callable ownership transition")?.into_int_value();
    issued.position_at_end(entry);
    issued.builder().build_conditional_branch(more, increment, decrement).or_llvm_err()?;
    issued.position_at_end(increment);
    issued.set_register(0, value);
    issued.record_callable_producer(Reg(0), producer.clone());
    retain(&issued, Reg(0))?;
    issued.builder().build_return(None).or_llvm_err()?;
    issued.position_at_end(decrement);
    issued.emitting_unwind_cleanup = Some(f.get_nth_param(2).or_internal("callable cleanup policy")?.into_int_value());
    let expected = issued.producer_signature(producer)?;
    release(&mut issued, Reg(0), &expected)?;
    issued.builder().build_return(None).or_llvm_err()?;
    Ok(f.as_global_value().as_pointer_value())
}

pub(super) fn transition<'ctx>(ctx: &FunctionContext<'_, 'ctx>, value: BasicValueEnum<'ctx>,
    expected: &TypeRef, increment: bool) -> Result<()> {
    let registry = ctx.callable_entries.and_then(|entries| entries.borrow().registry)
        .ok_or_else(|| LlvmLoweringError::unsupported("native callable copy requires its exact environment producer"))?;
    let ptr = ctx.types().ptr_type();
    let pointer = as_ptr(ctx, value, "stored_callable")?;
    super::check_stored_contract(ctx, pointer, expected, None)?;
    let word = ctx.builder().build_call(registry.lifecycle, &[pointer.into()], "issued_lifecycle")
        .or_llvm_err()?.basic_value_or("callable lifecycle")?.into_int_value();
    let adapter = ctx.builder().build_int_to_ptr(word, ptr, "ownership_adapter").or_llvm_err()?;
    let present = ctx.builder().build_is_not_null(adapter, "owned_environment").or_llvm_err()?;
    let c = ctx.llvm_context();
    let act = c.append_basic_block(ctx.function(), "stored_callable_transition");
    let done = c.append_basic_block(ctx.function(), "stored_callable_done");
    ctx.builder().build_conditional_branch(present, act, done).or_llvm_err()?;
    ctx.position_at_end(act);
    let ty = c.void_type().fn_type(&[ptr.into(), c.bool_type().into(), c.bool_type().into()], false);
    let unwinding = ctx.emitting_unwind_cleanup.unwrap_or_else(|| c.bool_type().const_zero());
    ctx.builder().build_indirect_call(ty, adapter, &[pointer.into(), c.bool_type().const_int(u64::from(increment), false).into(), unwinding.into()], "")
        .or_llvm_err()?;
    ctx.builder().build_unconditional_branch(done).or_llvm_err()?;
    ctx.position_at_end(done);
    Ok(())
}
