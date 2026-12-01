use super::*;

/// Read the live container's address, length and actual element width.
pub(super) fn lower_vector<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    dst: Reg,
    source: Reg,
) -> Result<()> {
    if !ctx.is_slice_register(source.0)
        && ctx.array_storage_fact(source) != Some(ArrayResultFact::List)
        && !ctx.is_list_register(source.0)
    {
        return Err(LlvmLoweringError::UnprovenArrayStorage(
            format!("index tensor requires a List or a slice operand in {}", ctx.function_name()).into(),
        ));
    }
    let container = ctx.reference_value_view(source.0, ctx.get_register(source.0)?)?;
    let container = as_ptr(ctx, container, "index_source")?;
    let inspect = ctx
        .llvm_context()
        .append_basic_block(ctx.function(), "index_source_view");
    let absent = ctx
        .llvm_context()
        .append_basic_block(ctx.function(), "index_source_missing");
    let present = ctx
        .builder()
        .build_is_not_null(container, "index_source_present")
        .or_llvm_err()?;
    ctx.builder()
        .build_conditional_branch(present, inspect, absent)
        .or_llvm_err()?;
    ctx.builder().position_at_end(absent);
    emit_runtime_abort(
        ctx,
        "expected a live USize sequence for an index tensor",
        "index_source_error",
    )?;
    ctx.builder().build_unreachable().or_llvm_err()?;
    ctx.builder().position_at_end(inspect);
    let (data, length, width) = emit_container_view(ctx, container, "tensor_index_input")?;
    let result = call_tensor_runtime_i64(
        ctx,
        "verum_tensor_from_indices",
        &[data, length, width],
        "index_vector",
    )?;
    ctx.set_register(dst.0, result.into());
    Ok(())
}
