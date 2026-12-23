use super::*;

fn is_sequence(ctx: &FunctionContext<'_, '_>, source: Reg) -> bool {
    ctx.is_slice_register(source.0)
        || ctx.is_list_register(source.0)
        || ctx.array_storage_fact(source) == Some(ArrayResultFact::List)
}

/// Read the live container's address, length and actual element width.
pub(super) fn lower_vector<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    dst: Reg,
    source: Reg,
) -> Result<()> {
    if !is_sequence(ctx, source) {
        return Err(LlvmLoweringError::UnprovenArrayStorage(
            format!(
                "index tensor requires a List or a slice operand in {}",
                ctx.function_name()
            )
            .into(),
        ));
    }
    let (data, length, width) = geometry(ctx, source)?;
    let result = call_tensor_runtime_i64(
        ctx,
        "verum_tensor_from_indices",
        &[data, length, width],
        "index_vector",
    )?;
    ctx.set_register(dst.0, result.into());
    Ok(())
}

pub(super) fn slice<'ctx>(ctx: &mut FunctionContext<'_, 'ctx>, operands: &[u8]) -> Result<()> {
    let [dst, source, bounds] = exact_operand_registers(operands)?;
    if !is_sequence(ctx, bounds) {
        return Err(LlvmLoweringError::UnprovenArrayStorage(
            format!("tensor slicing requires a List or a slice of bounds in {}", ctx.function_name()).into(),
        ));
    }
    let source = as_i64(ctx, ctx.get_register(source.0)?, "tensor_storage")?;
    let (data, length, width) = geometry(ctx, bounds)?;
    let result = call_tensor_runtime_i64(
        ctx, "verum_tensor_slice_storage", &[source, data, length, width], "sliced_tensor",
    )?;
    ctx.set_register(dst.0, result.into());
    Ok(())
}

fn geometry<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    source: Reg,
) -> Result<(IntValue<'ctx>, IntValue<'ctx>, IntValue<'ctx>)> {
    let container = ctx.reference_value_view(source.0, ctx.get_register(source.0)?)?;
    let container = as_ptr(ctx, container, "tensor_sequence")?;
    let inspect = ctx
        .llvm_context()
        .append_basic_block(ctx.function(), "tensor_sequence_view");
    let absent = ctx
        .llvm_context()
        .append_basic_block(ctx.function(), "tensor_sequence_missing");
    let present = ctx
        .builder()
        .build_is_not_null(container, "tensor_sequence_present")
        .or_llvm_err()?;
    ctx.builder()
        .build_conditional_branch(present, inspect, absent)
        .or_llvm_err()?;
    ctx.builder().position_at_end(absent);
    emit_runtime_abort(
        ctx,
        "expected a live tensor sequence",
        "index_source_error",
    )?;
    ctx.builder().build_unreachable().or_llvm_err()?;
    ctx.builder().position_at_end(inspect);
    emit_container_view(ctx, container, "tensor_sequence")
}

pub(super) fn numeric_value<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
    reg: Reg,
) -> Result<verum_llvm::values::FloatValue<'ctx>> {
    let value = ctx.get_register(reg.0)?;
    let float = ctx.types().f64_type();
    if scalar_reg_is_float(ctx, reg.0, value) {
        return Ok(coerce_value(ctx, value, float.into(), "tensor_real")?.into_float_value());
    }
    let integer = as_i64(ctx, value, "tensor_integer")?;
    ctx.builder()
        .build_signed_int_to_float(integer, float, "tensor_number")
        .or_llvm_err()
}

fn shape_geometry<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    source: Reg,
) -> Result<(IntValue<'ctx>, IntValue<'ctx>, IntValue<'ctx>)> {
    let word = ctx.types().i64_type();
    if is_sequence(ctx, source) {
        geometry(ctx, source)
    } else {
        let dimension = ctx.get_register(source.0)?;
        let declared_integer = ctx
            .get_scalar_register_type(source.0)
            .and_then(verum_vbc::TypeId::from_well_known_scalar_name)
            .is_some_and(verum_vbc::TypeId::is_integer);
        let integer_constant = matches!(
            ctx.array_storage_fact(source),
            Some(ArrayResultFact::Integer(_))
        );
        if !declared_integer && !integer_constant {
            return Err(LlvmLoweringError::UnprovenArrayStorage(
                format!("unresolved tensor shape operand in {}", ctx.function_name()).into(),
            ));
        }
        let extent = as_i64(ctx, dimension, "tensor_extent")?;
        let temp = ctx
            .builder()
            .build_alloca(word, "tensor_single_extent")
            .or_llvm_err()?;
        ctx.builder().build_store(temp, extent).or_llvm_err()?;
        let data = ctx
            .builder()
            .build_ptr_to_int(temp, word, "tensor_single_data")
            .or_llvm_err()?;
        Ok((data, word.const_int(1, false), word.const_int(8, false)))
    }
}

pub(super) fn reshape<'ctx>(ctx: &mut FunctionContext<'_, 'ctx>, operands: &[u8]) -> Result<()> {
    let [dst, source, shape] = exact_operand_registers(operands)?;
    let input = as_i64(ctx, ctx.get_register(source.0)?, "tensor_storage")?;
    let (data, rank, width) = shape_geometry(ctx, shape)?;
    let result = call_tensor_runtime_i64(
        ctx,
        "verum_tensor_reshape",
        &[data, rank, width, input],
        "reshaped_tensor",
    )?;
    ctx.set_register(dst.0, result.into());
    Ok(())
}

/// A numeric sequence and its shape are two independent container views.
/// A caller's output dtype cannot determine the input lane representation.
pub(super) fn from_slice<'ctx>(ctx: &mut FunctionContext<'_, 'ctx>, operands: &[u8]) -> Result<()> {
    let [dst, values, shape, dtype] = exact_operand_registers(operands)?;
    let word = ctx.types().i64_type();
    let (axes, rank, axis_width) = shape_geometry(ctx, shape)?;
    let (source, length, width, lane) = if is_sequence(ctx, values) {
        let lane = match ctx
            .get_generic_type_args(values.0)
            .and_then(|args| args.first())
        {
            Some(TypeRef::Concrete(TypeId::FLOAT | TypeId::F32)) => 0,
            Some(TypeRef::Concrete(TypeId::INT | TypeId::I32)) => 1,
            // PTR, ISize and USize share a wire ID. It cannot prove a
            // numeric element or select signed versus unsigned conversion.
            Some(TypeRef::Concrete(TypeId::U64 | TypeId::U32)) => 2,
            _ => {
                return Err(LlvmLoweringError::unsupported(format!(
                    "tensor data requires an established numeric element type in {}",
                    ctx.function_name()
                )));
            }
        };
        let (data, length, width) = geometry(ctx, values)?;
        (data, length, width, lane)
    } else {
        let input = ctx.get_register(values.0)?;
        let integer = ctx
            .get_scalar_register_type(values.0)
            .and_then(TypeId::from_well_known_scalar_name)
            .is_some_and(TypeId::is_integer)
            || matches!(
                ctx.array_storage_fact(values),
                Some(ArrayResultFact::Integer(_))
            );
        if !integer && !scalar_reg_is_float(ctx, values.0, input) {
            return Err(LlvmLoweringError::UnprovenArrayStorage(
                format!("unresolved tensor data operand in {}", ctx.function_name()).into(),
            ));
        }
        let scalar = numeric_value(ctx, values)?;
        let slot = ctx
            .builder()
            .build_alloca(ctx.types().f64_type(), "tensor_single_value")
            .or_llvm_err()?;
        ctx.builder().build_store(slot, scalar).or_llvm_err()?;
        let ptr = ctx
            .builder()
            .build_ptr_to_int(slot, word, "tensor_single_address")
            .or_llvm_err()?;
        (ptr, word.const_int(1, false), word.const_int(8, false), 0)
    };
    let dtype = as_i64(ctx, ctx.get_register(dtype.0)?, "tensor_dtype")?;
    let result = call_tensor_runtime_i64(
        ctx,
        "verum_tensor_from_sequence",
        &[
            axes,
            rank,
            axis_width,
            source,
            dtype,
            length,
            width,
            word.const_int(lane, false),
        ],
        "tensor_from_sequence",
    )?;
    ctx.set_register(dst.0, result.into());
    Ok(())
}

/// Both constructors accept a scalar extent or a sequence of dimensions.
/// Lower a zero initializer through the checked sequence constructor too:
/// the address of a List must never be used as an allocation count.
pub(super) fn zeroed<'ctx>(ctx: &mut FunctionContext<'_, 'ctx>, operands: &[u8]) -> Result<()> {
    let [dst, shape, dtype] = exact_operand_registers(operands)?;
    construct(ctx, dst, shape, None, dtype)
}

pub(super) fn fill<'ctx>(ctx: &mut FunctionContext<'_, 'ctx>, operands: &[u8]) -> Result<()> {
    let [dst, shape, value, dtype] = exact_operand_registers(operands)?;
    construct(ctx, dst, shape, Some(value), dtype)
}

fn construct<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    dst: Reg,
    shape: Reg,
    value: Option<Reg>,
    dtype: Reg,
) -> Result<()> {
    let word = ctx.types().i64_type();
    let (data, length, width) = shape_geometry(ctx, shape)?;
    let scalar = match value {
        Some(reg) => numeric_value(ctx, reg)?,
        None => ctx.types().f64_type().const_float(0.0),
    };
    let dtype = as_i64(ctx, ctx.get_register(dtype.0)?, "tensor_dtype")?;
    let signature = word.fn_type(
        &[
            word.into(),
            word.into(),
            word.into(),
            ctx.types().f64_type().into(),
            word.into(),
        ],
        false,
    );
    let fill = super::super::error::get_or_declare_function(
        ctx.get_module(),
        "verum_tensor_fill_sequence",
        signature,
    );
    let result = ctx
        .builder()
        .build_call(
            fill,
            &[
                data.into(),
                length.into(),
                width.into(),
                scalar.into(),
                dtype.into(),
            ],
            "filled_tensor",
        )
        .or_llvm_err()?
        .basic_value_or("filled tensor result")?;
    ctx.set_register(dst.0, result);
    Ok(())
}

pub(super) fn set<'ctx>(ctx: &mut FunctionContext<'_, 'ctx>, operands: &[u8]) -> Result<()> {
    let [dst, source, index, value] = exact_operand_registers(operands)?;
    let input = as_i64(ctx, ctx.get_register(source.0)?, "tensor_source")?;
    let index = as_i64(ctx, ctx.get_register(index.0)?, "tensor_index")?;
    let scalar = numeric_value(ctx, value)?;
    let copy = call_tensor_runtime_i64(ctx, "verum_tensor_clone", &[input], "updated_tensor")?;
    let word = ctx.types().i64_type();
    let signature = ctx.types().void_type().fn_type(
        &[word.into(), word.into(), ctx.types().f64_type().into()],
        false,
    );
    let set = super::super::error::get_or_declare_function(
        ctx.get_module(),
        "verum_tensor_set_scalar",
        signature,
    );
    ctx.builder()
        .build_call(set, &[copy.into(), index.into(), scalar.into()], "")
        .or_llvm_err()?;
    ctx.set_register(dst.0, copy.into());
    Ok(())
}
