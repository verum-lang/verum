//! Typed, freestanding decimal exponential and nearest-even quotient operations.
use super::*;
use verum_llvm::memory_buffer::MemoryBuffer;
use verum_llvm::values::FloatValue;

/// The module owns the exact linked bodies. Never select a foreign declaration
/// by name. Copy the destination triple and layout before linking portable IR.
fn runtime<'ctx>(ctx: &FunctionContext<'_, 'ctx>) -> Result<[FunctionValue<'ctx>; 2]> {
    let cache = ctx
        .float_math_runtime
        .or_internal("missing module-owned floating operations")?;
    if let Some(functions) = cache.get() {
        return Ok(*functions);
    }
    let module = ctx.get_module();
    let ir = ctx
        .llvm_context()
        .create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
            include_bytes!("../float_math.ll"),
            "VBC floating operations",
        ))
        .map_err(|error| LlvmLoweringError::internal(error.to_string()))?;
    ir.set_triple(&module.get_triple());
    ir.set_data_layout(&module.get_data_layout());
    let reserve = |source: &str| -> Result<verum_common::Text> {
        let mut name = verum_common::Text::from(source);
        while module.get_function(&name).is_some() || module.get_global(&name).is_some() {
            name.push('_');
        }
        ir.get_function(source)
            .or_internal("missing floating operation body")?
            .as_global_value()
            .set_name(&name);
        Ok(name)
    };
    let exp = reserve("verum_exp10")?;
    let rem = reserve("verum_remquo")?;
    module
        .link_in_module(ir)
        .map_err(|error| LlvmLoweringError::internal(error.to_string()))?;
    let functions = [
        module
            .get_function(&exp)
            .or_internal("exp10 operation was not linked")?,
        module
            .get_function(&rem)
            .or_internal("remquo operation was not linked")?,
    ];
    for function in functions {
        function.set_linkage(verum_llvm::module::Linkage::Internal);
    }
    cache
        .set(functions)
        .map_err(|_| LlvmLoweringError::internal("duplicate floating emitter"))?;
    Ok(functions)
}

pub(super) fn lower<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    dst: Reg,
    lhs: Reg,
    rhs: Option<Reg>,
    ty: &TypeRef,
) -> Result<()> {
    let module = ctx
        .vbc_module()
        .or_internal("floating operation requires declaration metadata")?;
    if module.header.version_minor < verum_vbc::format::FLOAT_MATH_VERSION {
        return Err(LlvmLoweringError::unsupported(
            "typed floating operations require VBC 2.140",
        ));
    }
    let precision = verum_vbc::type_layout::float_math_width_with(ty, |id| module.get_type(id))
        .map_err(LlvmLoweringError::type_lowering)?;
    let Some(width) = precision else {
        // A linked module can retain a generic template alongside the complete
        // specializations. Executing that template cannot invent a width.
        emit_runtime_abort(ctx, "unresolved floating witness", "float_witness")?;
        ctx.builder().build_unreachable().or_llvm_err()?;
        let dead = ctx
            .llvm_context()
            .append_basic_block(ctx.function(), "float_unresolved");
        ctx.builder().position_at_end(dead);
        ctx.set_register(dst.0, ctx.types().i64_type().get_undef().into());
        return Ok(());
    };
    let [exp, rem] = runtime(ctx)?;
    let b = ctx.builder();
    let wide = ctx.types().f64_type();
    let word = ctx.types().i64_type();
    let round = |value: FloatValue<'ctx>| -> Result<FloatValue<'ctx>> {
        if width == verum_vbc::instruction::FloatWidth::F64 {
            return Ok(value);
        }
        let narrow = b
            .build_float_trunc(value, ctx.types().f32_type(), "math_f32")
            .or_llvm_err()?;
        b.build_float_ext(narrow, wide, "math_wide").or_llvm_err()
    };
    let operand = |reg: Reg| -> Result<FloatValue<'ctx>> {
        let value = ctx.get_register(reg.0)?;
        let value = match value {
            BasicValueEnum::FloatValue(f) if f.get_type() == wide => f,
            BasicValueEnum::FloatValue(f)
                if width == verum_vbc::instruction::FloatWidth::F32
                    && f.get_type().get_bit_width() == 32 =>
            {
                b.build_float_ext(f, wide, "math_operand").or_llvm_err()?
            }
            BasicValueEnum::IntValue(i)
                if i.get_type() == word
                    && (ctx.is_float_register(reg.0) || ctx.is_prescan_float_register(reg.0)) =>
            {
                b.build_bit_cast(i, wide, "math_load")
                    .or_llvm_err()?
                    .into_float_value()
            }
            _ => {
                return Err(LlvmLoweringError::type_lowering(
                    "invalid floating operand carrier",
                ));
            }
        };
        round(value)
    };
    let x = operand(lhs)?;
    if let Some(rhs) = rhs {
        let y = operand(rhs)?;
        let pair = b
            .build_call(rem, &[x.into(), y.into()], "remquo")
            .or_llvm_err()?
            .basic_value_or("missing remquo result")?
            .into_struct_value();
        let r = b
            .build_extract_value(pair, 0, "remainder")
            .or_llvm_err()?
            .into_float_value();
        let q = b
            .build_extract_value(pair, 1, "quotient")
            .or_llvm_err()?
            .into_int_value();
        let raw = b
            .build_bit_cast(round(r)?, word, "remainder_bits")
            .or_llvm_err()?
            .into_int_value();
        let runtime = RuntimeLowering::new(ctx.llvm_context());
        let tuple = runtime.lower_pack(b, ctx.get_module(), &[raw, q])?;
        ctx.set_register(dst.0, tuple.into());
        ctx.set_tuple_element_types(dst.0, vec![ty.clone(), TypeRef::Concrete(TypeId::INT)]);
    } else {
        let value = b
            .build_call(exp, &[x.into()], "exp10")
            .or_llvm_err()?
            .basic_value_or("missing exp10 result")?
            .into_float_value();
        let value = round(value)?;
        ctx.set_register(dst.0, value.into());
        ctx.mark_float_register(dst.0);
    }
    Ok(())
}
