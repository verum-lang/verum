//! Checked and saturating arithmetic at the VBC-declared integer precision.

use super::*;
use verum_vbc::instruction::BoundedIntegerOp;

pub(super) fn lower<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    op: BoundedIntegerOp,
    dst: Reg,
    lhs: Reg,
    rhs: Reg,
    ty: &TypeRef,
) -> Result<()> {
    let module = ctx
        .vbc_module()
        .or_internal("bounded integer operation requires a VBC module")?;
    if module.header.version_minor < verum_vbc::format::BOUNDED_INTEGER_VERSION {
        return Err(LlvmLoweringError::unsupported(
            "bounded integer arithmetic requires VBC 2.147",
        ));
    }
    // A generic body can receive its first concrete witness after archive
    // validation. Identify the selected instance at the failing instruction.
    let diagnostic = |reason: &str| {
        let declaration = match ty {
            TypeRef::Concrete(id) => id.well_known_name(),
            _ => None,
        };
        let witness = declaration
            .map(|name| name.to_owned())
            .unwrap_or_else(|| format!("{ty:?}"));
        LlvmLoweringError::type_lowering(format!(
            "{reason} in {} at VBC instruction {} ({op:?}<{witness}>, r{}, r{})",
            ctx.function().get_name().to_string_lossy(),
            ctx.current_vbc_instr_idx(),
            lhs.0,
            rhs.0,
        ))
    };
    if let Some(caller) = ctx.vbc_body() {
        for reg in [lhs, rhs] {
            verum_vbc::type_layout::check_integer_parameter(module, caller, reg, ty)
                .map_err(diagnostic)?;
        }
    }
    let layout = verum_vbc::type_layout::bounded_integer_with(ty, |id| module.get_type(id))
        .map_err(diagnostic)?;
    let Some((bits, signed)) = layout else {
        // As for typed floating operations, a retained generic template
        // cannot execute without a substituted declaration.
        emit_runtime_abort(ctx, "unresolved bounded integer witness", "integer_witness")?;
        ctx.builder().build_unreachable().or_llvm_err()?;
        let dead = ctx
            .llvm_context()
            .append_basic_block(ctx.function(), "integer_unresolved");
        ctx.builder().position_at_end(dead);
        ctx.set_register(dst.0, ctx.types().i64_type().get_undef().into());
        return Ok(());
    };
    let narrow = ctx.llvm_context().custom_width_int_type(bits);
    let input = |reg: Reg| {
        let BasicValueEnum::IntValue(value) = ctx.get_register(reg.0)? else {
            return Err(LlvmLoweringError::unsupported(
                "bounded arithmetic requires an integer register",
            ));
        };
        match value.get_type().get_bit_width() {
            width if width == bits => Ok(value),
            64 => ctx
                .builder()
                .build_int_truncate(value, narrow, "integer_input")
                .or_llvm_err(),
            _ => Err(LlvmLoweringError::unsupported(
                "integer register width disagrees with its declaration",
            )),
        }
    };
    let (a, b) = (input(lhs)?, input(rhs)?);
    use BoundedIntegerOp::*;
    let operation = match op {
        CheckedAdd | SaturatingAdd => "add",
        CheckedSub | SaturatingSub => "sub",
        CheckedMul | SaturatingMul => "mul",
    };
    let prefix = if signed { "s" } else { "u" };
    let name = format!("llvm.{prefix}{operation}.with.overflow.i{bits}");
    let (raw, overflow) = build_overflow_intrinsic_pair(ctx, &name, a, b, "bounded")?;
    let mut result = raw.into_int_value();
    if !op.checked() {
        let ty = a.get_type();
        let limit = if signed {
            let sign = if op == SaturatingMul {
                ctx.builder()
                    .build_xor(a, b, "product_sign")
                    .or_llvm_err()?
            } else {
                a
            };
            let negative = ctx
                .builder()
                .build_int_compare(IntPredicate::SLT, sign, ty.const_zero(), "lower_limit")
                .or_llvm_err()?;
            let high = 1u64 << (bits - 1);
            ctx.builder()
                .build_select(
                    negative,
                    ty.const_int(high, false),
                    ty.const_int(high - 1, false),
                    "signed_limit",
                )
                .or_llvm_err()?
                .into_int_value()
        } else if op == SaturatingSub {
            ty.const_zero()
        } else {
            ty.const_int(u64::MAX >> (64 - bits), false)
        };
        result = ctx
            .builder()
            .build_select(overflow, limit, result, "saturated")
            .or_llvm_err()?
            .into_int_value();
    }
    // The word ABI carries a canonical sign or zero extension. Build Maybe
    // only after widening the payload, leaving the overflow flag untouched.
    if bits < 64 {
        let word = ctx.types().i64_type();
        result = if signed {
            ctx.builder()
                .build_int_s_extend(result, word, "signed_result")
                .or_llvm_err()?
        } else {
            ctx.builder()
                .build_int_z_extend(result, word, "unsigned_result")
                .or_llvm_err()?
        };
    }
    let value = if op.checked() {
        build_maybe_int_wrap(ctx, result, overflow, "bounded_checked")?
    } else {
        result.into()
    };
    ctx.set_register(dst.0, value);
    Ok(())
}
