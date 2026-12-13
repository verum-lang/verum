//! Scalar bit transport. A Float32 register is widened to binary64 in both
//! tiers. Build the NaN cases with integer instructions so FPTrunc and FPExt
//! cannot quiet a signalling NaN or change the sign or payload.
use super::*;
use verum_llvm::values::FloatValue;
use verum_vbc::type_layout::{
    NumericRepresentation::{Float, Integer},
    scalar_bitcast_with,
};

pub(super) fn narrow_bits<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
    value: FloatValue<'ctx>,
) -> Result<IntValue<'ctx>> {
    let b = ctx.builder();
    let word = ctx.types().i64_type();
    let k = |n| word.const_int(n, false);
    let bits = b
        .build_bit_cast(value, word, "wide_bits")
        .or_llvm_err()?
        .into_int_value();
    let abs = b
        .build_and(bits, k(0x7fff_ffff_ffff_ffff), "magnitude")
        .or_llvm_err()?;
    let nan = b
        .build_int_compare(IntPredicate::UGT, abs, k(0x7ff0_0000_0000_0000), "nan")
        .or_llvm_err()?;
    let sign = b
        .build_right_shift(bits, k(32), false, "shift_sign")
        .or_llvm_err()?;
    let sign = b.build_and(sign, k(0x8000_0000), "sign").or_llvm_err()?;
    let fraction = b
        .build_right_shift(bits, k(29), false, "shift_fraction")
        .or_llvm_err()?;
    let fraction = b
        .build_and(fraction, k(0x007f_ffff), "fraction")
        .or_llvm_err()?;
    let empty = b
        .build_int_compare(IntPredicate::EQ, fraction, k(0), "empty_payload")
        .or_llvm_err()?;
    let fraction = b
        .build_select(empty, k(1), fraction, "nonzero_payload")
        .or_llvm_err()?
        .into_int_value();
    let header = b
        .build_or(sign, k(0x7f80_0000), "nan_header")
        .or_llvm_err()?;
    let payload = b.build_or(header, fraction, "nan32").or_llvm_err()?;
    let small = b
        .build_float_trunc(value, ctx.types().f32_type(), "narrow")
        .or_llvm_err()?;
    let ordinary = b
        .build_bit_cast(small, ctx.types().i32_type(), "f32_bits")
        .or_llvm_err()?
        .into_int_value();
    let ordinary = b
        .build_int_z_extend(ordinary, word, "bits32")
        .or_llvm_err()?;
    Ok(b.build_select(nan, payload, ordinary, "binary32")
        .or_llvm_err()?
        .into_int_value())
}

pub(super) fn widen_bits<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
    bits: IntValue<'ctx>,
) -> Result<FloatValue<'ctx>> {
    let b = ctx.builder();
    let word = ctx.types().i64_type();
    let k = |n| word.const_int(n, false);
    let abs = b
        .build_and(bits, k(0x7fff_ffff), "magnitude")
        .or_llvm_err()?;
    let nan = b
        .build_int_compare(IntPredicate::UGT, abs, k(0x7f80_0000), "nan")
        .or_llvm_err()?;
    let sign = b.build_and(bits, k(0x8000_0000), "sign").or_llvm_err()?;
    let sign = b.build_left_shift(sign, k(32), "wide_sign").or_llvm_err()?;
    let fraction = b
        .build_and(bits, k(0x007f_ffff), "fraction")
        .or_llvm_err()?;
    let fraction = b
        .build_left_shift(fraction, k(29), "wide_fraction")
        .or_llvm_err()?;
    let header = b
        .build_or(sign, k(0x7ff0_0000_0000_0000), "nan_header")
        .or_llvm_err()?;
    let payload = b.build_or(header, fraction, "nan64").or_llvm_err()?;
    let small = b
        .build_int_truncate(bits, ctx.types().i32_type(), "bits32")
        .or_llvm_err()?;
    let ordinary = b
        .build_bit_cast(small, ctx.types().f32_type(), "binary32")
        .or_llvm_err()?
        .into_float_value();
    let ordinary = b
        .build_float_ext(ordinary, ctx.types().f64_type(), "widen")
        .or_llvm_err()?;
    let ordinary = b
        .build_bit_cast(ordinary, word, "wide_bits")
        .or_llvm_err()?
        .into_int_value();
    let result = b
        .build_select(nan, payload, ordinary, "binary64")
        .or_llvm_err()?
        .into_int_value();
    Ok(
        b.build_bit_cast(result, ctx.types().f64_type(), "wide_float")
            .or_llvm_err()?
            .into_float_value(),
    )
}

pub(super) fn lower<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    dst: Reg,
    src: Reg,
    source: &TypeRef,
    target: &TypeRef,
) -> Result<()> {
    let module = ctx
        .vbc_module()
        .or_internal("bitcast requires declaration metadata")?;
    let plan = scalar_bitcast_with(source, target, |id| module.get_type(id))
        .map_err(LlvmLoweringError::type_lowering)?;
    let Some((source, target)) = plan else {
        // The generic body may coexist with materialized specializations. An
        // actual call without substituted witnesses must never produce a value.
        emit_runtime_abort(
            ctx,
            "bitcast requires both type witnesses",
            "bitcast_unresolved",
        )?;
        ctx.builder().build_unreachable().or_llvm_err()?;
        let dead = ctx
            .llvm_context()
            .append_basic_block(ctx.function(), "bitcast_dead");
        ctx.builder().position_at_end(dead);
        ctx.set_register(dst.0, ctx.types().i64_type().get_undef().into());
        return Ok(());
    };
    let value = ctx.get_register(src.0)?;
    let b = ctx.builder();
    let word = ctx.types().i64_type();
    let bad =
        || LlvmLoweringError::type_lowering("bitcast source does not match the scalar declaration");
    let raw = match (source, value) {
        (Integer { bits: 128, .. }, BasicValueEnum::IntValue(i))
            if i.get_type().get_bit_width() == 128 =>
        {
            i
        }
        (Integer { bits: 1..=64, .. }, BasicValueEnum::IntValue(i))
            if i.get_type().get_bit_width() <= 64 =>
        {
            as_i64(ctx, value, "bitcast_integer")?
        }
        (Float { bits }, BasicValueEnum::FloatValue(_) | BasicValueEnum::IntValue(_)) => {
            let float = as_f64(ctx, value, "bitcast_source")?;
            if bits == 32 {
                narrow_bits(ctx, float)?
            } else {
                b.build_bit_cast(float, word, "float_bits")
                    .or_llvm_err()?
                    .into_int_value()
            }
        }
        _ => return Err(bad()),
    };
    let result: BasicValueEnum<'ctx> = match target {
        Integer { bits: 64 | 128, .. } => raw.into(),
        Integer {
            bits: width @ (8 | 16 | 32),
            signed,
        } => {
            let shift = word.const_int(u64::from(64 - width), false);
            let high = b
                .build_left_shift(raw, shift, "bitcast_high")
                .or_llvm_err()?;
            b.build_right_shift(high, shift, signed, "bitcast_result")
                .or_llvm_err()?
                .into()
        }
        Float { bits: 32 } => widen_bits(ctx, raw)?.into(),
        Float { bits: 64 } => b
            .build_bit_cast(raw, ctx.types().f64_type(), "bitcast_float")
            .or_llvm_err()?,
        _ => {
            return Err(LlvmLoweringError::type_lowering(
                "unsupported bitcast destination width",
            ));
        }
    };
    ctx.set_register(dst.0, result);
    if matches!(target, Float { .. }) {
        ctx.mark_float_register(dst.0);
    }
    Ok(())
}
