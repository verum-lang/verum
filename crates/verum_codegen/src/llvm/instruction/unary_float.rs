//! Direct VBC scalar operations on the binary64 register carrier.
//!
//! LLVM may turn a rounding intrinsic into an external libm call on a
//! baseline x86-64 target (SSE4.1 is optional). Use the target's native
//! rounding instructions on AArch64 and integer fields elsewhere. Never
//! convert an arbitrary Float to i64: the out-of-range case is poison.
use super::{
    BasicValueEnum, BuildExt, FunctionContext, IntPredicate, LlvmLoweringError, Reg, Result,
    UnaryFloatOp, UnaryIntOp, as_f64, build_round_intrinsic, target_is_aarch64,
};
use crate::binary64::{Integral, Step};
use verum_common::Maybe;
use verum_llvm::values::FloatValue;

pub(super) fn polymorphic(op: UnaryIntOp) -> Maybe<UnaryFloatOp> {
    match op {
        UnaryIntOp::Neg => Some(UnaryFloatOp::Neg),
        UnaryIntOp::Abs => Some(UnaryFloatOp::Abs),
        UnaryIntOp::Inc | UnaryIntOp::Dec => None,
    }
}

pub(super) fn emit<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    op: UnaryFloatOp,
    dst: Reg,
    value: BasicValueEnum<'ctx>,
) -> Result<()> {
    let x = as_f64(ctx, value, "funary_src")?;
    let result = lower(ctx, op, x)?;
    ctx.set_register(dst.0, result.into());
    ctx.mark_float_register(dst.0);
    Ok(())
}

fn lower<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    op: UnaryFloatOp,
    x: FloatValue<'ctx>,
) -> Result<FloatValue<'ctx>> {
    use UnaryFloatOp::*;
    match op {
        Neg => ctx.builder().build_float_neg(x, "fneg").or_llvm_err(),
        // Clearing the sign bit also handles -0 and negative NaNs. Neither
        // a signed integer abs of the bits nor a comparison does this.
        Abs => build_round_intrinsic(ctx, "llvm.fabs.f64", "fabs", x),
        Recip => {
            return ctx
                .builder()
                .build_float_div(x.get_type().const_float(1.0), x, "recip")
                .or_llvm_err();
        }
        Fract => {
            // This includes the subtraction at signed zero and infinity.
            let integral = integral(ctx, Integral::Trunc, x)?;
            return ctx
                .builder()
                .build_float_sub(x, integral, "fract")
                .or_llvm_err();
        }
        Signum => signum(ctx, x),
        _ => {
            let mode = Integral::for_op(op).ok_or_else(|| {
                LlvmLoweringError::internal(format!("Float unary op {op:?} requires intrinsic"))
            })?;
            integral(ctx, mode, x)
        }
    }
}

fn signum<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    x: FloatValue<'ctx>,
) -> Result<FloatValue<'ctx>> {
    let b = ctx.builder();
    let int = ctx.types().i64_type();
    let c = |n| int.const_int(n, false);
    let raw = b
        .build_bit_cast(x, int, "float.bits")
        .or_llvm_err()?
        .into_int_value();
    let sign = b.build_and(raw, c(1 << 63), "float.sign").or_llvm_err()?;
    let mag = b.build_xor(raw, sign, "float.mag").or_llvm_err()?;
    // signum(-0) = -1. Both NaN signs remain NaNs.
    let nan = b
        .build_int_compare(IntPredicate::UGT, mag, c(f64::INFINITY.to_bits()), "is.nan")
        .or_llvm_err()?;
    let rounded = b
        .build_select(nan, mag, c(1.0_f64.to_bits()), "signum.mag")
        .or_llvm_err()?
        .into_int_value();
    let result = b.build_or(sign, rounded, "signed.result").or_llvm_err()?;
    Ok(b.build_bit_cast(result, x.get_type(), "unary.float")
        .or_llvm_err()?
        .into_float_value())
}

fn integral<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    mode: Integral,
    x: FloatValue<'ctx>,
) -> Result<FloatValue<'ctx>> {
    if target_is_aarch64(ctx.get_module()) {
        let intrinsic = match mode {
            Integral::Trunc => "llvm.trunc.f64",
            Integral::Floor => "llvm.floor.f64",
            Integral::Ceil => "llvm.ceil.f64",
            Integral::Round => "llvm.round.f64",
        };
        return build_round_intrinsic(ctx, intrinsic, "rounded", x);
    }

    let b = ctx.builder();
    let int = ctx.types().i64_type();
    let raw = b
        .build_bit_cast(x, int, "float.bits")
        .or_llvm_err()?
        .into_int_value();
    let result = mode.lower(raw, |step, name| {
        use Step::*;
        match step {
            Const(n) => Ok(int.const_int(n, false)),
            And(a, bits) => b.build_and(a, bits, name).or_llvm_err(),
            Or(a, bits) => b.build_or(a, bits, name).or_llvm_err(),
            Xor(a, bits) => b.build_xor(a, bits, name).or_llvm_err(),
            Shl(a, count) => b.build_left_shift(a, count, name).or_llvm_err(),
            Shr(a, count) => b.build_right_shift(a, count, false, name).or_llvm_err(),
            Add(a, rhs) => b.build_int_add(a, rhs, name).or_llvm_err(),
            Sub(a, rhs) => b.build_int_sub(a, rhs, name).or_llvm_err(),
            Eq(a, rhs) => b
                .build_int_compare(IntPredicate::EQ, a, rhs, name)
                .or_llvm_err(),
            Ne(a, rhs) => b
                .build_int_compare(IntPredicate::NE, a, rhs, name)
                .or_llvm_err(),
            Ult(a, rhs) => b
                .build_int_compare(IntPredicate::ULT, a, rhs, name)
                .or_llvm_err(),
            Uge(a, rhs) => b
                .build_int_compare(IntPredicate::UGE, a, rhs, name)
                .or_llvm_err(),
            Select(cond, yes, no) => b
                .build_select(cond, yes, no, name)
                .or_llvm_err()
                .map(|v| v.into_int_value()),
        }
    })?;
    Ok(b.build_bit_cast(result, x.get_type(), "unary.float")
        .or_llvm_err()?
        .into_float_value())
}
