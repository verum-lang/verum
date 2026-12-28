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
            let integral = integral_or_sign(ctx, Trunc, x)?;
            return ctx
                .builder()
                .build_float_sub(x, integral, "fract")
                .or_llvm_err();
        }
        Signum | Trunc | Floor | Ceil | Round => integral_or_sign(ctx, op, x),
        _ => {
            return Err(LlvmLoweringError::internal(format!(
                "Float unary op {op:?} requires intrinsic"
            )));
        }
    }
}

fn integral_or_sign<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    op: UnaryFloatOp,
    x: FloatValue<'ctx>,
) -> Result<FloatValue<'ctx>> {
    use UnaryFloatOp::*;
    if target_is_aarch64(ctx.get_module()) {
        let intrinsic = match op {
            Trunc => Some("llvm.trunc.f64"),
            Floor => Some("llvm.floor.f64"),
            Ceil => Some("llvm.ceil.f64"),
            Round => Some("llvm.round.f64"),
            _ => None,
        };
        if let Some(name) = intrinsic {
            return build_round_intrinsic(ctx, name, "rounded", x);
        }
    }

    let b = ctx.builder();
    let int = ctx.types().i64_type();
    let c = |n| int.const_int(n, false);
    let raw = b
        .build_bit_cast(x, int, "float.bits")
        .or_llvm_err()?
        .into_int_value();
    let sign = b.build_and(raw, c(1 << 63), "float.sign").or_llvm_err()?;
    let mag = b.build_xor(raw, sign, "float.mag").or_llvm_err()?;
    let one = c(1.0_f64.to_bits());
    let choose = |cond, yes, no, name| {
        b.build_select(cond, yes, no, name)
            .or_llvm_err()
            .map(|v| v.into_int_value())
    };
    let rounded = if op == Signum {
        // signum(-0) = -1. Both NaN signs remain NaNs.
        let nan = b
            .build_int_compare(IntPredicate::UGT, mag, c(f64::INFINITY.to_bits()), "is.nan")
            .or_llvm_err()?;
        choose(nan, mag, one, "signum.mag")?
    } else {
        // Three disjoint regions: below one, finite with 1..52
        // fractional bits, and already integral (including specials).
        let small = b
            .build_int_compare(IntPredicate::ULT, mag, one, "below.one")
            .or_llvm_err()?;
        let exp = b
            .build_right_shift(mag, c(52), false, "biased.exp")
            .or_llvm_err()?;
        let large = b
            .build_int_compare(IntPredicate::UGE, exp, c(1075), "integral.or.special")
            .or_llvm_err()?;
        let count = b
            .build_int_sub(c(1075), exp, "fraction.bits")
            .or_llvm_err()?;
        // Even unselected arms must not emit an out-of-range shift.
        let shift = b.build_and(count, c(63), "shift").or_llvm_err()?;
        let unit = b
            .build_left_shift(c(1), shift, "integer.unit")
            .or_llvm_err()?;
        let mask = b.build_int_sub(unit, c(1), "fraction.mask").or_llvm_err()?;
        let fractional = b.build_and(mag, mask, "discarded").or_llvm_err()?;
        let base = b.build_int_sub(mag, fractional, "whole").or_llvm_err()?;
        let whole = choose(small, c(0), base, "truncated")?;
        let result = if op == Trunc {
            whole
        } else {
            let step = choose(small, one, unit, "increment")?;
            let next = b.build_int_add(whole, step, "next.integer").or_llvm_err()?;
            let advance = if op == Round {
                let half = b
                    .build_right_shift(unit, c(1), false, "half.unit")
                    .or_llvm_err()?;
                let threshold = choose(small, c(0.5_f64.to_bits()), half, "round.threshold")?;
                let rest = b.build_int_sub(mag, whole, "round.rest").or_llvm_err()?;
                b.build_int_compare(IntPredicate::UGE, rest, threshold, "ties.away")
                    .or_llvm_err()?
            } else {
                let nonzero = b
                    .build_int_compare(IntPredicate::NE, mag, whole, "nonintegral")
                    .or_llvm_err()?;
                let direction = if op == Floor {
                    IntPredicate::NE
                } else {
                    IntPredicate::EQ
                };
                let outward = b
                    .build_int_compare(direction, sign, c(0), "outward")
                    .or_llvm_err()?;
                b.build_and(nonzero, outward, "adjust").or_llvm_err()?
            };
            choose(advance, next, whole, "rounded")?
        };
        choose(large, mag, result, "rounded.mag")?
    };
    let result = b.build_or(sign, rounded, "signed.result").or_llvm_err()?;
    Ok(b.build_bit_cast(result, x.get_type(), "unary.float")
        .or_llvm_err()?
        .into_float_value())
}
