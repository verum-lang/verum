//! Portable binary64 integral rounding, shared by the CPU and MLIR emitters.
//! Each step immediately produces an SSA value in the receiving backend.
//! No floating-to-integer conversion, temporary instruction list or runtime call.
use verum_common::Maybe;
use verum_vbc::instruction::UnaryFloatOp;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Integral {
    Trunc,
    Floor,
    Ceil,
    Round,
}

/// Integer operations only. Values are 64-bit words or one-bit predicates.
pub(crate) enum Step<V> {
    Const(u64),
    And(V, V),
    Or(V, V),
    Xor(V, V),
    Shl(V, V),
    Shr(V, V),
    Add(V, V),
    Sub(V, V),
    Eq(V, V),
    Ne(V, V),
    Ult(V, V),
    Uge(V, V),
    Select(V, V, V),
}

impl Integral {
    pub(crate) fn for_op(op: UnaryFloatOp) -> Maybe<Self> {
        Some(match op {
            UnaryFloatOp::Trunc => Self::Trunc,
            UnaryFloatOp::Floor => Self::Floor,
            UnaryFloatOp::Ceil => Self::Ceil,
            UnaryFloatOp::Round => Self::Round,
            _ => return None,
        })
    }

    pub(crate) fn lower<V: Copy, E>(
        self,
        raw: V,
        mut emit: impl FnMut(Step<V>, &'static str) -> Result<V, E>,
    ) -> Result<V, E> {
        use Step::*;
        let zero = emit(Const(0), "zero")?;
        let bit = emit(Const(1), "bit")?;
        let one = emit(Const(1.0f64.to_bits()), "one")?;
        let sign_bit = emit(Const(1 << 63), "sign.bit")?;
        let sign = emit(And(raw, sign_bit), "float.sign")?;
        let mag = emit(Xor(raw, sign), "float.mag")?;
        // Below one the result is signed zero or one. From 2^52 on,
        // binary64 is already integral, or a special retained bit-for-bit.
        let small = emit(Ult(mag, one), "below.one")?;
        let width = emit(Const(52), "mantissa.width")?;
        let cutoff = emit(Const(1023 + 52), "integral.limit")?;
        let exp = emit(Shr(mag, width), "biased.exp")?;
        let large = emit(Uge(exp, cutoff), "integral.or.special")?;
        let count = emit(Sub(cutoff, exp), "fraction.bits")?;
        // Even the unselected shift must be defined at either extreme.
        let low_six = emit(Const(63), "low.six")?;
        let shift = emit(And(count, low_six), "shift")?;
        let unit = emit(Shl(bit, shift), "integer.unit")?;
        let mask = emit(Sub(unit, bit), "fraction.mask")?;
        let discarded = emit(And(mag, mask), "discarded")?;
        let base = emit(Sub(mag, discarded), "whole")?;
        let whole = emit(Select(small, zero, base), "truncated")?;

        let rounded = if self == Self::Trunc {
            whole
        } else {
            let step = emit(Select(small, one, unit), "increment")?;
            let next = emit(Add(whole, step), "next.integer")?;
            let advance = if self == Self::Round {
                let half = emit(Shr(unit, bit), "half.unit")?;
                let half_float = emit(Const(0.5f64.to_bits()), "half.float")?;
                let threshold = emit(Select(small, half_float, half), "round.threshold")?;
                let rest = emit(Sub(mag, whole), "round.rest")?;
                emit(Uge(rest, threshold), "ties.away")?
            } else {
                let nonzero = emit(Ne(mag, whole), "nonintegral")?;
                let direction = if self == Self::Floor {
                    Ne(sign, zero)
                } else {
                    Eq(sign, zero)
                };
                let outward = emit(direction, "outward")?;
                emit(And(nonzero, outward), "adjust")?
            };
            emit(Select(advance, next, whole), "rounded")?
        };
        let magnitude = emit(Select(large, mag, rounded), "rounded.mag")?;
        emit(Or(sign, magnitude), "signed.result")
    }
}
