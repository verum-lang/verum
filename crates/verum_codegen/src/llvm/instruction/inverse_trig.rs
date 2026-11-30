//! Freestanding lowering of the scalar arcsine and arccosine operations.
use super::{as_f64, build_binary_intrinsic_f64, build_round_intrinsic, read_reg_varlen};
use crate::llvm::{
    context::FunctionContext,
    error::{BuildExt, LlvmLoweringError, Result},
};
use verum_llvm::FloatPredicate;
use verum_vbc::instruction::MathSubOpcode;

/// Descending power coefficients of the degree-11 Chebyshev interpolant of
/// (asin(sqrt(z))/sqrt(z) - 1)/z on [0, 1/4], using the 12 roots of T12.
/// Factoring out x³ retains signed zero and the leading bits of small inputs.
const ASIN_CORRECTION: [f64; 12] = [
    0.028169218060881414,
    -0.010749050339697808,
    0.01603551434914882,
    0.0078029494773533175,
    0.011875494382636922,
    0.013929652902326633,
    0.017355259955786323,
    0.02237204763174451,
    0.03038194736709848,
    0.044642857103423646,
    0.07500000000020764,
    0.1666666666666665,
];

pub(super) fn lower<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    op: MathSubOpcode,
    operands: &[u8],
) -> Result<()> {
    let mut cursor = 0;
    let dst = read_reg_varlen(operands, &mut cursor)?;
    let src = read_reg_varlen(operands, &mut cursor)?;
    if cursor != operands.len() {
        return Err(LlvmLoweringError::internal(
            "inverse trigonometric operation requires two registers",
        ));
    }
    let f64_ty = ctx.types().f64_type();
    let precision = if matches!(op, MathSubOpcode::AsinF32 | MathSubOpcode::AcosF32) {
        ctx.types().f32_type()
    } else {
        f64_ty
    };
    let input = as_f64(ctx, ctx.get_register(src)?, "trig_input")?;
    let operand = ctx
        .builder()
        .build_float_cast(input, precision, "trig_operand")
        .or_llvm_err()?;
    let x = ctx
        .builder()
        .build_float_cast(operand, f64_ty, "trig_x")
        .or_llvm_err()?;
    let magnitude = build_round_intrinsic(ctx, "llvm.fabs.f64", "trig_abs", x)?;
    let half = f64_ty.const_float(0.5);
    let outer = ctx
        .builder()
        .build_float_compare(FloatPredicate::OGT, magnitude, half, "half_angle")
        .or_llvm_err()?;

    // Above 1/2, acos(|x|) = 2 asin(sqrt((1-|x|)/2)). Keep the exact
    // reduced square for the polynomial. Out-of-domain inputs reach sqrt
    // with a negative argument and propagate its NaN.
    let gap = ctx
        .builder()
        .build_float_sub(f64_ty.const_float(1.0), magnitude, "trig_gap")
        .or_llvm_err()?;
    let half_gap = ctx
        .builder()
        .build_float_mul(gap, half, "half_gap")
        .or_llvm_err()?;
    let square = ctx
        .builder()
        .build_float_mul(magnitude, magnitude, "trig_square")
        .or_llvm_err()?;
    let z = ctx
        .builder()
        .build_select(outer, half_gap, square, "reduced_square")
        .or_llvm_err()?
        .into_float_value();
    let root = build_round_intrinsic(ctx, "llvm.sqrt.f64", "half_root", half_gap)?;
    let u = ctx
        .builder()
        .build_select(outer, root, magnitude, "reduced_argument")
        .or_llvm_err()?
        .into_float_value();
    let mut polynomial = f64_ty.const_float(ASIN_CORRECTION[0]);
    for &coefficient in &ASIN_CORRECTION[1..] {
        let product = ctx
            .builder()
            .build_float_mul(z, polynomial, "asin_product")
            .or_llvm_err()?;
        polynomial = ctx
            .builder()
            .build_float_add(f64_ty.const_float(coefficient), product, "asin_polynomial")
            .or_llvm_err()?;
    }
    let cubic = ctx
        .builder()
        .build_float_mul(u, z, "trig_cubic")
        .or_llvm_err()?;
    let correction = ctx
        .builder()
        .build_float_mul(cubic, polynomial, "asin_correction")
        .or_llvm_err()?;
    let angle = ctx
        .builder()
        .build_float_add(u, correction, "asin_reduced")
        .or_llvm_err()?;
    let twice = ctx
        .builder()
        .build_float_add(angle, angle, "double_angle")
        .or_llvm_err()?;

    let half_pi = f64_ty.const_float(std::f64::consts::FRAC_PI_2);
    let result = if matches!(op, MathSubOpcode::AsinF64 | MathSubOpcode::AsinF32) {
        let complement = ctx
            .builder()
            .build_float_sub(half_pi, twice, "asin_complement")
            .or_llvm_err()?;
        let unsigned = ctx
            .builder()
            .build_select(outer, complement, angle, "asin_abs")
            .or_llvm_err()?
            .into_float_value();
        build_binary_intrinsic_f64(ctx, "llvm.copysign.f64", "asin", unsigned, x)?
    } else {
        let signed = build_binary_intrinsic_f64(ctx, "llvm.copysign.f64", "signed_asin", angle, x)?;
        let central = ctx
            .builder()
            .build_float_sub(half_pi, signed, "acos_central")
            .or_llvm_err()?;
        let negative = ctx
            .builder()
            .build_float_compare(FloatPredicate::OLT, x, f64_ty.const_zero(), "trig_negative")
            .or_llvm_err()?;
        let reflected = ctx
            .builder()
            .build_float_sub(
                f64_ty.const_float(std::f64::consts::PI),
                twice,
                "acos_reflected",
            )
            .or_llvm_err()?;
        let edge = ctx
            .builder()
            .build_select(negative, reflected, twice, "acos_edge")
            .or_llvm_err()?
            .into_float_value();
        ctx.builder()
            .build_select(outer, edge, central, "acos")
            .or_llvm_err()?
            .into_float_value()
    };
    let rounded = ctx
        .builder()
        .build_float_cast(result, precision, "trig_rounded")
        .or_llvm_err()?;
    let carrier = ctx
        .builder()
        .build_float_cast(rounded, f64_ty, "trig_result")
        .or_llvm_err()?;
    ctx.set_register(dst, carrier.into());
    ctx.mark_float_register(dst);
    Ok(())
}
