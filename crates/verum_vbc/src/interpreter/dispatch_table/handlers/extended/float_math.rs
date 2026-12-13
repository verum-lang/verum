//! Scalar arithmetic used by the typed floating instructions. The matching
//! LLVM operations use the same reduction, evaluation order and quotient bits.

/// For finite results, reduce x to k log10(2) + r with |r ln(10)| <= ln(2)/2.
/// The high part has 41 significant bits so its product with every possible k
/// is exact. Splitting the power-of-two scale keeps both factors normal, even
/// when the rounded result is subnormal or k is 1024.
pub(super) fn exp10(x: f64) -> f64 {
    if x.is_nan() {
        return f64::NAN;
    }
    if x >= 309.0 {
        return f64::INFINITY;
    }
    if x <= -324.0 {
        return 0.0;
    }
    let k = (x * std::f64::consts::LOG2_10 + if x < 0.0 { -0.5 } else { 0.5 }) as i32;
    let r = (x - f64::from(k) * 0.30102999566383914) - f64::from(k) * 1.42050232272661e-13;
    let t = r * std::f64::consts::LN_10;
    // Taylor expansion through degree 15. The omitted tail at ln(2)/2 is
    // less than 4e-21. Keep the final addition to 1 until after multiplying.
    let mut p = 7.647163731819816e-13;
    for coefficient in [
        1.1470745597729725e-11,
        1.6059043836821613e-10,
        2.08767569878681e-9,
        2.505210838544172e-8,
        2.755731922398589e-7,
        2.7557319223985893e-6,
        2.48015873015873e-5,
        0.0001984126984126984,
        0.001388888888888889,
        0.008333333333333333,
        0.041666666666666664,
        0.16666666666666666,
        0.5,
        1.0,
        1.0,
    ] {
        p = p * t + coefficient;
    }
    let scale = |n: i32| f64::from_bits(((n + 1023) as u64) << 52);
    let hi = k.clamp(-1022, 1023);
    (p * scale(k - hi)) * scale(hi)
}

/// Restoring binary division. Doubling a finite divisor is exact up to the
/// final comparison. Each subtraction is exact by Sterbenz's lemma. Each
/// loop spans at most the 2098 binary64 exponents, including subnormals.
/// Never form x/y or round that quotient in a floating register.
pub(super) fn remquo(x: f64, y: f64) -> (f64, i64) {
    if !x.is_finite() || y.is_nan() || y == 0.0 {
        return (f64::NAN, 0);
    }
    if !y.is_finite() || x == 0.0 {
        return (x, 0);
    }
    let mut r = x.abs();
    let divisor = y.abs();
    let mut shifted = divisor;
    while shifted + shifted <= r {
        shifted += shifted;
    }
    let mut q = 0_i64;
    loop {
        let take = r >= shifted;
        if take {
            r -= shifted;
        }
        q = ((q << 1) | i64::from(take)) & 127;
        if shifted == divisor {
            break;
        }
        shifted *= 0.5;
    }
    // Compare r to y - r instead of y / 2, which can underflow. At a tie
    // the low quotient bit decides which of the two integers is even.
    let complement = divisor - r;
    if r > complement || (r == complement && q & 1 != 0) {
        r = -complement;
        q = (q + 1) & 127;
    }
    if x.is_sign_negative() {
        r = -r;
    }
    if x.is_sign_negative() != y.is_sign_negative() {
        q = -q;
    }
    (r, q)
}
