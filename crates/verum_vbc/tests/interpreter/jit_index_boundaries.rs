use super::*;
use BinaryIntOp::{Add, Mul, Sub};

const MIN: i64 = i64::MIN;
const MAX: i64 = i64::MAX;

fn span(lo: i64, hi: i64) -> Range {
    Range {
        lo,
        hi,
        ..Range::ANY
    }
}

#[test]
fn arithmetic_rejects_even_one_wrapping_corner() {
    let inputs = [
        span(MIN, MIN + 1),
        span(-4, -1),
        Range::exact(-1),
        span(-2, 3),
        Range::exact(0),
        Range::exact(1),
        span(1, 2),
        span(MAX - 1, MAX),
        Range::ANY,
    ];
    for lhs in inputs {
        for rhs in inputs {
            for op in [Add, Sub, Mul] {
                let mut lo = i128::MAX;
                let mut hi = i128::MIN;
                for a in [lhs.lo as i128, lhs.hi as i128] {
                    for b in [rhs.lo as i128, rhs.hi as i128] {
                        let v = match op {
                            Add => a + b,
                            Sub => a - b,
                            Mul => a * b,
                            _ => unreachable!(),
                        };
                        lo = lo.min(v);
                        hi = hi.max(v);
                    }
                }
                let expected = i64::try_from(lo)
                    .ok()
                    .zip(i64::try_from(hi).ok())
                    .map(|(l, h)| span(l, h));
                assert_eq!(lhs.binary(op, rhs), expected, "{lhs:?} {op:?} {rhs:?}");
            }
        }
    }
}

#[test]
fn arithmetic_and_divergent_paths_forget_view_relations() {
    let x = Range {
        length_of: Some(0),
        below: Some(1),
        ..span(1, 4)
    };
    for op in [Add, Sub, Mul] {
        for (a, b) in [(x, Range::exact(2)), (Range::exact(2), x)] {
            let r = a.binary(op, b).unwrap();
            assert_eq!((r.length_of, r.below), (None, None));
        }
    }
    assert!(x.binary(BinaryIntOp::Div, Range::exact(1)).is_none());
    for widen in [false, true] {
        let mut joined = x;
        joined.join(
            Range {
                below: Some(2),
                ..x
            },
            widen,
        );
        assert_eq!((joined.length_of, joined.below), (Some(0), None));
        joined.join(
            Range {
                length_of: None,
                ..x
            },
            widen,
        );
        assert_eq!(joined, span(1, 4));
    }
}

#[test]
fn widening_stabilizes_and_never_recovers_a_lost_bound() {
    let mut state = span(0, 7);
    state.join(span(1, 8), false);
    assert_eq!(state, span(0, 8));
    state.join(span(1, 9), true);
    assert_eq!(state, span(0, MAX));
    state.join(span(-1, 7), true);
    assert_eq!(state, Range::ANY);
    state.join(Range::exact(0), true);
    assert_eq!(state, Range::ANY);
}

#[test]
fn only_strict_order_proves_below_and_neither_proves_nonnegative() {
    let len = Range {
        length_of: Some(2),
        ..span(0, 7)
    };
    for strict in [false, true] {
        let mut regs = [Range::ANY, len];
        ordered(&mut regs, Reg(0), Reg(1), strict);
        assert_eq!(regs[0].lo, MIN);
        assert_eq!(regs[0].hi, if strict { 6 } else { 7 });
        assert_eq!(regs[0].below, strict.then_some(2));
    }
    for (lhs, rhs) in [
        (span(MAX - 1, MAX), Range::ANY),
        (Range::ANY, span(MIN, MIN + 1)),
    ] {
        let mut regs = [lhs, rhs];
        ordered(&mut regs, Reg(0), Reg(1), true);
        assert_eq!(regs, [Range::exact(lhs.lo), Range::exact(rhs.hi)]);
    }
}
