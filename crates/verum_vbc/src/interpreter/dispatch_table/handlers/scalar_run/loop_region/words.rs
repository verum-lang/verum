//! An untagged bank is sound only if all loop-carried versions still
//! satisfy the entry contract. A comparison remains Bool even when its
//! bits coincide with 0 or 1. A dropped slot is Unit. Never narrow a
//! value that would allocate, even if its result is dead at the exit.
//! A Float occupies one word of uninterpreted IEEE bits. Its numeric
//! operations use f64, with no conversion or tag test on the carried value.

use super::{
    LANES, Lane, MAX_SMALL_INT, MIN_SMALL_INT, Maybe, Opcode, Plan, Storage, Value, inline_int_i64,
};

const _: () = assert!(LANES <= u128::BITS as usize);

pub(super) struct Layout {
    booleans: u128,
    units: u128,
    floats: u128,
}

impl Layout {
    #[cold]
    pub(super) fn infer(plan: &Plan) -> Maybe<Self> {
        let mut kinds = Self {
            booleans: 0,
            units: 0,
            floats: 0,
        };
        let mut integers = 0_u128;
        for &(id, literal) in &plan.literals {
            if literal.is_unit() {
                kinds.units |= 1 << id;
            } else if literal.is_inline_int() {
                integers |= 1 << id;
            } else if literal.is_float() {
                kinds.floats |= 1 << id;
            } else {
                return None;
            }
        }
        // Infer constraints on versions, never register numbers. A GetE
        // result needs a numeric use to constrain its representation.
        let mut reads = 0_u128;
        for step in &plan.steps {
            let lhs = 1_u128 << step.lhs;
            let rhs = 1_u128 << step.rhs;
            let out = 1_u128 << step.out;
            match step.op {
                Opcode::JmpIf | Opcode::JmpNot => continue,
                Opcode::GetE => {
                    integers |= lhs;
                    reads |= out;
                }
                Opcode::Inc | Opcode::Dec => integers |= lhs | out,
                Opcode::MulI | Opcode::AddI | Opcode::SubI | Opcode::ModI => {
                    integers |= lhs | rhs | out;
                }
                Opcode::CvtIF => {
                    integers |= lhs;
                    kinds.floats |= out;
                }
                Opcode::AddF | Opcode::SubF | Opcode::MulF | Opcode::DivF => {
                    kinds.floats |= lhs | rhs | out;
                }
                Opcode::EqI
                | Opcode::NeI
                | Opcode::LtI
                | Opcode::LeI
                | Opcode::GtI
                | Opcode::GeI => {
                    integers |= lhs | rhs;
                    kinds.booleans |= out;
                }
                _ => return None,
            }
        }
        // Parallel copies on the backedge impose equality in both
        // directions, including through chains of swaps. Each changing
        // pass reaches at least one more vertex of a bounded component.
        let other = kinds.booleans | kinds.units;
        for _ in 0..plan.carried.len() {
            let before = (integers, kinds.floats);
            for &(input, source) in &plan.carried {
                let pair = (1_u128 << input) | (1_u128 << source);
                if pair & other != 0 {
                    return None;
                }
                if pair & integers != 0 {
                    integers |= pair;
                }
                if pair & kinds.floats != 0 {
                    kinds.floats |= pair;
                }
            }
            if before == (integers, kinds.floats) {
                break;
            }
        }
        // Branch-only heterogeneous reads must keep their tags. Unconstrained
        // register inputs still take the checked inline-integer entry.
        if integers & kinds.floats != 0
            || (integers | kinds.floats) & other != 0
            || reads & !(integers | kinds.floats) != 0
        {
            return None;
        }
        Some(kinds)
    }

    #[inline]
    fn float(&self, id: u8) -> bool {
        self.floats & (1 << id) != 0
    }
}

#[inline]
fn layout(plan: &Plan) -> &Layout {
    plan.words
        .as_ref()
        .expect("word bank requires a checked layout")
}

#[inline]
pub(super) fn float_input(raw: Value) -> Maybe<i64> {
    raw.is_float().then(|| raw.to_bits() as i64)
}

impl Lane for i64 {
    const EMPTY: Self = 0;

    #[inline]
    fn input(raw: Value) -> Maybe<Self> {
        raw.is_inline_int().then(|| inline_int_i64(raw))
    }

    #[inline]
    fn bind(raw: Value, id: u8, plan: &Plan) -> Maybe<Self> {
        if layout(plan).float(id) {
            float_input(raw)
        } else {
            Self::input(raw)
        }
    }

    #[inline]
    fn literal(raw: Value) -> Self {
        if raw.is_unit() {
            0
        } else if raw.is_float() {
            raw.to_bits() as i64
        } else {
            inline_int_i64(raw)
        }
    }

    #[inline]
    fn publish(self, id: u8, plan: &Plan) -> Value {
        let layout = layout(plan);
        if layout.booleans & (1 << id) != 0 {
            Value::from_bool(self != 0)
        } else if layout.units & (1 << id) != 0 {
            Value::unit()
        } else if layout.float(id) {
            Value::from_f64(f64::from_bits(self as u64))
        } else {
            Value::from_i64(self)
        }
    }

    #[inline]
    fn evaluate(plan: &Plan, v: &mut [Self; LANES], storage: &Storage<'_>) -> Maybe<()> {
        let layout = layout(plan);
        for step in &plan.steps {
            let a = v[step.lhs as usize];
            let b = || v[step.rhs as usize];
            let n = match step.op {
                Opcode::JmpNot | Opcode::JmpIf => {
                    // Value::is_truthy treats both floating zeroes as true.
                    if (a != 0 || layout.float(step.lhs)) == (step.op == Opcode::JmpIf) {
                        return None;
                    }
                    continue;
                }
                Opcode::GetE if layout.float(step.out) => {
                    // A fresh value crosses the storage boundary on every
                    // read. Its tag cannot be inferred from a previous item.
                    storage.read_float(step.rhs, a)?
                }
                Opcode::GetE => storage.read_int(step.rhs, a)?,
                Opcode::CvtIF => (a as f64).to_bits() as i64,
                Opcode::AddF | Opcode::SubF | Opcode::MulF | Opcode::DivF => {
                    let (result, _) = super::float_arith::binary(
                        step.op,
                        f64::from_bits(a as u64),
                        f64::from_bits(b() as u64),
                    )?;
                    // NaN payloads can overlap the tag space. Leave the
                    // whole uncommitted round to ordinary Value::from_f64
                    // handling, even if the result would later be killed.
                    if result.is_nan() {
                        return None;
                    }
                    result.to_bits() as i64
                }
                Opcode::LtI => i64::from(a < b()),
                Opcode::LeI => i64::from(a <= b()),
                Opcode::GtI => i64::from(a > b()),
                Opcode::GeI => i64::from(a >= b()),
                Opcode::EqI => i64::from(a == b()),
                Opcode::NeI => i64::from(a != b()),
                // A signed remainder is bounded by its inline dividend.
                Opcode::ModI => a.checked_rem(b())?,
                op => {
                    let result = match op {
                        Opcode::Inc => a + 1,
                        Opcode::Dec => a - 1,
                        _ => super::super::arithmetic(op, a, b())?,
                    };
                    if !(MIN_SMALL_INT..=MAX_SMALL_INT).contains(&result) {
                        return None;
                    }
                    result
                }
            };
            v[step.out as usize] = n;
        }
        Some(())
    }
}
