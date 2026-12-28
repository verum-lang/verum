//! An untagged bank is sound only if all loop-carried versions still
//! satisfy the entry contract. A comparison remains Bool even when its
//! bits coincide with 0 or 1. A dropped slot is Unit. Never narrow a
//! value that would allocate, even if its result is dead at the exit.

use super::{
    LANES, Lane, MAX_SMALL_INT, MIN_SMALL_INT, Maybe, Opcode, Plan, Storage, Value, inline_int_i64,
};

const _: () = assert!(LANES <= u128::BITS as usize);

pub(super) struct Layout {
    booleans: u128,
    units: u128,
}

impl Layout {
    #[cold]
    pub(super) fn infer(plan: &Plan) -> Maybe<Self> {
        let mut kinds = Self {
            booleans: 0,
            units: 0,
        };
        for &(id, literal) in &plan.literals {
            if literal.is_unit() {
                kinds.units |= 1 << id;
            } else if !literal.is_inline_int() {
                return None;
            }
        }
        // Inputs are checked on entry. Each non-literal version has a
        // single definition. Branches consume truthiness but never write.
        // A read feeding only truthiness or an output may legitimately
        // produce heterogeneous elements. Preserve tagged execution there.
        let mut unconstrained = 0u128;
        for step in &plan.steps {
            let binary = match step.op {
                Opcode::JmpIf | Opcode::JmpNot => continue,
                Opcode::GetE => {
                    unconstrained |= 1 << step.out;
                    false
                }
                Opcode::Inc | Opcode::Dec => false,
                Opcode::MulI | Opcode::AddI | Opcode::SubI | Opcode::ModI => true,
                Opcode::EqI
                | Opcode::NeI
                | Opcode::LtI
                | Opcode::LeI
                | Opcode::GtI
                | Opcode::GeI => {
                    kinds.booleans |= 1 << step.out;
                    true
                }
                _ => return None,
            };
            unconstrained &= !(1 << step.lhs);
            if binary {
                unconstrained &= !(1 << step.rhs);
            }
            if !kinds.integer(step.lhs) || (binary && !kinds.integer(step.rhs)) {
                return None;
            }
        }
        if unconstrained != 0 {
            return None;
        }
        plan.carried
            .iter()
            .all(|&(_, source)| kinds.integer(source))
            .then_some(kinds)
    }

    fn integer(&self, id: u8) -> bool {
        (self.booleans | self.units) & (1 << id) == 0
    }
}

impl Lane for i64 {
    const EMPTY: Self = 0;

    #[inline]
    fn input(raw: Value) -> Maybe<Self> {
        raw.is_inline_int().then(|| inline_int_i64(raw))
    }

    #[inline]
    fn literal(raw: Value) -> Self {
        if raw.is_unit() {
            0
        } else {
            inline_int_i64(raw)
        }
    }

    #[inline]
    fn publish(self, id: u8, plan: &Plan) -> Value {
        let layout = plan
            .words
            .as_ref()
            .expect("word bank requires a checked layout");
        if layout.booleans & (1 << id) != 0 {
            Value::from_bool(self != 0)
        } else if layout.units & (1 << id) != 0 {
            Value::unit()
        } else {
            Value::from_i64(self)
        }
    }

    #[inline]
    fn evaluate(plan: &Plan, v: &mut [Self; LANES], storage: &Storage<'_>) -> Maybe<()> {
        for step in &plan.steps {
            let a = v[step.lhs as usize];
            let b = || v[step.rhs as usize];
            let n = match step.op {
                Opcode::JmpNot | Opcode::JmpIf => {
                    if (a != 0) == (step.op == Opcode::JmpIf) {
                        return None;
                    }
                    continue;
                }
                Opcode::GetE => storage.read_int(step.rhs, a)?,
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
