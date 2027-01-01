//! Validate every scalar version, including dead and retired values.
use super::super::super::FloatOp;
use super::*;
use crate::{
    instruction::{CompareOp, UnaryFloatOp},
    jit::borrowed_run::{GateOp, PairGate},
    module::{ConstId, Constant},
};

impl ReaderEdge {
    #[cold]
    pub(crate) fn pair_gate(&self, module: &VbcModule) -> Maybe<PairGate> {
        let plan = &self.plan;
        if !plan.owners.is_empty()
            || plan.stores != 0
            || plan.integer_reads != 0
            || plan.private_integers != 0
            || plan.values.len() > VALUES
        {
            return None;
        }
        let mut ops = List::with_capacity(plan.values.len());
        let is_float = |op: &GateOp| {
            matches!(
                op,
                GateOp::Input | GateOp::Float(_) | GateOp::Unary(..) | GateOp::Binary(..)
            )
        };
        for node in &plan.values {
            let float = |id: Id| ops.get(usize::from(id)).is_some_and(is_float);
            let op = match *node {
                ValueDef::Input(_) => GateOp::Input,
                ValueDef::Unit => GateOp::Unit,
                ValueDef::NumericConstant(id) => {
                    let Constant::Float(n) = module.get_constant(ConstId(id))? else {
                        return None;
                    };
                    if !n.is_finite() {
                        return None;
                    }
                    GateOp::Float(n.to_bits())
                }
                ValueDef::FloatArithmetic(FloatOp::Binary(
                    op @ (Opcode::AddF | Opcode::SubF | Opcode::MulF),
                    a,
                    b,
                )) if float(a) && float(b) => GateOp::Binary(op, a, b),
                ValueDef::FloatArithmetic(FloatOp::Unary(
                    op @ (UnaryFloatOp::Neg | UnaryFloatOp::Abs),
                    a,
                )) if float(a) => GateOp::Unary(op, a),
                ValueDef::FloatTest(op, a, b) if float(a) && float(b) => GateOp::Compare(
                    match op {
                        Opcode::EqF => CompareOp::Eq,
                        Opcode::NeF => CompareOp::Ne,
                        Opcode::LtF => CompareOp::Lt,
                        Opcode::LeF => CompareOp::Le,
                        Opcode::GtF => CompareOp::Gt,
                        Opcode::GeF => CompareOp::Ge,
                        _ => return None,
                    },
                    a,
                    b,
                ),
                _ => return None,
            };
            ops.push(op);
        }
        if !matches!(ops.get(usize::from(self.test)), Some(GateOp::Compare(..))) {
            return None;
        }
        for d in &self.drops {
            if !d.float || !is_float(ops.get(usize::from(d.source?))?) {
                return None;
            }
        }
        Some(PairGate {
            ops,
            test: self.test,
            required: self.required,
            suffix: false,
        })
    }
    // An active local owner may require a proof specific to one PC.
    pub(crate) fn native_due(&self, state: &InterpreterState, high: u64) -> Maybe<u64> {
        if !state
            .transient
            .local_lists
            .permits_direct_return(state.call_stack.depth(), None)
            || state.config.typed_copy_limits.max_work == 0
            || state.config.trace_enabled
            || state.turn_yielded
            || self.plan.values.iter().any(|node| {
                matches!(*node,ValueDef::NumericConstant(id)
                if matches!(state.literal_cache.get(id as usize),Some(Some(_))))
            })
        {
            return None;
        }
        high.checked_add(u64::from(self.plan.steps) + u64::from(self.steps))
    }

    // Every word represents one version in the original graph. Consume
    // only on the taken path, after the first result was published.
    pub(super) fn read_native(
        &self,
        state: &InterpreterState,
        words: &[i64],
        values: &mut [Value; VALUES],
    ) -> Maybe<()> {
        if words.len() != self.plan.values.len() {
            return None;
        }
        for (i, (&node, &raw)) in self.plan.values.iter().zip(words).enumerate() {
            values[i] = match node {
                ValueDef::Unit if raw == 0 => Value::unit(),
                ValueDef::FloatTest(..) if matches!(raw, 0 | 1) => Value::from_bool(raw != 0),
                ValueDef::Input(r) if state.get_reg(r).to_bits() == raw as u64 => state.get_reg(r),
                ValueDef::FloatArithmetic(..) | ValueDef::NumericConstant(_) => {
                    let f = f64::from_bits(raw as u64);
                    if f.is_nan() {
                        return None;
                    }
                    Value::from_f64(f)
                }
                _ => return None,
            }
        }
        #[cfg(debug_assertions)]
        {
            let mut check = [Value::unit(); VALUES];
            self.plan.evaluate(state, &mut check, None, 0, None)?;
            debug_assert!(
                check
                    .iter()
                    .zip(values.iter())
                    .all(|(left, right)| left.to_bits() == right.to_bits())
            );
        }
        Some(())
    }
}
