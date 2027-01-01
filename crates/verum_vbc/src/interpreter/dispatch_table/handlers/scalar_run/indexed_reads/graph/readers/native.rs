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
    pub(crate) fn native_due(
        &self,
        state: &InterpreterState,
        caller: FunctionId,
        receiver: Reg,
        reference: Value,
        high: u64,
    ) -> Maybe<u64> {
        if state.config.typed_copy_limits.max_work == 0
            || state.config.trace_enabled
            || state.turn_yielded
            || self.plan.values.iter().any(|node| {
                matches!(*node,ValueDef::NumericConstant(id)
                if matches!(state.literal_cache.get(id as usize),Some(Some(_))))
            })
        {
            return None;
        }
        // The two reader grants omit the intervening scalar writes. Check
        // their full union now and again at publication after A commits.
        self.checked_arm(|writes| can_commit_readers(state, caller, receiver, writes, reference))?;
        high.checked_add(u64::from(self.plan.steps) + u64::from(self.steps))
    }

    // Check every word before any publication, even if its version was
    // overwritten. Only the scratch and the immutable plan escape this check.
    pub(super) fn read_native<'a>(
        &'a self,
        state: &InterpreterState,
        words: &'a [i64],
    ) -> Maybe<NativeValues<'a>> {
        let nodes = self.plan.values.as_slice();
        if words.len() != nodes.len() {
            return None;
        }
        for (&node, &raw) in nodes.iter().zip(words) {
            match node {
                ValueDef::Unit if raw == 0 => {}
                ValueDef::FloatTest(..) if matches!(raw, 0 | 1) => {}
                ValueDef::Input(r) if state.get_reg(r).to_bits() == raw as u64 => {}
                ValueDef::FloatArithmetic(..) | ValueDef::NumericConstant(_)
                    if !f64::from_bits(raw as u64).is_nan() => {}
                _ => return None,
            }
        }
        let lanes = NativeValues { nodes, words };
        #[cfg(debug_assertions)]
        {
            let mut check = [Value::unit(); VALUES];
            self.plan.evaluate(state, &mut check, None, 0, None)?;
            for (i, expected) in check[..words.len()].iter().enumerate() {
                debug_assert_eq!(expected.to_bits(), lanes.get(i as Id).to_bits());
            }
        }
        Some(lanes)
    }
}

pub(super) struct NativeValues<'a> {
    nodes: &'a [ValueDef],
    words: &'a [i64],
}

impl NativeValues<'_> {
    #[inline]
    pub(super) fn get(&self, id: Id) -> Value {
        let i = usize::from(id);
        match self.nodes[i] {
            ValueDef::Unit => Value::unit(),
            ValueDef::FloatTest(..) => Value::from_bool(self.words[i] != 0),
            // Inputs already match the guest bits. Non-NaN arithmetic and
            // constants have the same representation in both windows.
            _ => Value::from_bits(self.words[i] as u64),
        }
    }
}
