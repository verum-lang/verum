//! Prove the generic reads in a scalar List to packed table conversion.
//! Array layouts never follow declaration spelling or last-emitted order.
use super::InstructionFlow;
use crate::llvm::{
    Result,
    array_storage::scalar_lists::{Facts, NAT, ScalarList, Value, WORD, assign, scalar, upper},
};
use verum_common::{Map, Maybe};
use verum_vbc::{
    VbcModule,
    encoding::PackedArrayLayout,
    instruction::{Instruction as I, MemSubOpcode as Mem, Reg},
};

#[derive(Clone, Default)]
struct State {
    facts: Facts,
    // Only the true edge may refine the comparison. A bypass edge
    // entering the body removes this proof at the join.
    refinement: Maybe<(usize, Reg)>,
}

fn merge(prior: &mut State, incoming: &State) -> bool {
    let old = prior.facts.len();
    let mut widened = false;
    if prior.refinement != incoming.refinement {
        widened = prior.refinement.take().is_some();
    }
    prior.facts.retain(|reg, value| {
        let Some(next) = incoming.facts.get(reg) else {
            return false;
        };
        if *value == *next {
            return true;
        }
        // Widen a changing induction variable at most twice. The comparison
        // on the successful edge restores its useful upper bound.
        if let (Some(a), Some(b)) = (value.upper(), next.upper()) {
            let new = Value::Word(if a <= NAT && b <= NAT { NAT } else { WORD });
            widened |= *value != new;
            *value = new;
            return true;
        }
        false
    });
    widened || prior.facts.len() != old
}

fn table_step(op: &I, pc: usize, facts: &mut Facts) -> Maybe<()> {
    let I::MemExtended { sub_op, operands } = op else {
        return None;
    };
    let op = PackedArrayLayout::for_subopcode(*sub_op)?
        .decode(operands, &mut 0)
        .ok()?;
    let [a, b, c] = op.regs;
    match Mem::from_byte(*sub_op)? {
        Mem::NewTypedArray if matches!(op.format, 2 | 4 | 8) => {
            let Value::Constant(length) = *facts.get(&b)? else {
                return None;
            };
            if length <= 0 || a == b || a == c || b == c {
                return None;
            }
            length.checked_mul(i64::from(op.format))?;
            upper(facts, c)?;
            assign(facts, a, Some(Value::Table(pc, op.format, length as u64)));
        }
        Mem::TypedArrayStore => {
            let Value::Table(_, width, length) = *facts.get(&a)? else {
                return None;
            };
            upper(facts, c)?;
            if op.format != width || upper(facts, b)? >= length {
                return None;
            }
        }
        Mem::TypedArrayLoad => {
            let Value::Table(_, width, length) = *facts.get(&b)? else {
                return None;
            };
            if op.format != width || upper(facts, c)? >= length {
                return None;
            }
            assign(facts, a, Some(Value::Word(WORD)));
        }
        _ => return None,
    }
    Some(())
}

impl InstructionFlow {
    pub(in crate::llvm) fn scalar_list_reads(
        &self,
        module: &VbcModule,
        body: &[I],
        selected: impl Fn(u32, u8) -> Maybe<ScalarList>,
    ) -> Result<Maybe<Map<usize, (Reg, usize, ScalarList)>>> {
        if body.is_empty() || body.len() > 4096 || self.entry_is_target {
            return Ok(None);
        }
        let mut reads = Map::new();
        let mut valid = true;
        let mut stored = false;
        self.propagate(
            body,
            State::default(),
            &State::default(),
            |block, state| {
                let facts = &mut state.facts;
                if let Some((entry, cond)) = state.refinement.take()
                    && entry == block.start
                    && let Some(Value::Below(index, bound)) = facts.get(&cond).copied()
                    && let Some(max) = upper(facts, index)
                    && max <= NAT
                {
                    facts.insert(index, Value::Word(max.min(bound - 1)));
                }
                for pc in block {
                    if !valid {
                        return;
                    }
                    let op = &body[pc];
                    match op {
                        I::Call { dst, func_id, args } => {
                            facts.clear();
                            if let Some(source) = selected(*func_id, args.count) {
                                facts.insert(*dst, Value::List(pc, source));
                            }
                        }
                        I::GetE { dst, arr, idx } => {
                            let Some(Value::List(site, source)) = facts.get(arr).copied() else {
                                valid = false;
                                return;
                            };
                            valid &= upper(facts, *idx).is_some_and(|n| n < source.length);
                            reads.insert(pc, (*arr, site, source));
                            assign(facts, *dst, Some(Value::Word(source.maximum)));
                        }
                        I::SetE { .. } | I::Len { .. } => valid = false,
                        I::MemExtended { sub_op, .. }
                            if matches!(
                                Mem::from_byte(*sub_op),
                                Some(Mem::NewTypedArray | Mem::TypedArrayStore)
                            ) =>
                        {
                            valid &= table_step(op, pc, facts).is_some();
                            stored |= *sub_op == Mem::TypedArrayStore.to_byte();
                        }
                        I::MemExtended { sub_op, .. }
                            if *sub_op == Mem::TypedArrayLoad.to_byte()
                                && facts
                                    .values()
                                    .any(|v| matches!(v, Value::List(..) | Value::Table(..))) =>
                        {
                            valid &= table_step(op, pc, facts).is_some();
                        }
                        I::JmpNot { cond, offset } if *offset != 1 => {
                            state.refinement = Some((pc + 1, *cond))
                        }
                        I::JmpIf { cond, offset } if *offset != 1 => {
                            state.refinement = pc
                                .checked_add_signed(*offset as isize)
                                .map(|target| (target, *cond));
                        }
                        I::TryBegin { .. }
                        | I::TryEnd
                        | I::Jmp { .. }
                        | I::JmpNot { .. }
                        | I::JmpIf { .. }
                        | I::Nop => {}
                        _ if scalar(module, facts, op).is_some() => {}
                        // Calls, aliases through references, releases and opaque
                        // operations cannot preserve any proof on a successor.
                        _ => facts.clear(),
                    }
                    valid &= facts.len() <= 128;
                }
            },
            merge,
        )?;
        Ok((valid && stored && !reads.is_empty()).then_some(reads))
    }
}
