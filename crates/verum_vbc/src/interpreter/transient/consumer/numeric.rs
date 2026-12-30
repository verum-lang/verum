//! Prove the operands or the guarded bypass of a future method call.
//! A bypass is checked afresh on the return from each producer frame.
//! An observed unary projection fixes the route for a raw inline integer at
//! this exact unbound site. The same selector on any other carrier is open.
use super::{Body, I, Reg, VbcModule, decode_instruction};
use crate::{
    instruction::{BinaryIntOp, CompareOp},
    interpreter::{
        InterpreterState,
        env_flags::{self, Flag},
        transient::MethodGuards,
    },
    module::{ConstId, Constant},
    value::{MAX_SMALL_INT, MIN_SMALL_INT, Value},
};
use verum_common::{List, Maybe};

#[derive(Clone, Copy)]
enum Source {
    // Pre-return caller register, or the incoming projection. A move
    // copies this provenance, not a pointer to a mutable register.
    Input(Reg),
    Projected,
}

#[derive(Clone, Copy)]
enum Word {
    Source(Source),
    Inline,
    Literal(i64),
    // Signed arithmetic can allocate a boxed i64 in the value table.
    // It still cannot call user code or inspect another caller operand.
    Signed,
}

enum Obligation {
    Method {
        pc: u32,
        resume: u32,
        confirmed: bool,
    },
    // A live condition can bypass the entire method arm. A cached proof
    // authenticates the edge only, never the values deciding that edge.
    Bypass {
        left: Source,
        right: Source,
        op: CompareOp,
        on_true: bool,
        test: Reg,
        copies: List<(Reg, Source)>,
    },
}

pub(in crate::interpreter::transient) struct Prefix {
    obligation: Obligation,
    distance: u64,
    inputs: List<Reg>,
    literals: List<ConstId>,
}

impl Prefix {
    // All inputs are values of the caller before its first write to that
    // physical slot. Never mistake the old test destination for a number.
    #[cold]
    pub(super) fn prove(
        module: &VbcModule,
        body: &Body<'_>,
        mut pc: usize,
        result: Reg,
        condition: Reg,
        projection: Reg,
        methods: MethodGuards,
    ) -> Maybe<Self> {
        let [resume, 0] = methods.resumes else {
            return None;
        };
        if resume == 0 {
            return None;
        }
        let mut facts = List::new();
        facts.push((projection, Word::Source(Source::Projected)));
        let mut inputs = List::new();
        let mut literals = List::new();
        for distance in 1..=32 {
            let at = pc;
            let mut read = |reg: Reg| {
                if let Some((_, kind)) = facts.iter().rev().find(|(r, _)| *r == reg) {
                    return Some(*kind);
                }
                if reg == condition || reg == result {
                    return None;
                }
                if !inputs.contains(&reg) {
                    inputs.push(reg);
                }
                Some(Word::Source(Source::Input(reg)))
            };
            let (dst, kind) = match decode_instruction(body.wire, &mut pc).ok()? {
                I::Mov { dst, src } => (dst, read(src)?),
                I::CmpI { dst, op, a, b } if methods.skip_edge.is_some() => {
                    let (from, to) = methods.skip_edge?;
                    let (offset, on_true) = match decode_instruction(body.wire, &mut pc).ok()? {
                        I::JmpIf { cond, offset } if cond == dst => (offset, true),
                        I::JmpNot { cond, offset } if cond == dst => (offset, false),
                        _ => return None,
                    };
                    // Exactly the forward edge checked by method_region.
                    // Its destination was walked with the usual handler
                    // roots and cannot reach a method before replacement.
                    if dst == result
                        || pc != usize::from(from)
                        || from >= resume
                        || to < resume
                        || pc.checked_add_signed(offset as isize)? != usize::from(to)
                    {
                        return None;
                    }
                    let (Word::Source(left), Word::Source(right)) = (read(a)?, read(b)?) else {
                        return None;
                    };
                    return Some(Self {
                        obligation: Obligation::Bypass {
                            left,
                            right,
                            op,
                            on_true,
                            test: dst,
                            // A move already names the original version of a
                            // value. Keep these terms for the other arm as
                            // well, instead of decoding this prefix twice.
                            copies: facts
                                .into_iter()
                                .skip(1)
                                .map(|(r, w)| {
                                    let Word::Source(src) = w else {
                                        return None;
                                    };
                                    Some((r, src))
                                })
                                .collect::<Maybe<List<_>>>()?,
                        },
                        distance: distance + 1,
                        inputs,
                        literals,
                    });
                }
                // Only moves of register values may precede the comparison.
                // Neither boxed arithmetic nor a potentially shadowed load
                // is speculated on the other side of a frame return.
                _ if methods.skip_edge.is_some() => return None,
                I::LoadI { dst, value } => (dst, Word::Literal(value)),
                I::LoadK { dst, const_id } => {
                    let id = ConstId(const_id);
                    let Constant::Int(n) = module.get_constant(id)? else {
                        return None;
                    };
                    literals.push(id);
                    (dst, Word::Literal(*n))
                }
                I::BinaryI { op, dst, a, b } => {
                    read(a)?;
                    let right = read(b)?;
                    let word = match (op, right) {
                        (BinaryIntOp::Add | BinaryIntOp::Sub | BinaryIntOp::Mul, _) => Word::Signed,
                        // The signed remainder fits even for MIN_SMALL_INT.
                        (BinaryIntOp::Mod, Word::Literal(n)) if n != 0 => Word::Inline,
                        _ => return None,
                    };
                    (dst, word)
                }
                I::CallM { receiver, args, .. } if args.count == 0 && pc == usize::from(resume) => {
                    if matches!(read(receiver)?, Word::Signed) {
                        return None;
                    }
                    return Some(Self {
                        obligation: Obligation::Method {
                            pc: at.try_into().ok()?,
                            resume: u32::from(resume),
                            confirmed: false,
                        },
                        distance,
                        inputs,
                        literals,
                    });
                }
                _ => return None,
            };
            if dst == result
                || matches!(kind, Word::Literal(n) if !(MIN_SMALL_INT..=MAX_SMALL_INT).contains(&n))
            {
                return None;
            }
            facts.push((dst, kind));
        }
        None
    }

    // The closed graph starts immediately after the projection rename.
    // With no other moves, every non-projected input of this prefix is an
    // operand of the first comparison. Plan::integer requires an inline
    // integer for each such lane from the current Shadow on every turn.
    pub(super) fn closed_bypass(&self) -> bool {
        matches!(&self.obligation, Obligation::Bypass {
            copies, op: CompareOp::Eq | CompareOp::Ne, ..
        } if matches!(copies.as_slice(), [(_, Source::Projected)]))
            && self.literals.is_empty()
    }

    pub(in crate::interpreter::transient) fn permitted(&self, state: &InterpreterState) -> bool {
        state.pending_call_witness.is_none()
            && state.pending_deref_receiver.is_none()
            && state.method_profile.is_none()
            && !env_flags::is_set(Flag::TraceCallmEq)
            && !env_flags::is_set(Flag::TraceTcp)
            && !env_flags::is_set(Flag::TracePushStr)
            && !self
                .literals
                .iter()
                .any(|id| matches!(state.literal_cache.get(id.0 as usize), Some(Some(_))))
    }

    pub(in crate::interpreter::transient) fn confirm(&mut self, pc: u32, resume: u32) {
        if let Obligation::Method {
            pc: at,
            resume: end,
            confirmed,
        } = &mut self.obligation
            && *at == pc
            && *end == resume
        {
            *confirmed = true;
        }
    }

    #[inline]
    pub(in crate::interpreter::transient) fn check(
        &self,
        state: &InterpreterState,
        base: u32,
        payload: Maybe<Value>,
        due: u64,
        poll_mask: u64,
    ) -> Maybe<()> {
        // This return publishes only the projection. The dispatcher still
        // owes the selection or branch that retires the real owner.
        if due.checked_add(self.distance)? & !poll_mask != due & !poll_mask {
            return None;
        }
        self.discharged(state, base, payload, due)?.then_some(())
    }

    // The projection cannot retire its owner by itself on the other arm.
    // Only the enclosing graph can publish these writes after it confirms
    // and completes the exact remaining method at its linked return PC.
    pub(in crate::interpreter::transient) fn stage_fallthrough(
        &self,
        state: &InterpreterState,
        base: u32,
        payload: Value,
        due: u64,
        mut write: impl FnMut(Reg, Value) -> Maybe<()>,
    ) -> Maybe<u64> {
        // Here the prefix is staged, not handed to the dispatcher. Only
        // the enclosing graph can publish, after may_publish covers the
        // whole interval from the constructor through the last observer.
        if self.discharged(state, base, Some(payload), due)? {
            return None;
        }
        let Obligation::Bypass {
            copies,
            test,
            on_true,
            ..
        } = &self.obligation
        else {
            return None;
        };
        for &(dst, src) in copies {
            let value = match src {
                Source::Projected => payload,
                Source::Input(r) => state.registers.get(base, r),
            };
            write(dst, value)?;
        }
        write(*test, Value::from_bool(!*on_true))?;
        due.checked_add(self.distance)
    }

    /// Some(true) discharges the normal proof. Some(false) denotes only a
    /// checked fallthrough. Unknown inputs and budget misses never
    /// constitute evidence for either arm.
    #[inline]
    fn discharged(
        &self,
        state: &InterpreterState,
        base: u32,
        payload: Maybe<Value>,
        due: u64,
    ) -> Maybe<bool> {
        let end = due.checked_add(self.distance)?;
        if matches!(
            self.obligation,
            Obligation::Method {
                confirmed: false,
                ..
            }
        ) || (state.config.max_instructions != 0 && end > state.config.max_instructions)
            || !self.permitted(state)
            || !self
                .inputs
                .iter()
                .all(|&reg| state.registers.get(base, reg).is_inline_int())
        {
            return None;
        }
        if let Obligation::Bypass {
            left,
            right,
            op,
            on_true,
            ..
        } = self.obligation
        {
            // On a bypass the dispatcher still executes the prefix. A
            // fallthrough needs a checked graph carrying all versions and
            // completing the call. No miss counts as an accepted branch.
            let read = |word| match word {
                Source::Input(reg) => Some(state.registers.get(base, reg).as_i64()),
                Source::Projected => payload.filter(Value::is_inline_int).map(|v| v.as_i64()),
            };
            let (a, b) = (read(left)?, read(right)?);
            let truth = match op {
                CompareOp::Eq => a == b,
                CompareOp::Ne => a != b,
                CompareOp::Lt => a < b,
                CompareOp::Le => a <= b,
                CompareOp::Gt => a > b,
                CompareOp::Ge => a >= b,
            };
            return Some(truth == on_true);
        }
        Some(true)
    }
}
