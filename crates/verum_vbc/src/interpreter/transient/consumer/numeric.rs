//! Prove the operands of a future call without speculatively executing it.
//! An observed unary projection fixes the route for a raw inline integer at
//! this exact unbound site. The same selector on any other carrier is open.
use super::{Body, I, Reg, VbcModule, decode_instruction};
use crate::{
    instruction::BinaryIntOp,
    interpreter::{
        InterpreterState,
        env_flags::{self, Flag},
        transient::MethodGuards,
    },
    module::{ConstId, Constant},
    value::{MAX_SMALL_INT, MIN_SMALL_INT},
};
use verum_common::{List, Maybe};

#[derive(Clone, Copy)]
enum Word {
    Inline,
    Literal(i64),
    // Signed arithmetic can allocate a boxed i64 in the value table.
    // It still cannot call user code or inspect another caller operand.
    Signed,
}

pub(in crate::interpreter::transient) struct Prefix {
    pc: u32,
    resume: u32,
    distance: u64,
    confirmed: bool,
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
        if resume == 0 || methods.skip_edge.is_some() {
            return None;
        }
        let mut facts = List::new();
        facts.push((projection, Word::Inline));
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
                Some(Word::Inline)
            };
            let (dst, kind) = match decode_instruction(body.wire, &mut pc).ok()? {
                I::Mov { dst, src } => (dst, read(src)?),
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
                        pc: at.try_into().ok()?,
                        resume: u32::from(resume),
                        distance,
                        confirmed: false,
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

    pub(in crate::interpreter::transient) fn confirm(&mut self, pc: u32, resume: u32) {
        if self.pc == pc && self.resume == resume {
            self.confirmed = true;
        }
    }

    #[inline]
    pub(in crate::interpreter::transient) fn check(
        &self,
        state: &InterpreterState,
        base: u32,
        due: u64,
        poll_mask: u64,
    ) -> Maybe<()> {
        // No crossing a stop between the projection and the selection that
        // normally retires the owner. In particular a fuel stop must leave
        // the same materialized owner live in the same slot.
        let end = due.checked_add(self.distance)?;
        if !self.confirmed
            || end & !poll_mask != due & !poll_mask
            || (state.config.max_instructions != 0 && end > state.config.max_instructions)
            || state.pending_call_witness.is_some()
            || state.pending_deref_receiver.is_some()
            || state.method_profile.is_some()
            || env_flags::is_set(Flag::TraceCallmEq)
            || env_flags::is_set(Flag::TraceTcp)
            || env_flags::is_set(Flag::TracePushStr)
            || self
                .literals
                .iter()
                .any(|id| matches!(state.literal_cache.get(id.0 as usize), Some(Some(_))))
            || !self
                .inputs
                .iter()
                .all(|&reg| state.registers.get(base, reg).is_inline_int())
        {
            return None;
        }
        Some(())
    }
}
