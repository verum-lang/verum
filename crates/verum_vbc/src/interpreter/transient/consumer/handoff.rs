//! A register transfer leaves the owner in the callee. This proof only
//! permits erasing a dead sender slot AFTER that owner has actually died.
use super::{
    Body, Function, FunctionId, I, MAX_BYTES, MAX_STEPS, Maybe, Opcode, Reg, RegRange, Step,
    VbcModule, Vocabulary, decode_instruction,
};
use crate::{TypeId, instruction::ExtendedSubOpcode, parameter_convention::ParameterConvention};

#[derive(Clone, Copy, Eq, PartialEq, Hash)]
pub(in crate::interpreter) struct ValueSite {
    pub caller: FunctionId,
    pub resume: u32,
    pub receiver: Reg,
    pub args: RegRange,
    pub dst: Reg,
    pub target: FunctionId,
    pub handler: Maybe<usize>,
}

impl ValueSite {
    #[cold]
    pub(in crate::interpreter) fn prove(self, module: &VbcModule) -> Maybe<TypeId> {
        let declaration = |id| {
            module.get_function(id).filter(|f| {
                f.id == id
                    && !f.is_generator
                    && f.closure_capture_count.is_none()
                    && f.contexts.is_empty()
                    && ParameterConvention::checked(f).ok() == Some(ParameterConvention::Owned)
            })
        };
        let caller = declaration(self.caller)?;
        let callee = declaration(self.target)?;
        if !caller.params.is_empty()
            || callee.params.len() != usize::from(self.args.count) + 1
            || callee.params.len() > usize::from(callee.register_count)
        {
            return None;
        }
        self.sender(&Body::read_with(
            module,
            caller,
            Vocabulary::Detached,
            None,
        )?)?;
        receiver(module, callee)
    }

    fn sender(self, body: &Body<'_>) -> Maybe<()> {
        let resume = body.index(self.resume as usize)?;
        let at = resume.checked_sub(1)?;
        let call = body.steps.get(at)?;
        let slot = self.receiver;
        if !call.plain_method
            || call.receiver != Some(slot)
            || call.writes != Some(self.dst)
            || call.args != Some(self.args)
            || self.dst == slot
            || self.args.iter().any(|r| r == slot || r == self.dst)
        {
            return None;
        }

        // Require a dominating result, with no aliases or other observable
        // work between publication and transfer. A jump can reach the producer
        // itself, but cannot bypass it or enter the argument preparation.
        let start = body.steps.as_slice()[..at]
            .iter()
            .rposition(|s| s.writes == Some(slot))?;
        let producer = &body.steps[start];
        if producer.args.is_none() || producer.operand(slot) {
            return None;
        }
        let mut handler_seen = self.handler.is_none();
        for (i, s) in body.steps.iter().enumerate() {
            if s.borrow == Some(slot) || s.target.is_some_and(|j| start < j && j <= at) {
                return None;
            }
            if s.handler && Some(body.steps.get(s.target?)?.pc) == self.handler {
                handler_seen = true;
            }
            if start < i && i < at {
                let code = body.wire.get(s.pc..)?;
                match Opcode::from_byte(code[0])? {
                    Opcode::Mov | Opcode::LoadI | Opcode::LoadUnit | Opcode::Nop
                        if !s.operand(slot) => {}
                    Opcode::Extended
                        if ExtendedSubOpcode::from_byte(*code.get(1)?)?
                            == ExtendedSubOpcode::SetCallWitness => {}
                    _ => return None,
                }
            }
        }
        handler_seen.then_some(())?;
        // Include ALL handler roots. DebugPrint may only see the actual
        // scalar returned by this invocation. No later assignment, loan,
        // other observer or implicit call can rely on the old contents.
        body.walk(resume, None, |step| {
            if step.operand(slot) || step.writes.is_some() {
                return None;
            }
            // Step already decoded and checked every operand. Only inspect
            // the discriminant here, without decoding types a second time.
            let code = body.wire.get(step.pc..)?;
            match Opcode::from_byte(code[0])? {
                Opcode::Nop
                | Opcode::TryEnd
                | Opcode::Jmp
                | Opcode::JmpIf
                | Opcode::JmpNot
                | Opcode::RetV
                | Opcode::Ret => Some(true),
                Opcode::DebugPrint if step.reads[0] == Some(self.dst) => Some(true),
                Opcode::Extended => match ExtendedSubOpcode::from_byte(*code.get(1)?)? {
                    ExtendedSubOpcode::DropTyped | ExtendedSubOpcode::RethrowException => {
                        Some(true)
                    }
                    _ => None,
                },
                _ => None,
            }
        })
    }
}

// Check even cold arms and exception handlers. Only tag tests, payload
// access and a matching typed destruction can touch self. In particular,
// r0 cannot be copied, referenced, returned, forwarded or overwritten, and
// only DropTyped can turn it into Unit and advance its slot generation.
fn receiver(module: &VbcModule, f: &Function) -> Maybe<TypeId> {
    let ty = &f.params.first()?.type_ref;
    let id = ty.base_type_id()?;
    // Verified image admission has already checked branch boundaries.
    // This leaf restriction applies to *all* instructions regardless of
    // reachability, so no second decoding pass or per-edge graph is needed.
    let len = f.bytecode_length as usize;
    if !(1..=MAX_BYTES).contains(&len) {
        return None;
    }
    let start = f.bytecode_offset as usize;
    let code = module.bytecode.get(start..start.checked_add(len)?)?;
    let mut pc = 0;
    let mut drop = false;
    for _ in 0..MAX_STEPS {
        let at = pc;
        let op = decode_instruction(code, &mut pc).ok()?;
        // Panic has only a message constant. Unwind interrupts the transfer.
        if matches!(op, I::Panic { .. }) {
            continue;
        }
        let step = Step::decode(at, pc, &op, f.register_count, Vocabulary::Ordinary)?;
        if step.writes == Some(Reg(0)) {
            return None;
        }
        match op {
            I::IsVar { value: Reg(0), .. }
            | I::GetVariantData {
                variant: Reg(0), ..
            } => {}
            I::SetVariantData {
                variant: Reg(0),
                value,
                ..
            } if value != Reg(0) => {}
            I::DropTyped {
                src: Reg(0),
                type_ref,
            } if &type_ref == ty => drop = true,
            I::Nop
            | I::TryBegin { .. }
            | I::TryEnd
            | I::RethrowException
            | I::Mov { .. }
            | I::LoadUnit { .. }
            | I::LoadI { .. }
            | I::CloneTyped { .. }
            | I::Jmp { .. }
            | I::JmpIf { .. }
            | I::JmpNot { .. }
            | I::DropTyped { .. }
            | I::Ret { .. }
            | I::RetV
                if !step.operand(Reg(0)) => {}
            _ => return None,
        }
        if pc == len {
            return drop.then_some(id);
        }
    }
    None
}
