//! Register and control-flow roles shared by the interpreter's last-use
//! analysis and cross-tier iterator ownership proofs. Unknown operations
//! reject the analysis. A write alone never establishes ownership.
use crate::{
    encoding::{ElementProjectionAccess, decode_element_projection, decode_reg, reg_size},
    instruction::{CbgrSubOpcode, Instruction as I, Reg, RegRange, TextSubOpcode},
    module::FunctionId,
};
use verum_common::Maybe;

/// Planning and replay must bound work even on generated functions.
pub(crate) const MAX_CONSUMER_STEPS: usize = 2048;

// Ordinary reads before the final projection execute on the real object.
// Restrict their prefix to single-dispatch, fallthrough-only operations.
#[derive(Clone, Copy)]
pub(crate) enum Prefix {
    Scalar,
    Projection,
    Barrier,
    // Barriers specific to the caller-side step proof. Never move the
    // producer/consumer window across a borrow, witness or generic call.
    Element,
    Witness,
    ResourceCheck,
    GenericCall,
    // No address escapes. Check the register envelope, but require
    // overwrite on every incoming path before any such operation.
    Observer,
}

// Do not extend the operand vocabulary of other proofs when one analysis
// learns to check another class of instruction.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Vocabulary {
    Ordinary,
    RecordCaller,
    ArrayOwner,
    Record,
    Views,
    Detached,
    ReturnedList,
    Append,
    Iteration,
    LastUse,
}

pub(crate) struct Step {
    pub(crate) prefix: Prefix,
    pub(crate) pc: usize,
    pub(crate) reads: [Maybe<Reg>; 6],
    pub(crate) args: Maybe<RegRange>,
    pub(crate) receiver: Maybe<Reg>,
    pub(crate) borrow: Maybe<Reg>,
    pub(crate) plain_method: bool,
    pub(crate) exact_call: Maybe<FunctionId>,
    pub(crate) writes: Maybe<Reg>,
    pub(crate) fallthrough: bool,
    pub(crate) target: Maybe<usize>,
    pub(crate) handler: bool,
}

impl Step {
    // Shared with the descriptor analysis. No address escapes the
    // synchronous operation. Every scalar range operand is still a read.
    pub(crate) fn byte_span_reads(sub_op: u8) -> Maybe<u8> {
        use crate::instruction::MemSubOpcode;
        match MemSubOpcode::from_byte(sub_op)? {
            MemSubOpcode::BytesFindByte => Some(4),
            MemSubOpcode::BytesCmp => Some(6),
            _ => None,
        }
    }

    // Only operations with known control flow and address behavior. A
    // borrow can outlive the slot's old contents across a loop back edge.
    pub(crate) fn decode(
        pc: usize,
        end: usize,
        op: &I,
        width: u16,
        vocabulary: Vocabulary,
    ) -> Maybe<Self> {
        let views = vocabulary == Vocabulary::Views;
        let detached = matches!(
            vocabulary,
            Vocabulary::Detached | Vocabulary::ReturnedList | Vocabulary::Append
        );
        let step_consumer = matches!(vocabulary, Vocabulary::Iteration | Vocabulary::LastUse);
        let mut step = Self {
            prefix: match op {
                I::GetVariantData { field: 0, .. } => Prefix::Projection,
                I::Nop
                | I::Mov { .. }
                | I::LoadI { .. }
                | I::LoadTrue { .. }
                | I::LoadFalse { .. }
                | I::LoadUnit { .. }
                | I::LoadF { .. }
                | I::IsVar { .. } => Prefix::Scalar,
                _ => Prefix::Barrier,
            },
            pc,
            reads: [None; 6],
            args: None,
            receiver: None,
            borrow: None,
            plain_method: false,
            exact_call: None,
            writes: None,
            fallthrough: true,
            target: None,
            handler: false,
        };
        let mut inputs = |regs: &[Reg]| {
            for (entry, &reg) in step.reads.iter_mut().zip(regs) {
                *entry = Some(reg);
            }
        };
        let relative = |offset: i32| end.checked_add_signed(offset as isize);
        step.writes = match *op {
            I::LoadSmallI { dst, .. }
                if matches!(vocabulary, Vocabulary::Iteration | Vocabulary::Append) =>
            {
                Some(dst)
            }
            I::JmpCmp { a, b, offset, .. } if vocabulary == Vocabulary::Iteration => {
                inputs(&[a, b]);
                step.target = Some(relative(offset)?);
                None
            }
            I::Nop | I::TryEnd => None,
            I::MathExtended {
                sub_op,
                ref operands,
            } if matches!(
                vocabulary,
                Vocabulary::Record
                    | Vocabulary::RecordCaller
                    | Vocabulary::ArrayOwner
                    | Vocabulary::ReturnedList
            ) => {
                // Scalar math cannot lend or publish an address. Preserve
                // both explicit registers so a use of a protected owner,
                // binding or argument still goes through its own proof.
                let (_, dst, src) =
                    crate::jit::verify::decode_pure_unary_math_f64(sub_op, operands)?;
                if dst.0 > Reg::MAX
                    || src.0 > Reg::MAX
                    || operands.len() != reg_size(dst) + reg_size(src)
                {
                    return None;
                }
                inputs(&[src]);
                Some(dst)
            }
            I::CbgrExtended {
                sub_op,
                ref operands,
            } if step_consumer && sub_op == CbgrSubOpcode::RefListElement as u8 => {
                // This envelope is opaque to encode_instruction. Independently
                // rule out overlong registers, unknown access and trailing data.
                let mut cursor = 0;
                let ([dst, list, index], access) =
                    decode_element_projection(operands, &mut cursor).ok()?;
                let expected = reg_size(dst)
                    + reg_size(list)
                    + reg_size(index)
                    + usize::from(access != ElementProjectionAccess::Inherit);
                if cursor != expected
                    || cursor != operands.len()
                    || [dst, list, index].iter().any(|r| r.0 > Reg::MAX)
                {
                    return None;
                }
                // Resolving the receiver can follow references. Keep its
                // source off the result slot even across earlier iterations.
                step.prefix = Prefix::Element;
                step.borrow = Some(list);
                inputs(&[list, index]);
                Some(dst)
            }
            I::SetCallWitness { ref type_args } if step_consumer && !type_args.is_empty() => {
                // Only the current frame's type table is consulted here.
                // The next CallM still needs its own operand proof.
                step.prefix = Prefix::Witness;
                None
            }
            I::SetCallWitness { .. } if detached => None,
            // LastUse additionally requires a witnessed consumer and
            // checked frame. Neither operation can transfer a register
            // address. Assertions can still throw to any handler root.
            I::TypeResource { dst, .. } if vocabulary == Vocabulary::LastUse => {
                step.prefix = Prefix::ResourceCheck;
                Some(dst)
            }
            I::Assert { cond, .. } if vocabulary == Vocabulary::LastUse => {
                step.prefix = Prefix::ResourceCheck;
                inputs(&[cond]);
                None
            }
            I::CmpG { dst, a, b, .. } if detached => {
                inputs(&[a, b]);
                Some(dst)
            }
            I::LoadK { dst, .. }
            | I::LoadI { dst, .. }
            | I::LoadF { dst, .. }
            | I::LoadUnit { dst }
            | I::LoadTrue { dst }
            | I::LoadFalse { dst }
            | I::LoadNil { dst }
            | I::New { dst, .. }
            | I::NewList { dst, .. }
            | I::MakeVariantTyped { dst, .. }
            | I::GetException { dst } => Some(dst),
            I::Ref { dst, src } | I::RefLocal { dst, src } => {
                step.borrow = Some(src);
                inputs(&[src]);
                Some(dst)
            }
            // These are the *explicit* registers. Only the detached proof
            // also checks the actual referent at dispatch, before use.
            I::ChkRef { ref_reg } if detached => {
                inputs(&[ref_reg]);
                None
            }
            I::Deref { dst, ref_reg } if detached => {
                inputs(&[ref_reg]);
                Some(dst)
            }
            I::MemExtended {
                sub_op,
                ref operands,
            } if views => {
                let arity = Self::byte_span_reads(sub_op)?;
                let mut cursor = 0;
                let mut register = || {
                    let at = cursor;
                    let r = decode_reg(operands, &mut cursor).ok()?;
                    (r.0 <= Reg::MAX && cursor - at == reg_size(r)).then_some(r)
                };
                let dst = register()?;
                for input in step.reads.get_mut(..usize::from(arity))? {
                    *input = Some(register()?);
                }
                if cursor != operands.len() {
                    return None;
                }
                step.prefix = Prefix::Observer;
                Some(dst)
            }
            // Both operands are borrowed synchronously. Affix tests produce a
            // scalar, trim and split materialize independent storage. Neither
            // input may be the live builder or a loan, even on a cold edge.
            I::TextExtended {
                sub_op,
                ref operands,
            } if vocabulary == Vocabulary::Append
                && matches!(
                    TextSubOpcode::from_byte(sub_op)?,
                    TextSubOpcode::Eq
                        | TextSubOpcode::Cmp
                        | TextSubOpcode::HasPrefix
                        | TextSubOpcode::HasSuffix
                        | TextSubOpcode::Trim
                        | TextSubOpcode::Split
                ) =>
            {
                let [dst, text, other] =
                    crate::encoding::decode_text_ternary(operands, "Text reader").ok()?;
                inputs(&[text, other]);
                step.prefix = Prefix::Observer;
                Some(dst)
            }
            I::TextExtended {
                sub_op,
                ref operands,
            } => {
                let sub = TextSubOpcode::from_byte(sub_op)?;
                match sub {
                    TextSubOpcode::IntToText | TextSubOpcode::FloatToText => {}
                    TextSubOpcode::ByteLen | TextSubOpcode::AsBytes if views => {}
                    // Preserve the observer barrier on every live edge.
                    // An extent read before the producer cannot expose a
                    // later private result. AsBytes can lend its backing.
                    TextSubOpcode::ByteLen if vocabulary == Vocabulary::LastUse => {}
                    // extents only reads the source and returns scalars. A
                    // view of the bytes would need its own lifetime proof.
                    TextSubOpcode::ByteLen | TextSubOpcode::Capacity | TextSubOpcode::IsEmpty
                        if detached => {}
                    _ => return None,
                }
                let mut cursor = 0;
                let dst = decode_reg(operands, &mut cursor).ok()?;
                let src = decode_reg(operands, &mut cursor).ok()?;
                if cursor != operands.len()
                    || (vocabulary == Vocabulary::LastUse
                        && cursor != reg_size(dst) + reg_size(src))
                {
                    return None;
                }
                inputs(&[src]);
                step.prefix = Prefix::Observer;
                Some(dst)
            }
            I::DebugPrint { value } => {
                inputs(&[value]);
                step.prefix = Prefix::Observer;
                None
            }
            I::Concat { dst, a, b } => {
                inputs(&[a, b]);
                step.prefix = Prefix::Observer;
                Some(dst)
            }
            I::Len { dst, arr: src, .. } | I::Not { dst, src } => {
                inputs(&[src]);
                step.prefix = Prefix::Observer;
                Some(dst)
            }
            I::Mov { dst, src }
            | I::CvtIF { dst, src }
            | I::UnaryI { dst, src, .. }
            | I::UnaryF { dst, src, .. }
            | I::CloneTyped { dst, src, .. }
            | I::GetF { dst, obj: src, .. }
            | I::IsVar {
                dst, value: src, ..
            }
            | I::GetVariantData {
                dst, variant: src, ..
            } => {
                inputs(&[src]);
                Some(dst)
            }
            I::BinaryI { dst, a, b, .. }
            | I::BinaryF { dst, a, b, .. }
            | I::CmpI { dst, a, b, .. }
            | I::CmpF { dst, a, b, .. }
            | I::GetE {
                dst,
                arr: a,
                idx: b,
            } => {
                inputs(&[a, b]);
                Some(dst)
            }
            I::ListPush { list: a, val: b }
            | I::SetF {
                obj: a, value: b, ..
            }
            | I::SetVariantData {
                variant: a,
                value: b,
                ..
            } => {
                inputs(&[a, b]);
                None
            }
            I::SetE { arr, idx, value } => {
                inputs(&[arr, idx, value]);
                None
            }
            I::DropTyped { src, .. } | I::DropRef { src } => {
                inputs(&[src]);
                None
            }
            I::CharExtended { ref operands, .. } if views => {
                // The view analysis admits only DecodeUtf8.
                let mut cursor = 0;
                let dst = decode_reg(operands, &mut cursor).ok()?;
                let bytes = decode_reg(operands, &mut cursor).ok()?;
                let index = decode_reg(operands, &mut cursor).ok()?;
                if cursor != operands.len() {
                    return None;
                }
                inputs(&[bytes, index]);
                Some(dst)
            }
            I::CmpU { dst, a, b, .. } if views => {
                inputs(&[a, b]);
                Some(dst)
            }
            I::CvtToI { dst, src } if views => {
                inputs(&[src]);
                Some(dst)
            }
            I::Bitwise { dst, a, b, .. } if views => {
                inputs(&[a, b]);
                Some(dst)
            }
            I::CallG { dst, args, .. } if views || detached || step_consumer => {
                if args.start.0.checked_add(u16::from(args.count))? > width {
                    return None;
                }
                if step_consumer {
                    step.prefix = Prefix::GenericCall;
                }
                step.args = Some(args);
                Some(dst)
            }
            I::Call { dst, args, .. } | I::CallM { dst, args, .. } => {
                if args.start.0.checked_add(u16::from(args.count))? > width {
                    return None;
                }
                step.args = Some(args);
                if let I::CallM { receiver, .. } = *op {
                    step.receiver = Some(receiver);
                    step.plain_method = true;
                    inputs(&[receiver]);
                }
                Some(dst)
            }
            I::Jmp { offset } => {
                step.target = Some(relative(offset)?);
                step.fallthrough = false;
                None
            }
            I::JmpIf { cond, offset } | I::JmpNot { cond, offset } => {
                inputs(&[cond]);
                step.target = Some(relative(offset)?);
                None
            }
            I::TryBegin { handler_offset } => {
                step.target = Some(relative(handler_offset)?);
                step.handler = true;
                None
            }
            I::Ret { value } | I::Throw { error: value } => {
                inputs(&[value]);
                step.fallthrough = false;
                None
            }
            I::RetV | I::RethrowException => {
                step.fallthrough = false;
                None
            }
            _ => return None,
        };
        if step.reads.iter().flatten().any(|r| r.0 >= width)
            || step.writes.is_some_and(|r| r.0 >= width)
        {
            return None;
        }
        Some(step)
    }

    // Called after converting all jump and handler targets to indices.
    // A staged witness must be consumed by the adjacent plain method.
    // An alternate entry would dispatch it with different evidence.
    pub(crate) fn invalid_witness(steps: &[Self]) -> Maybe<usize> {
        for (at, step) in steps.iter().enumerate() {
            if matches!(step.prefix, Prefix::Witness)
                && !steps.get(at + 1).is_some_and(|next| next.plain_method)
            {
                return Some(at);
            }
            if let Some(previous) = step.target.and_then(|to| to.checked_sub(1))
                && matches!(steps[previous].prefix, Prefix::Witness)
            {
                return Some(at);
            }
        }
        None
    }

    pub(crate) fn reads_explicitly(&self, reg: Reg) -> bool {
        matches!(self.prefix, Prefix::Observer) || self.operand(reg)
    }

    // A live object can cross formatting of unrelated operands. The
    // earlier-retirement proofs above still stop at every observer.
    pub(crate) fn operand(&self, reg: Reg) -> bool {
        self.reads.contains(&Some(reg))
            || self.args.is_some_and(|range| {
                reg.0
                    .checked_sub(range.start.0)
                    .is_some_and(|i| i < u16::from(range.count))
            })
    }
}
