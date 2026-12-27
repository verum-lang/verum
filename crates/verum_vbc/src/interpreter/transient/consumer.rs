//! Last use of a fresh sum in the caller. Always reason about wire PCs,
//! including handler edges. Cached IR offsets can be instruction indices.

use crate::{
    bytecode::decode_instruction,
    instruction::{Instruction as I, Reg, RegRange},
    iteration_step::isolated_step,
    module::{FunctionDescriptor as Function, FunctionId, VbcModule},
    types::{StringId, TypeRef},
};
use verum_common::{List, Maybe};

// A proof miss simply retains the allocation. Bound both decoding and the
// size of the work list independently of VM execution limits.
const MAX_BYTES: usize = 16 * 1024;
const MAX_STEPS: usize = 2048;

struct Step {
    pc: usize,
    reads: [Maybe<Reg>; 3],
    args: Maybe<RegRange>,
    receiver: Maybe<Reg>,
    exact_call: Maybe<FunctionId>,
    writes: Maybe<Reg>,
    fallthrough: bool,
    target: Maybe<usize>,
    handler: bool,
}

impl Step {
    // Closed vocabulary. In particular, no local-address, raw, FFI,
    // deferred, closure or indirect operations, even on unreachable paths.
    fn decode(pc: usize, end: usize, op: &I, width: u16) -> Maybe<Self> {
        let mut step = Self {
            pc,
            reads: [None; 3],
            args: None,
            receiver: None,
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
            I::Nop | I::TryEnd => None,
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
            I::Mov { dst, src }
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
            I::Call { dst, args, .. } | I::CallM { dst, args, .. } => {
                if args.start.0.checked_add(u16::from(args.count))? > width {
                    return None;
                }
                step.args = Some(args);
                if let I::CallM { receiver, .. } = *op {
                    step.receiver = Some(receiver);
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

    fn reads_explicitly(&self, reg: Reg) -> bool {
        self.reads.contains(&Some(reg))
            || self.args.is_some_and(|range| {
                reg.0
                    .checked_sub(range.start.0)
                    .is_some_and(|i| i < u16::from(range.count))
            })
    }
}

// Mirror the first, unconditional resolved-frame path of execute_method_call.
// The more general try_bound_method can also select later name-based paths;
// those cannot establish an exact set of caller operands. Witness staging is
// outside the vocabulary, and an erased receiver can change between visits.
fn frame_target(
    module: &VbcModule,
    ty: &TypeRef,
    method: StringId,
    arity: u8,
) -> Maybe<FunctionId> {
    if !crate::mono::is_concrete_type(ty) || module.object_method_receiver(ty, method).is_some() {
        return None;
    }
    let (target, _) = module
        .bound_protocol_method(
            ty,
            method,
            arity,
            None,
            &[],
            &mut |head, qualifier, member, static_only| {
                module.protocol_member_owner(head, qualifier, member, static_only)
            },
        )
        .ok()??;
    Some(target)
}

struct Body<'a> {
    wire: &'a [u8],
    steps: List<Step>,
}

impl<'a> Body<'a> {
    fn read(module: &'a VbcModule, f: &Function) -> Maybe<Self> {
        let start = f.bytecode_offset as usize;
        let len = f.bytecode_length as usize;
        if !(1..=MAX_BYTES).contains(&len) {
            return None;
        }
        let wire = module.bytecode.get(start..start.checked_add(len)?)?;
        let mut steps = List::new();
        let mut pc = 0;
        while pc < len {
            if steps.len() == MAX_STEPS {
                return None;
            }
            let at = pc;
            let op = decode_instruction(wire, &mut pc).ok()?;
            let step = if let I::BindMethodReceiver { type_ref } = op {
                // The interpreter consumes both opcodes in one dispatch.
                // Recording just the prefix PC also rejects every jump or
                // exception handler that bypasses the binding.
                let call = decode_instruction(wire, &mut pc).ok()?;
                let I::CallM {
                    method_id, args, ..
                } = call
                else {
                    return None;
                };
                let mut step = Step::decode(at, pc, &call, f.register_count)?;
                step.exact_call = frame_target(module, &type_ref, StringId(method_id), args.count);
                step
            } else {
                Step::decode(at, pc, &op, f.register_count)?
            };
            if pc <= at || pc > len {
                return None;
            }
            steps.push(step);
        }
        // Convert only genuine instruction boundaries to work-list indices.
        for i in 0..steps.len() {
            if let Some(target) = steps[i].target {
                let index = steps
                    .as_slice()
                    .binary_search_by_key(&target, |s| s.pc)
                    .ok()?;
                steps[i].target = Some(index);
            }
            if steps[i].fallthrough && i + 1 == steps.len() {
                return None;
            }
        }
        Some(Self { wire, steps })
    }

    fn index(&self, pc: usize) -> Maybe<usize> {
        self.steps
            .as_slice()
            .binary_search_by_key(&pc, |s| s.pc)
            .ok()
    }

    // The predicate rejects an observation, continues on a live slot and
    // stops on a definite overwrite. A fault before a write can bypass it.
    // Seed every handler except one checked absent on the live stack.
    // A subsequent TryBegin still enqueues BOTH successors below, even
    // when it installs that very handler again.
    fn walk(
        &self,
        start: usize,
        absent: Maybe<usize>,
        mut follow: impl FnMut(&Step) -> Maybe<bool>,
    ) -> Maybe<()> {
        let mut seen = vec![false; self.steps.len()];
        let mut pending = List::new();
        let mut enqueue = |pending: &mut List<usize>, index: usize| -> Maybe<()> {
            let visited = seen.get_mut(index)?;
            if !*visited {
                *visited = true;
                pending.push(index);
            }
            Some(())
        };
        enqueue(&mut pending, start)?;
        for step in &self.steps {
            if step.handler && step.target != absent {
                enqueue(&mut pending, step.target?)?;
            }
        }
        while let Some(index) = pending.pop() {
            let step = self.steps.get(index)?;
            if !follow(step)? {
                continue;
            }
            if let Some(target) = step.target {
                enqueue(&mut pending, target)?;
            }
            if step.fallthrough {
                enqueue(&mut pending, index + 1)?;
            }
        }
        Some(())
    }
}

/// An ordinary method can implicitly borrow its receiver's slot. If the
/// producer has one such call, require that no subsequent write can put
/// the new sum into that slot, even on a back edge. Bound this to one walk.
pub(super) fn private_slots(module: &VbcModule, f: &Function) -> bool {
    let Some(body) = Body::read(module, f) else {
        return false;
    };
    let mut borrow = None;
    for (i, step) in body.steps.iter().enumerate() {
        if step.args.is_some() {
            let Some(receiver) = step.receiver else {
                return false;
            };
            if borrow.is_some() || step.writes == Some(receiver) {
                return false;
            }
            borrow = Some((i + 1, receiver));
        }
    }
    borrow.is_none_or(|(start, receiver)| {
        body.walk(start, None, |step| {
            (step.writes != Some(receiver)).then_some(true)
        })
        .is_some()
    })
}

pub(super) struct Consumption {
    pub end: u32,
    pub reads: u64,
    pub condition: Reg,
    pub projection: Maybe<Reg>,
    pub direct_operand: Maybe<u16>,
    pub absent_handler: Maybe<u16>,
}

// A previous use of the result slot as a receiver can leave an implicit
// reference to the slot, even after the value has been overwritten. Admit
// only calls to the very same, isolated body. enter_method_frame passes the
// implicit borrow in r0. No instruction can publish it or pass it on.
fn receiver_cleanup(
    module: &VbcModule,
    body: &Body<'_>,
    producer: &Function,
    reg: Reg,
) -> Maybe<Maybe<usize>> {
    let mut reused = false;
    for step in &body.steps {
        if step.receiver == Some(reg) {
            if step.exact_call != Some(producer.id) || step.args?.count != 0 {
                return None;
            }
            reused = true;
        }
    }
    if !reused {
        return Some(None);
    }
    let [receiver] = producer.params.as_slice() else {
        return None;
    };
    let ty = crate::receiver_methods::pointee(&receiver.type_ref);
    let fields = module.get_type(ty.base_type_id()?)?.fields.len();
    // private_slots already checked the byte and step bounds and every
    // branch boundary. Inspect the same wire body, including untaken arms.
    let offset = producer.bytecode_offset as usize;
    let wire = module
        .bytecode
        .get(offset..offset.checked_add(producer.bytecode_length as usize)?)?;
    let mut at = 0;
    while at < wire.len() {
        let op = decode_instruction(wire, &mut at).ok()?;
        if !isolated_step(&op, fields) {
            return None;
        }
    }
    // A previous loop's cleanup may mention this same physical slot. Its
    // lifetime is a runtime obligation, never inferred from lexical order.
    for step in &body.steps {
        if step.handler {
            let target = step.target?;
            let mut pc = body.steps[target].pc;
            if matches!(decode_instruction(body.wire, &mut pc).ok()?, I::DropTyped { src, .. } if src == reg)
            {
                return Some(Some(target));
            }
        }
    }
    Some(None)
}

pub(super) fn last_use(
    module: &VbcModule,
    caller: &Function,
    producer: &Function,
    return_pc: usize,
    reg: Reg,
    tag: u32,
    arity: usize,
) -> Maybe<Consumption> {
    let body = Body::read(module, caller)?;
    let absent = receiver_cleanup(module, &body, producer, reg)?;
    let mut pc = return_pc;
    body.index(pc)?;
    let I::IsVar {
        dst,
        value,
        tag: tested,
    } = decode_instruction(body.wire, &mut pc).ok()?
    else {
        return None;
    };
    if value != reg || dst == reg {
        return None;
    }
    let branch = body.index(pc)?;
    let mut next = pc;
    let jumps_on_test = matches!(decode_instruction(body.wire, &mut next).ok()?,
        I::JmpIf { cond, .. } if cond == dst);
    let (start, reads, projection) = match arity {
        0 if tag == tested => {
            // Only this immediate decision has a known outcome. A later
            // visit to the same branch must explore both successors.
            let start = if jumps_on_test {
                body.steps[branch].target?
            } else {
                branch
            };
            (start, 1, None)
        }
        1 if tag != tested && jumps_on_test => {
            pc = next;
            let I::GetVariantData {
                dst,
                variant,
                field: 0,
            } = decode_instruction(body.wire, &mut pc).ok()?
            else {
                return None;
            };
            if variant != reg || dst == reg {
                return None;
            }
            (body.index(pc)?, 3, Some(dst))
        }
        _ => return None,
    };
    let mut direct_operand = None;
    body.walk(start, absent, |step| {
        // Reads precede any destination store, including overlapping calls.
        if step.reads_explicitly(reg) {
            return None;
        }
        if step.args.is_some() && step.exact_call.is_none() {
            // Only Call and CallM have ranges in our closed vocabulary.
            // No unbound method, and at most one plain Call across the
            // entire graph (including handlers). Record its operand PC
            // so the live dispatcher can rule out implicit reads.
            if step.receiver.is_some() || direct_operand.is_some() {
                return None;
            }
            direct_operand = Some(u16::try_from(step.pc.checked_add(1)?).ok()?);
        }
        Some(step.writes != Some(reg))
    })?;
    Some(Consumption {
        end: pc.try_into().ok()?,
        reads,
        condition: dst,
        projection,
        direct_operand,
        absent_handler: absent
            .map(|i| u16::try_from(body.steps[i].pc))
            .transpose()
            .ok()?,
    })
}
