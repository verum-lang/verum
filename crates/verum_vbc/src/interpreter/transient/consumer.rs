//! Last use of a fresh sum in the caller. Always reason about wire PCs,
//! including handler edges. Cached IR offsets can be instruction indices.

use crate::{
    bytecode::decode_instruction,
    encoding::decode_reg,
    instruction::{Instruction as I, Opcode, Reg, RegRange, TextSubOpcode},
    iteration_step::isolated_step,
    module::{FunctionDescriptor as Function, FunctionId, VbcModule},
    types::{StringId, TypeRef},
};
use verum_common::{List, Maybe};

pub(super) mod appends;
pub(super) mod byte_views;
pub(super) mod detached;
pub(super) mod lists;
pub(super) mod numeric;
pub(super) mod record_calls;
pub(in crate::interpreter) mod record_readers;

// A proof miss simply retains the allocation. Bound both decoding and the
// size of the work list independently of VM execution limits.
const MAX_BYTES: usize = 16 * 1024;
const MAX_STEPS: usize = 2048;

// Ordinary reads before the final projection execute on the real object.
// Restrict their prefix to single-dispatch, fallthrough-only operations.
#[derive(Clone, Copy)]
enum Prefix {
    Scalar,
    Projection,
    Barrier,
    // No address escapes. Check the register envelope, but require
    // overwrite on every incoming path before any such operation.
    Observer,
}

// Do not extend the operand vocabulary of other proofs when one analysis
// learns to check another class of instruction.
#[derive(Clone, Copy, PartialEq)]
enum Vocabulary {
    Ordinary,
    Views,
    Detached,
}

struct Step {
    prefix: Prefix,
    pc: usize,
    reads: [Maybe<Reg>; 3],
    args: Maybe<RegRange>,
    receiver: Maybe<Reg>,
    borrow: Maybe<Reg>,
    plain_method: bool,
    exact_call: Maybe<FunctionId>,
    writes: Maybe<Reg>,
    fallthrough: bool,
    target: Maybe<usize>,
    handler: bool,
}

impl Step {
    // Only operations with known control flow and address behavior. A
    // borrow can outlive the slot's old contents across a loop back edge.
    fn decode(pc: usize, end: usize, op: &I, width: u16, vocabulary: Vocabulary) -> Maybe<Self> {
        let views = vocabulary == Vocabulary::Views;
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
            reads: [None; 3],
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
            I::Nop | I::TryEnd => None,
            I::SetCallWitness { .. } if vocabulary == Vocabulary::Detached => None,
            I::CmpG { dst, a, b, .. } if vocabulary == Vocabulary::Detached => {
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
            I::ChkRef { ref_reg } if vocabulary == Vocabulary::Detached => {
                inputs(&[ref_reg]);
                None
            }
            I::Deref { dst, ref_reg } if vocabulary == Vocabulary::Detached => {
                inputs(&[ref_reg]);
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
                    // extents only reads the source and returns scalars. A
                    // view of the bytes would need its own lifetime proof.
                    TextSubOpcode::ByteLen | TextSubOpcode::Capacity | TextSubOpcode::IsEmpty
                        if vocabulary == Vocabulary::Detached => {}
                    _ => return None,
                }
                let mut cursor = 0;
                let dst = decode_reg(operands, &mut cursor).ok()?;
                let src = decode_reg(operands, &mut cursor).ok()?;
                if cursor != operands.len() {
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
            I::CallG { dst, args, .. } if views || vocabulary == Vocabulary::Detached => {
                if args.start.0.checked_add(u16::from(args.count))? > width {
                    return None;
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

    fn reads_explicitly(&self, reg: Reg) -> bool {
        matches!(self.prefix, Prefix::Observer) || self.operand(reg)
    }

    // A live object can cross formatting of unrelated operands. The
    // earlier-retirement proofs above still stop at every observer.
    fn operand(&self, reg: Reg) -> bool {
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
        Self::read_with(module, f, Vocabulary::Ordinary, None)
    }

    // View producers are outside the vocabulary of the earlier ownership
    // analyses. Only a reader that resolves each view provenance may opt in.
    fn read_with(
        module: &'a VbcModule,
        f: &Function,
        vocabulary: Vocabulary,
        mut views: Maybe<&mut byte_views::Analysis>,
    ) -> Maybe<Self> {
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
            if let Some(analysis) = views.as_deref_mut() {
                analysis.record(&op, pc)?;
            }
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
                let mut step = Step::decode(at, pc, &call, f.register_count, Vocabulary::Ordinary)?;
                step.plain_method = false;
                step.exact_call = frame_target(module, &type_ref, StringId(method_id), args.count);
                step
            } else {
                Step::decode(at, pc, &op, f.register_count, vocabulary)?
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

    // Move the end of the lifetime only across an unbroken sequence. A
    // branch, handler, call or alias stops the scan. The ordinary walk
    // below will still reject any later read (including on a back edge).
    fn after_last_projection(&self, start: usize, reg: Reg) -> usize {
        let mut end = start;
        for (offset, step) in self.steps.iter().skip(start).take(32).enumerate() {
            if step.writes == Some(reg) {
                break;
            }
            match step.prefix {
                Prefix::Scalar if !step.reads_explicitly(reg) => {}
                Prefix::Projection if step.reads_explicitly(reg) => end = start + offset + 1,
                _ => break,
            }
        }
        end
    }

    // A branch can bypass an arm containing an observer or an opaque call.
    // Retain the actual object until this exact edge executes. The last
    // tag test or projection installs the watch. A later visit to that
    // instruction cancels it in consumed(), and a folded projection cannot
    // run with a pending watch.
    fn skip_observer(&self, entry: usize, start: usize, reg: Reg) -> Maybe<(u16, u16)> {
        // Find a candidate on the ordinary continuation. For a known
        // empty tag, start can be at the destination of the first JmpIf.
        const LIMIT: usize = 96;
        let mut cursor = start;
        let mut branch = None;
        loop {
            if cursor.checked_sub(entry)? >= LIMIT {
                return None;
            }
            let step = self.steps.get(cursor)?;
            if step.operand(reg) || step.writes == Some(reg) || step.handler {
                return None;
            }
            if matches!(step.prefix, Prefix::Observer) || step.args.is_some() {
                break;
            }
            if let Some(target) = step.target {
                if target <= cursor {
                    return None;
                }
                if !step.fallthrough {
                    cursor = target;
                    continue;
                }
                branch = Some((cursor, target));
            }
            if !step.fallthrough {
                return None;
            }
            cursor += 1;
        }
        let (guard, target) = branch?;
        if target <= cursor {
            return None;
        }
        // Mark every predecessor from which this guard can be reached on
        // forward edges. Untaken arms and skipped cleanup blocks need no
        // permission. A handler entry, back edge or outside jump into the
        // marked set would bypass the watch or replay a stale one.
        let mut reaches = [false; LIMIT];
        for i in (entry..=guard).rev() {
            let step = &self.steps[i];
            let through = i == guard
                || (step.fallthrough && reaches[i + 1 - entry])
                || step
                    .target
                    .is_some_and(|to| to > i && to <= guard && reaches[to - entry]);
            if through {
                if step.reads_explicitly(reg)
                    || step.writes == Some(reg)
                    || step.args.is_some()
                    || step.handler
                {
                    return None;
                }
                reaches[i - entry] = true;
            }
        }
        if !reaches[0]
            || self.steps.iter().enumerate().any(|(i, step)| {
                step.target.is_some_and(|to| {
                    (entry..=guard).contains(&to)
                        && reaches[to - entry]
                        && (step.handler || i < entry || i >= to)
                })
            })
        {
            return None;
        }
        self.dead_suffix(target, reg)?;
        Some((
            self.steps[guard + 1].pc.try_into().ok()?,
            self.steps[target].pc.try_into().ok()?,
        ))
    }

    // The untaken arm can contain unbound calls and branches. Keep the real
    // value across it and guard every actual dispatch. Pick at most one
    // normal TryEnd as a release point. Its lexical position is only a
    // candidate: both the arm and the entire suffix need independent CFG
    // proofs, including every handler root. A missed checkpoint grants
    // no early release.
    fn guarded_arm(&self, edge: (u16, u16), reg: Reg) -> Maybe<super::NonZeroU16> {
        let start = self.index(usize::from(edge.0))?;
        let end = self.index(usize::from(edge.1))?;
        let offset = self
            .steps
            .as_slice()
            .get(start..end)?
            .iter()
            .rposition(|step| self.wire[step.pc] == Opcode::TryEnd as u8)?;
        let resume = start + offset + 1;
        self.deferred_calls(start, reg)?;
        self.dead_suffix(resume, reg)?;
        super::NonZeroU16::new(self.steps[resume].pc.try_into().ok()?)
    }

    // Both arms can replace the tested shell before a shared TryEnd.
    // skip_observer already proved the taken edge and all handler roots.
    // On fallthrough keep the real value throughout the observer region.
    // Follow only one forward path, without a call or new handler, to a
    // definite Unit store. Reads after that store see the new lifetime.
    fn replaced_arm(&self, edge: (u16, u16), reg: Reg) -> Maybe<super::NonZeroU16> {
        let mut next = self.index(usize::from(edge.0))?;
        let mut replaced = false;
        loop {
            let step = self.steps.get(next)?;
            next += 1;
            if step.args.is_some() || step.handler || (!replaced && step.operand(reg)) {
                return None;
            }
            let mut at = step.pc;
            match decode_instruction(self.wire, &mut at).ok()? {
                I::LoadUnit { dst } if dst == reg => replaced = true,
                I::TryEnd if replaced => return super::NonZeroU16::new(at.try_into().ok()?),
                I::Jmp { offset: 0.. } => next = step.target?,
                I::TryEnd => return None,
                _ if step.fallthrough && step.target.is_none() && step.writes != Some(reg) => {}
                _ => return None,
            }
        }
    }

    // The slot must be dead on every path after release, including all
    // handler roots. Only calls with fully resolved operands qualify.
    fn dead_suffix(&self, start: usize, reg: Reg) -> Maybe<()> {
        self.walk(start, None, |step| {
            if step.reads_explicitly(reg) || step.args.is_some() && step.exact_call.is_none() {
                return None;
            }
            Some(step.writes != Some(reg))
        })
    }

    // An unbound method might observe implicit operands. Keep the shell
    // until the *actual* dispatch of the last such call. Up to that point
    // require a forward-only region with no other calls, slot reuse or
    // newly installed handlers. Skipping a call needs its own exit proof.
    fn method_region(
        &self,
        start: usize,
        reg: Reg,
        absent: Maybe<usize>,
        guards: &mut super::MethodGuards,
    ) -> Maybe<()> {
        let Some(end) = guards.last() else {
            return Some(());
        };
        let resume = self.index(usize::from(end))?;
        if !(1..=96).contains(&resume.checked_sub(start)?) {
            return None;
        }
        for (i, step) in self.steps.iter().enumerate() {
            let inside = (start..resume).contains(&i);
            if inside
                && (step.handler
                    || step.writes == Some(reg)
                    || (step.args.is_some() && !step.plain_method))
            {
                return None;
            }
            if let Some(target) = step.target
                && (start..resume).contains(&target)
                && (!inside || target <= i)
            {
                return None;
            }
        }
        // In particular, forbid running either guarded call *again* before
        // a definite overwrite. The initial walk has checked the reads,
        // ordinary calls and all handler edges of this suffix already.
        let suffix = |step: &Step| (!step.plain_method).then_some(step.writes != Some(reg));
        self.walk(resume, absent, suffix)?;

        // At most one additional walk. An edge past the only method may
        // land on a different tail from ordinary return. Recheck it with
        // the same handler roots, rejecting a path back to any method.
        // Only conditional exits have matching edge notifications in
        // both dispatch paths. Indexed regions can absorb an ordinary Jmp.
        if guards.resumes[1] == 0
            && let Some((index, target)) = (start..resume).find_map(|i| {
                let target = self.steps[i].target?;
                (self.steps[i].fallthrough && target >= resume).then_some((i, target))
            })
            && self.walk(target, absent, suffix).is_some()
        {
            guards.skip_edge = Some((
                self.steps[index + 1].pc.try_into().ok()?,
                self.steps[target].pc.try_into().ok()?,
            ));
        }
        Some(())
    }

    // The predicate rejects an observation, continues on a live slot and
    // stops on a definite overwrite. A fault before a write can bypass it.
    // Seed every handler except one checked absent on the live stack.
    // A subsequent TryBegin still enqueues BOTH successors below, even
    // when it installs that very handler again.
    // When a large continuation cannot be certified for early release,
    // keep the actual value in its register. Check every path for explicit
    // uses and escapes, including catch edges and backedges. A plain Call
    // that misses the ordinary frame cache revokes the receipt *before*
    // any intercept can run. Plain methods need the same live numeric
    // selection as the short proof. Neither guard depends on how many
    // different sites or loop iterations execute.
    fn deferred_calls(&self, start: usize, reg: Reg) -> Maybe<()> {
        let mut direct = false;
        self.walk(start, None, |step| {
            if step.operand(reg) {
                return None;
            }
            if let Some(args) = step.args
                && step.exact_call.is_none()
            {
                if step.receiver.is_none() {
                    direct = true;
                } else if !step.plain_method || args.count != 0 {
                    return None;
                }
            }
            Some(step.writes != Some(reg))
        })?;
        direct.then_some(())
    }

    // Even an unrelated slot may contain a reference inside a record or
    // container. Never cross a user destructor, a dynamic storage cleanup,
    // or a generic witness. Admit only immediate cleanup and the built-in
    // text codec, on normal and exceptional edges alike.
    fn inert_drop(ty: &TypeRef) -> bool {
        crate::drop_plan::has_trivial_cleanup(ty)
            || matches!(ty, TypeRef::Concrete(crate::TypeId::TEXT))
            || matches!(ty, TypeRef::Array { element, .. }
                if matches!(element.as_ref(), TypeRef::Concrete(id) if id.is_numeric()))
    }

    // The normal result must be constructed after the checkpoint, never
    // an incoming reference. The producer slot cannot be touched again.
    fn terminal_cleanup(&self, root: Reg) -> Maybe<u32> {
        let decode = |step: &Step| {
            let mut pc = step.pc;
            decode_instruction(self.wire, &mut pc).ok()
        };
        let last = self.steps.iter().rposition(|step| {
            matches!(decode(step), Some(I::DropTyped {
                src,
                type_ref: TypeRef::Concrete(crate::TypeId::TEXT),
            }) if src != root)
        })?;
        if let Some(handler) = self.steps.iter().find(|s| s.handler) {
            self.walk(handler.target?, None, |step| match decode(step)? {
                I::DropTyped { src, type_ref } if src != root && Self::inert_drop(&type_ref) => {
                    Some(true)
                }
                I::RethrowException => Some(false),
                _ => None,
            })?;
        }
        let mut next = last + 1;
        let checkpoint = self.steps.get(next)?.pc.try_into().ok()?;
        let mut unit = None;
        loop {
            let step = self.steps.get(next)?;
            next += 1;
            match decode(step)? {
                I::LoadUnit { dst } if dst != root => unit = Some(dst),
                I::Mov { dst, src } if dst != root && Some(src) == unit => unit = Some(dst),
                I::DropTyped { src, type_ref }
                    if src != root && Some(src) != unit && Self::inert_drop(&type_ref) => {}
                I::TryEnd | I::Nop => {}
                I::Jmp { offset: 0.. } => next = step.target?,
                I::Ret { value } if Some(value) == unit => return Some(checkpoint),
                I::RetV => return Some(checkpoint),
                _ => return None,
            }
        }
    }

    fn walk(
        &self,
        start: usize,
        absent: Maybe<usize>,
        follow: impl FnMut(&Step) -> Maybe<bool>,
    ) -> Maybe<()> {
        self.walk_edges(start, true, absent, follow)
    }

    // A proof invalidated by unwind_to_handler can cover just normal edges.
    // All other proofs must include the exceptional successors as well.
    fn walk_edges(
        &self,
        start: usize,
        handlers: bool,
        absent: Maybe<usize>,
        follow: impl FnMut(&Step) -> Maybe<bool>,
    ) -> Maybe<()> {
        self.walk_from([start], handlers, absent, follow)
    }

    fn walk_from(
        &self,
        starts: impl IntoIterator<Item = usize>,
        handlers: bool,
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
        for start in starts {
            enqueue(&mut pending, start)?;
        }
        for step in &self.steps {
            if handlers && step.handler && step.target != absent {
                enqueue(&mut pending, step.target?)?;
            }
        }
        while let Some(index) = pending.pop() {
            let step = self.steps.get(index)?;
            if !follow(step)? {
                continue;
            }
            if let Some(target) = step.target
                && (handlers || !step.handler)
            {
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
        if step.borrow.is_some() || matches!(step.prefix, Prefix::Observer) {
            return false;
        }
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
    pub foldable: bool,
    pub numeric: Maybe<numeric::Prefix>,
    pub condition: Reg,
    pub projection: Maybe<Reg>,
    pub direct_operands: super::DirectOperands,
    pub methods: super::MethodGuards,
    pub absent_handler: Maybe<u16>,
}

enum ReceiverHistory {
    Isolated { absent: Maybe<usize> },
    CheckFrame,
}

// A receiver can leave a reference to the slot across assignments. For a
// bound producer, prove that its isolated body cannot publish r0. For a
// plain unary method we cannot infer this from the selector. Require that
// the actual frame never issued a borrow for this slot, without granting
// an exception for any cleanup handler. Mixed cases retain the owner.
fn receiver_cleanup(
    module: &VbcModule,
    body: &Body<'_>,
    producer: &Function,
    reg: Reg,
) -> Maybe<ReceiverHistory> {
    let mut reused = false;
    let mut plain = false;
    for step in &body.steps {
        // Check even unreachable instructions and earlier lifetimes of
        // the same physical slot. A later store does not revoke a borrow.
        if step.borrow == Some(reg) {
            return None;
        }
        if step.receiver == Some(reg) {
            if step.args?.count != 0 {
                return None;
            }
            if step.plain_method {
                plain = true;
            } else if step.exact_call == Some(producer.id) {
                reused = true;
            } else {
                return None;
            }
        }
    }
    if plain {
        return (!reused).then_some(ReceiverHistory::CheckFrame);
    }
    if reused {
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
    }
    // A previous loop's cleanup may mention this same physical slot. Its
    // lifetime is a runtime obligation, never inferred from lexical order.
    for step in &body.steps {
        if step.handler {
            let target = step.target?;
            let mut pc = body.steps[target].pc;
            if matches!(decode_instruction(body.wire, &mut pc).ok()?, I::DropTyped { src, .. } if src == reg)
            {
                return Some(ReceiverHistory::Isolated {
                    absent: Some(target),
                });
            }
        }
    }
    Some(ReceiverHistory::Isolated { absent: None })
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
    let history = receiver_cleanup(module, &body, producer, reg)?;
    let absent = match history {
        ReceiverHistory::Isolated { absent } => absent,
        ReceiverHistory::CheckFrame => None,
    };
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
    let last = if projection.is_some() {
        body.after_last_projection(start, reg)
    } else {
        start
    };
    if last != start {
        pc = body.steps.get(last)?.pc;
    }
    let mut direct_operands = super::DirectOperands::default();
    let mut methods = super::MethodGuards::default();
    let mut nested = false;
    let ordinary = body.walk(last, absent, |step| {
        // Reads precede any destination store, including overlapping calls.
        if step.reads_explicitly(reg) {
            return None;
        }
        nested |= step.exact_call.is_some() && step.writes != Some(reg);
        if step.args.is_some() && step.exact_call.is_none() {
            // Only Call and CallM have ranges in our closed vocabulary.
            if step.plain_method && step.args?.count == 0 && projection.is_some() {
                let resume = body.steps.get(body.index(step.pc)? + 1)?.pc;
                methods.add(resume)?;
            } else if step.receiver.is_some() {
                return None;
            } else {
                direct_operands.add(step.pc)?;
            }
        }
        Some(step.writes != Some(reg))
    });
    if ordinary.is_none() {
        // The alternative proof derives all its own obligations.
        direct_operands = super::DirectOperands::default();
        methods = super::MethodGuards::default();
        if let Some(edge) = body.skip_observer(body.index(pc)?, last, reg) {
            methods.skip_edge = Some(edge);
            if projection.is_none() && jumps_on_test && absent.is_none() {
                methods.after_try = body.guarded_arm(edge, reg);
                if methods.after_try.is_none() {
                    methods.after_try = body.replaced_arm(edge, reg);
                    methods.replaced_with_unit = methods.after_try.is_some();
                }
            }
        } else {
            // No handler exemptions or virtual object. A successful
            // replacement in the same slot or frame exit ends ownership.
            if absent.is_some() || projection.is_none() {
                return None;
            }
            body.deferred_calls(last, reg)?;
            methods.deferred = true;
        }
    } else if body
        .method_region(last, reg, absent, &mut methods)
        .is_none()
    {
        // A nested traversal can issue any number of calls, including
        // repeated visits to the same unary method. The walk still proved
        // non-use through every overwrite. Keep the real value and check
        // *every* dispatch until replacement or departure instead of
        // inferring a last invocation from the order of PCs.
        if !nested || absent.is_some() || body.steps.iter().any(|s| s.receiver == Some(reg)) {
            return None;
        }
        methods.deferred = true;
    }
    methods.check_receiver = matches!(history, ReceiverHistory::CheckFrame);
    // This proof is additional to the full suffix walk. A miss still needs
    // the original guard and a real allocation, even on a warmed method.
    let numeric = if ordinary.is_some() && !methods.deferred && last == start {
        projection.and_then(|out| {
            numeric::Prefix::prove(module, &body, pc, reg, dst, out, methods)
        })
    } else {
        None
    };
    Some(Consumption {
        end: pc.try_into().ok()?,
        reads: reads + (last - start) as u64,
        numeric,
        foldable: !methods.deferred
            && last == start
            && methods.last().is_none()
            && methods.skip_edge.is_none(),
        condition: dst,
        projection,
        direct_operands,
        methods,
        absent_handler: absent
            .map(|i| u16::try_from(body.steps[i].pc))
            .transpose()
            .ok()?,
    })
}
