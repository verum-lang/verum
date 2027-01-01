//! Last use of a fresh sum in the caller. Always reason about wire PCs,
//! including handler edges. Cached IR offsets can be instruction indices.

use crate::{
    bytecode::decode_instruction,
    encoding::decode_reg,
    instruction::{Instruction as I, Opcode, Reg, RegRange, TextSubOpcode},
    iteration_step::{isolated_step, flow::{Prefix, Step, Vocabulary}},
    module::{FunctionDescriptor as Function, FunctionId, VbcModule},
    types::{StringId, TypeRef},
};
use verum_common::{List, Maybe};

pub(super) mod appends;
pub(super) mod byte_views;
pub(super) mod detached;
pub(super) mod handoff;
pub(super) mod lists;
pub(super) mod numeric;
pub(in crate::interpreter) mod trim;
pub(super) mod record_calls;
pub(in crate::interpreter) mod record_readers;

#[cfg(test)]
#[path = "../../../tests/interpreter/step_capture.rs"]
mod step_capture;

// A proof miss simply retains the allocation. Bound both decoding and the
// size of the work list independently of VM execution limits.
const MAX_BYTES: usize = 16 * 1024;
const MAX_STEPS: usize = crate::iteration_step::flow::MAX_CONSUMER_STEPS;

// Mirror the first, unconditional resolved-frame path of execute_method_call.
// The more general try_bound_method can also select later name-based paths;
// those cannot establish an exact set of caller operands. A staged witness
// cannot precede this binding, and a plain method is never resolved here.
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

// A consumer may retain the relevant operations during the initial decode.
// Targets are still wire offsets here. No plan is usable until read_with
// has validated every target and the complete control-flow vocabulary.
type Capture<'a> = dyn FnMut(&I, &Step, usize) -> Maybe<()> + 'a;

struct Body<'a> {
    wire: &'a [u8],
    steps: List<Step>,
}

// Indices in a single decoded body. A matching call and backedge establish
// the interval only. They do not make the intervening operations executable.
struct CycleBounds {
    header: usize,
    receiver: Reg,
    close: usize,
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
        mut capture: Maybe<&mut Capture<'_>>,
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
            let end = pc;
            let step = if let I::BindMethodReceiver { ref type_ref } = op {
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
                step.exact_call = frame_target(module, type_ref, StringId(method_id), args.count);
                step
            } else {
                let mut step = Step::decode(at, pc, &op, f.register_count, vocabulary)?;
                if matches!(vocabulary, Vocabulary::Record | Vocabulary::RecordCaller)
                    && let I::Call { func_id, args, .. } = op
                {
                    step.exact_call = record_readers::positional_target(module, func_id, args.count);
                }
                if vocabulary == Vocabulary::LastUse
                    && let I::CallG { func_id, .. } = op
                {
                    // CallG has no runtime revocation hook. Restrict it to
                    // ordinary bytecode dispatch with an exact argument range.
                    let id = module.resolved_function_id(func_id);
                    if crate::stub_ranges::is_remap_poison(id.0)
                        || !appends::closed_operands(module, &op)
                    {
                        return None;
                    }
                    step.exact_call = Some(id);
                }
                step
            };
            if pc <= at || pc > len {
                return None;
            }
            if let Some(record) = capture.as_deref_mut() {
                record(&op, &step, end)?;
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
        if vocabulary == Vocabulary::LastUse && Step::invalid_witness(steps.as_slice()).is_some() {
            return None;
        }
        Some(Self { wire, steps })
    }

    fn index(&self, pc: usize) -> Maybe<usize> {
        self.steps
            .as_slice()
            .binary_search_by_key(&pc, |s| s.pc)
            .ok()
    }

    /// Restrict the scalar continuation to the actual binding which
    /// returned here. Targets in this body are already instruction indices,
    /// including exceptional edges. Keep one entry and a single backedge.
    fn cycle_bounds(
        &self,
        resume: usize,
        start: usize,
        result: Reg,
        producer: FunctionId,
    ) -> Maybe<CycleBounds> {
        let header = self.index(resume)?.checked_sub(1)?;
        let call = self.steps.get(header)?;
        let receiver = call.receiver?;
        if call.plain_method
            || call.writes != Some(result)
            || call.args?.count != 0
            || call.exact_call.is_some_and(|id| id != producer)
            || self.wire.get(call.pc) != Some(&(Opcode::Extended as u8))
        {
            return None;
        }
        let close = start + self.steps.as_slice().get(start..)?.iter().position(|s| s.target == Some(header))?;
        if self.steps[close].fallthrough || self.steps[close].handler {
            return None;
        }
        Some(CycleBounds { header, receiver, close })
    }

    fn cycle(
        &self,
        resume: usize,
        start: usize,
        result: Reg,
        producer: FunctionId,
        method_pair: bool,
    ) -> Maybe<super::Cycle> {
        let CycleBounds { header, receiver, close } =
            self.cycle_bounds(resume, start, result, producer)?;
        let call = &self.steps[header];
        let mut leaders = List::new();
        let mut exits = List::new();
        let mut continuation = start;
        let mut branch = false;
        for (i, step) in self.steps.iter().enumerate() {
            if !(start..close).contains(&i) {
                if step.target.is_some_and(|to| {
                    header < to && to <= close || method_pair && to == header && i != close
                }) {
                    return None;
                }
                continue;
            }
            if step.handler {
                return None;
            }
            if i < continuation {
                continue;
            }
            if let Some(to) = step.target {
                if to <= i || to > close || leaders.len() >= 3 {
                    return None;
                }
                leaders.push(self.steps[to].pc);
                if method_pair {
                    // One continuing path and a single latch. The complete
                    // last-use walk already visited both arms. Only omit a
                    // straight-line return from this speculative path. No
                    // call, branch or new handler may precede that return.
                    if !step.fallthrough || exits.len() == 2 {
                        return None;
                    }
                    let terminal = self.steps.as_slice().get(i + 1..to)?.iter().find(|s| {
                        !s.fallthrough || s.target.is_some() || s.args.is_some()
                    })?;
                    if self.wire.get(terminal.pc) != Some(&(Opcode::Ret as u8)) {
                        return None;
                    }
                    continuation = to;
                    exits.push(super::GuardedExit {
                        branch: step.pc,
                        fallthrough: self.steps[i + 1].pc,
                        continuation: self.steps[to].pc,
                    });
                    continue;
                }
                if step.fallthrough {
                    if branch || leaders.len() >= 3 {
                        return None;
                    }
                    branch = true;
                    leaders.push(self.steps[i + 1].pc);
                }
            } else if !step.fallthrough {
                return None;
            }
        }
        leaders.sort_unstable();
        leaders.dedup();
        Some(super::Cycle { header: call.pc, receiver, close: self.steps[close].pc, leaders, exits })
    }

    // Require a real witnessed consumer on the projection arm, including
    // when certifying the sibling empty edge. A witness in a different
    // block (for instance after Ret) must never enlarge the vocabulary.
    fn witnessed_projection(&self, branch: usize, reg: Reg) -> bool {
        let Some(projection) = self.steps.get(branch + 1) else {
            return false;
        };
        if !matches!(projection.prefix, Prefix::Projection)
            || !projection.operand(reg)
            || projection.writes == Some(reg)
        {
            return false;
        }
        for (i, step) in self.steps.iter().enumerate().skip(branch + 2) {
            if matches!(step.prefix, Prefix::Witness) {
                return self.steps.get(i + 1).is_some_and(|call| {
                    call.plain_method
                        && call.receiver != Some(reg)
                        && call.writes != Some(reg)
                        && call.args.is_some_and(|a| a.count > 0 && a.start.0 > reg.0)
                });
            }
            if !step.fallthrough
                || step.target.is_some()
                || step.args.is_some()
                || step.writes == Some(reg)
                || step.reads_explicitly(reg)
            {
                break;
            }
        }
        false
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
    pub cycle: Maybe<super::Cycle>,
    pub observer_header: Maybe<u32>,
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
    Some(ReceiverHistory::Isolated {
        absent: cleanup_candidate(body, reg),
    })
}

// A previous loop's cleanup may mention this same physical slot. Its
// lifetime is a runtime obligation, never inferred from lexical order.
fn cleanup_candidate(body: &Body<'_>, reg: Reg) -> Maybe<usize> {
    for step in &body.steps {
        if step.handler {
            let target = step.target?;
            let mut pc = body.steps[target].pc;
            if matches!(decode_instruction(body.wire, &mut pc).ok()?, I::DropTyped { src, .. } if src == reg)
            {
                return Some(target);
            }
        }
    }
    None
}

/// Match the actual exception destination to a root visited by the same
/// full successor walk as the witnessed projection. A host-provided PC
/// can be an instruction boundary without being one of those roots.
pub(super) fn handler_root(module: &VbcModule, caller: &Function, pc: usize) -> bool {
    let Some(body) = Body::read_with(module, caller, Vocabulary::LastUse, None) else {
        return false;
    };
    let Some(at) = body.index(pc) else {
        return false;
    };
    body.steps.iter().any(|s| s.handler && s.target == Some(at))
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
    let body = Body::read_with(module, caller, Vocabulary::LastUse, None)?;
    let extended = body.steps.iter().any(|step| {
        matches!(
            step.prefix,
            Prefix::Element | Prefix::Witness | Prefix::GenericCall
        )
    });
    // Do not borrow a receiver exemption or an exceptional edge exemption
    // from the older proofs for operators outside their vocabulary.
    if extended
        && (caller.closure_capture_count.is_some()
            || caller.is_generator
            || usize::from(reg.0) < caller.params.len()
            || body.steps.iter().any(|step| step.receiver == Some(reg)))
    {
        return None;
    }
    let history = receiver_cleanup(module, &body, producer, reg)?;
    let absent = match history {
        ReceiverHistory::Isolated { absent } => absent.filter(|_| !extended),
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
    let witnessed = body.steps.iter().any(|s| matches!(s.prefix, Prefix::Witness));
    // A staged type vector proves no value operands. A register result
    // must belong to this frame, outside the implicit r0 scratch slot.
    // Only an exact binding can install it on a witnessed loop edge.
    let witness_loop = witnessed
        && reg != Reg(0)
        && last == start
        && jumps_on_test
        && body.witnessed_projection(branch, reg)
        && body.index(return_pc)?.checked_sub(1).is_some_and(|i| {
            let call = &body.steps[i];
            call.exact_call == Some(producer.id)
                && call.receiver.is_some()
                && call.writes == Some(reg)
                && call.args.is_some_and(|a| a.count == 0)
        });
    let pair_candidate = extended
        && projection.is_some()
        && last == start
        && !witnessed;
    let ordinary = body.walk(last, absent, |step| {
        // Reads precede any destination store, including overlapping calls.
        if step.reads_explicitly(reg) {
            return None;
        }
        nested |= step.exact_call.is_some() && step.writes != Some(reg);
        if step.args.is_some() && step.exact_call.is_none() {
            if witness_loop
                && projection.is_some()
                && step.plain_method
                && step.writes != Some(reg)
                && step.args?.count > 0
                && step.args?.start.0 > reg.0
                && matches!(
                    body.steps[body.index(step.pc)?.checked_sub(1)?].prefix,
                    Prefix::Witness
                )
            {
                // The dynamic check must see an actual source frame for
                // every such dispatch, including repeated visits.
                methods.witnessed = true;
                methods.deferred = true;
            } else if pair_candidate
                && step.plain_method
                && step.args?.count == 1
                && step.writes != Some(reg)
            {
                // Static disjointness is necessary but insufficient. Retain
                // the physical owner until every visited dispatch, including
                // the first after a branch, proves its *live* operands.
                methods.add(body.steps.get(body.index(step.pc)? + 1)?.pc)?;
                methods.deferred = true;
                methods.borrowed_pair = true;
            } else if extended {
                return None;
            } else if step.plain_method && step.args?.count == 0 && projection.is_some() {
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
        // Treat unknown dispatch on a live edge as an observation, even
        // for a witnessed method with zero explicit arguments. The old
        // deferred proofs do not cover these additional instructions.
        if extended {
            return None;
        }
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
    } else if !methods.borrowed_pair
        && body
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
    if witness_loop && projection.is_none() {
        // No unresolved call on this edge. Use the ordinary real owner
        // and the same frame checks, including inside synchronous glue.
        methods.witnessed = true;
    }
    if !methods.witnessed && body.steps.iter().any(|s| matches!(s.prefix, Prefix::ResourceCheck)) {
        return None;
    }
    methods.check_receiver = extended || matches!(history, ReceiverHistory::CheckFrame);
    // This proof is additional to the full suffix walk. A miss still needs
    // the original guard and a real allocation, even on a warmed method.
    let numeric = if ordinary.is_some() && !methods.deferred && last == start {
        projection.and_then(|out| {
            numeric::Prefix::prove(module, &body, pc, reg, dst, out, methods)
        })
    } else {
        None
    };
    let foldable = !methods.witnessed
        && !methods.deferred
        && last == start
        && methods.last().is_none()
        && methods.skip_edge.is_none();
    // A closed observer needs the same single-entry/single-backedge proof,
    // in addition to (never instead of) the complete last-use walk. A
    // candidate cycle gives no authority to fold the ordinary return.
    let observed = ordinary.is_some()
        && last == start
        && !methods.witnessed
        && !methods.deferred
        && match (methods.resumes, methods.skip_edge) {
            ([first, second], None) => first != 0 && second > first,
            ([first, 0], Some((from, to))) => {
                from < first && first <= to && numeric.as_ref().is_some_and(numeric::Prefix::closed_bypass)
            }
            _ => false,
        };
    Some(Consumption {
        end: pc.try_into().ok()?,
        cycle: if projection.is_some() && (foldable && numeric.is_none() || observed) {
            body.cycle(return_pc, start, reg, producer.id, observed && methods.skip_edge.is_none())
        } else {
            None
        },
        // A private observer may follow only its own backedge. The wire
        // walk merged Bind+CallM and validated every branch destination.
        // Reaching this PC never grants permission to enter another call.
        observer_header: methods.last().and_then(|_| {
            let call = body.steps.get(body.index(return_pc)?.checked_sub(1)?)?;
            (call.writes == Some(reg) && call.args.is_some() && !call.plain_method)
                .then(|| u32::try_from(call.pc).ok())?
        }),
        reads: reads + (last - start) as u64,
        numeric,
        foldable,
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
