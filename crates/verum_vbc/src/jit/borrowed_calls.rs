//! Image-local, straight-line groups of shared record reads. The plan
//! certifies operand flow and exact PCs, not the live receiver or its loan.
//! Plans retain only guest indices. A selected sequence borrows the arena.

use super::{
    CompiledEntry, JitCache, JitSlot, MAX_CALLEE_COMPILE_DEPTH,
    borrowed_run::MAX_READERS,
    verify::{
        MAX_JIT_INSTRUCTIONS, MAX_JIT_REGISTERS, ViewKind, classify_view_param, is_scalar_rep,
    },
};
use crate::{
    bytecode::decode_instruction,
    instruction::{Instruction, Reg},
    interpreter::dispatch_table::handlers::{permits_native_body, positional_target},
    module::{FunctionId, VbcModule},
    typed_facts::TypedExecutionFacts,
    types::TypeId,
};
use std::sync::Arc;
use verum_common::List;

pub(crate) enum Operation<'a> {
    Ref {
        dst: Reg,
    },
    Mov {
        dst: Reg,
        src: Reg,
    },
    Call {
        dst: Reg,
        argument: Reg,
        callee: FunctionId,
        entry: &'a CompiledEntry,
    },
}

pub(crate) struct Step<'a> {
    pub pc: u32,
    pub next_pc: u32,
    pub operation: Operation<'a>,
}

pub(crate) struct Sequence<'a> {
    pub caller: FunctionId,
    pub receiver: Reg,
    pub required: ViewKind,
    pub(super) prepares_call: bool,
    // If present, this argument already holds the owner. Enter at Call.
    pub(super) staged: Option<Reg>,
    steps: &'a [Wire],
    slots: &'a [JitSlot],
}

impl<'a> Sequence<'a> {
    #[inline]
    pub fn len(&self) -> usize {
        self.steps.len()
    }

    /// All steps before this boundary have committed their guest writes.
    /// A declined child resumes at its Call, not the preceding Ref.
    #[inline]
    pub fn resume_pc(&self, committed: usize) -> Option<u32> {
        if committed == self.steps.len() {
            self.steps.last().map(|step| step.next_pc)
        } else {
            self.steps.get(committed).map(|step| step.pc)
        }
    }

    #[inline]
    pub fn step(&self, index: usize) -> Option<Step<'a>> {
        let &Wire {
            pc,
            next_pc,
            dst,
            op,
        } = self.steps.get(index)?;
        let operation = match op {
            Op::Ref => Operation::Ref { dst },
            Op::Mov(src) => Operation::Mov { dst, src },
            Op::Call(argument, callee) => {
                let JitSlot::Compiled(entry) = self.slots.get(callee.0 as usize)? else {
                    return None;
                };
                Operation::Call {
                    dst,
                    argument,
                    callee,
                    entry,
                }
            }
        };
        Some(Step {
            pc,
            next_pc,
            operation,
        })
    }
}

#[derive(Clone, Copy)]
enum Op {
    Ref,
    Mov(Reg),
    Call(Reg, FunctionId),
}

struct Wire {
    pc: u32,
    next_pc: u32,
    dst: Reg,
    op: Op,
}

// All offsets below index one bounded function, never the module bytecode.
const _: () = assert!(MAX_JIT_INSTRUCTIONS + MAX_READERS <= u16::MAX as usize);

// Allocate a native handle only for a closed entry. A cold site or a
// partially warm suffix occupies no machine-code descriptor.
enum Ready {
    Fresh,
    // The ordinary dispatcher may publish this exact operand later. The
    // probe only permits another link attempt, never an unchecked call.
    Waiting(u16),
    // The direct-site interface cannot encode this operand in this image.
    Unaddressable,
    // Seal the physical entry opcode together with the image-local entry.
    // Neither a cold wire nor an ordinal alone authorizes execution.
    Native {
        pc: u32,
        group: super::borrowed_run::Group,
    },
}

/// Short-lived dispatch decision. No native pointer, frame or loan survives
/// the immutable probe. The active policy is checked again on cache take.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum BorrowedRoute {
    Prepare,
    Link,
    // Index in this caller's immutable table, valid for this probe only.
    Native(u16),
}

impl Ready {
    #[inline]
    fn can_link(&self, present: impl FnOnce(u16) -> bool) -> bool {
        match self {
            Self::Fresh => true,
            Self::Waiting(operand) => present(*operand),
            Self::Native { .. } | Self::Unaddressable => false,
        }
    }
}

struct Group {
    receiver: Reg,
    type_id: TypeId,
    fields: u16,
    callee: FunctionId,
    // Exclusive interval of one reader, including any preparation for
    // an adjacent ordinary call. Never includes that call or its result.
    prepares_call: bool,
    staged: bool,
    begin: u16,
    end: u16,
    // Group indices. The next child to link and the first incompatible
    // group respectively. Each successful extension is permanent.
    linked: u16,
    limit: u16,
    // Set only during the initial scan. A shortened link cannot grant
    // permission to enter an otherwise ineligible singleton.
    unary: bool,
    ready: Option<Box<Ready>>,
}

impl Group {
    fn same_root(&self, other: &Self) -> bool {
        self.staged == other.staged
            && self.receiver == other.receiver
            && self.required() == other.required()
    }

    fn entry(&self, steps: &[Wire]) -> u32 {
        steps[usize::from(self.begin) + usize::from(self.staged)].pc
    }

    fn accepts(&self, module: &VbcModule, child: &CompiledEntry) -> bool {
        child.can_link_read_only()
            && module
                .get_function(self.callee)
                .is_some_and(|f| f.register_count == child.frame_reg_count)
            && (1..=child.register_count()).contains(&child.frame_reg_count)
            && child.register_count() <= MAX_JIT_REGISTERS
            && matches!(child.param_reps(), [rep] if !is_scalar_rep(*rep))
            && usize::from(child.nested_frames) < MAX_CALLEE_COMPILE_DEPTH
            && child.view_params().first().is_some_and(|root| {
                root.param_idx == 0 && root.view_idx == 0 && root.kind == self.required()
            })
    }

    fn required(&self) -> ViewKind {
        ViewKind::Record {
            type_id: self.type_id,
            field_count: self.fields,
        }
    }
}

#[derive(Default)]
pub(super) struct Body {
    // Structural eligibility only. Child admission and linking remain live checks.
    has_many: bool,
    by_pc: crate::interpreter::AddrTable<u32, u16>,
    groups: List<Group>,
    steps: List<Wire>,
}

pub(super) type Plans = crate::interpreter::AddrTable<FunctionId, Option<Box<Body>>>;

struct Flow {
    receiver: Reg,
    active: Reg,
    // A pending loan has no slot in the installed plan. The interval
    // following its first instruction can contain only proven moves.
    pending: Option<Wire>,
}

impl Wire {
    /// Commit only the prefix of a verified call. A bare Ref or staged
    /// Mov is already complete. One forwarding move is still in the scanner.
    /// For longer prefixes replay just the accepted, disjoint Mov operands
    /// from the same immutable bytes. A rejected prefix costs constant space.
    fn commit_prefix(
        self,
        steps: &mut List<Wire>,
        body: &[u8],
        call_pc: u32,
        last_move: Option<(u32, Reg, Reg)>,
    ) -> Option<()> {
        let start = self.next_pc;
        steps.push(self);
        if start == call_pc {
            return Some(());
        }
        let (last, dst, src) = last_move?;
        let mut cursor = start as usize;
        while cursor < last as usize {
            let pc = cursor as u32;
            let Instruction::Mov { dst, src } = decode_instruction(body, &mut cursor).ok()? else {
                return None;
            };
            steps.push(Wire {
                pc,
                next_pc: cursor as u32,
                dst,
                op: Op::Mov(src),
            });
        }
        if cursor != last as usize || last >= call_pc {
            return None;
        }
        steps.push(Wire { pc: last, next_pc: call_pc, dst, op: Op::Mov(src) });
        Some(())
    }
}

impl Body {
    // Classify from the physical beginning in one pass, including negative
    // PCs. Suffix entries share their instructions with the first entry.
    #[cold]
    fn read(module: &VbcModule, caller: FunctionId) -> Option<Box<Self>> {
        let desc = module.get_function(caller)?;
        let fact = module.typed_facts.get(caller)?;
        if desc.id != caller
            || !permits_native_body(module, desc)
            || !(1..=MAX_JIT_REGISTERS).contains(&desc.register_count)
            || desc.params.len() != fact.param_reps.len()
            || fact.param_reps.len() != fact.param_ownership.len()
            || TypedExecutionFacts::function_bytecode_digest(module, caller).ok()?
                != fact.bytecode_digest
        {
            return None;
        }
        let start = desc.bytecode_offset as usize;
        let end = start.checked_add(desc.bytecode_length as usize)?;
        let body = module.bytecode.get(start..end)?;
        let mut plan = Self::default();
        let mut cursor = 0;
        let mut flow = None;
        let mut last_move = None;
        for _ in 0..MAX_JIT_INSTRUCTIONS {
            if cursor == body.len() {
                break;
            }
            let pc = cursor as u32;
            let op = decode_instruction(body, &mut cursor).ok()?;
            let next_pc = cursor as u32;
            // A direct Call may follow a single receiver move with no guest
            // Ref. Never reinterpret a loan move or a previous scalar result.
            let previous_move = last_move.take();
            if let Instruction::Mov { dst, src } = op {
                last_move = Some((pc, dst, src));
            }
            if flow.is_none()
                && let Some((start, dst, src)) = previous_move
                && let Instruction::Call { args, .. } = op
                && args.count == 1 && args.start == dst
                && src != dst && src.0 < desc.register_count && dst.0 < desc.register_count
            {
                flow = Some(Flow {
                    receiver: src,
                    active: dst,
                    pending: Some(Wire { pc: start, next_pc: pc, dst, op: Op::Mov(src) }),
                });
            }
            if let Instruction::Ref { dst, src } = op {
                flow = None;
                if src.0 < desc.register_count && dst.0 < desc.register_count && dst != src {
                    flow = Some(Flow {
                        receiver: src,
                        active: dst,
                        pending: Some(Wire { pc, next_pc, dst, op: Op::Ref }),
                    });
                }
                continue;
            }

            let Some(mut chain) = flow.take() else {
                continue;
            };
            let writable = |dst: Reg| dst.0 < desc.register_count && dst != chain.receiver;
            let (dst, op) = match op {
                Instruction::Mov { src, dst }
                    if src == chain.active && writable(dst) && src != dst =>
                {
                    (dst, Op::Mov(src))
                }
                Instruction::Call { dst, func_id, args }
                    if chain.pending.is_some()
                        && writable(dst)
                        && args.count == 1
                        && args.start == chain.active
                        && dst != args.start =>
                {
                    let Some(callee) = positional_target(module, func_id, 1) else {
                        continue;
                    };
                    if callee == caller {
                        continue;
                    }
                    let Some(cf) = module.typed_facts.get(callee) else {
                        continue;
                    };
                    let Some(target) = module.get_function(callee) else {
                        continue;
                    };
                    let Some(root) = classify_view_param(module, target, 0, cf, 0) else {
                        continue;
                    };
                    let ViewKind::Record {
                        type_id,
                        field_count,
                    } = root.kind
                    else {
                        continue;
                    };
                    if root.writable {
                        continue;
                    }
                    let prefix = chain.pending.take()?;
                    let begin = u16::try_from(plan.steps.len()).ok()?;
                    let staged = matches!(prefix.op, Op::Mov(_));
                    if staged {
                        // Keep the exact semantic Tier-0 borrow. The ABI may
                        // retain it or erase only this outer reference, as in
                        // classify_view_param and ordinary positional calls.
                        use crate::types::{CbgrTier, Mutability, TypeRef};
                        let Some([Some(semantic)]) = target.semantic_parameter_types() else {
                            continue;
                        };
                        let abi = &target.params[0].type_ref;
                        if !is_scalar_rep(cf.return_rep)
                            || !matches!(
                                semantic,
                                TypeRef::Reference {
                                    inner,
                                    tier: CbgrTier::Tier0,
                                    mutability: Mutability::Immutable,
                                } if **inner == TypeRef::Concrete(type_id)
                                    && (abi == semantic || abi == inner.as_ref())
                            )
                        {
                            continue;
                        }
                    }
                    if !is_scalar_rep(cf.return_rep) {
                        // Only the existing Flow has proved the reference and
                        // its moves. Keep that prefix on physical fallthrough
                        // from the same reader. A gap or a changed root leaves
                        // the next Ref to dispatch. No callee effects move.
                        if let Some(previous) = plan.groups.last_mut()
                            && !previous.staged
                            && previous.end == begin
                            && previous.receiver == chain.receiver
                            && previous.required() == root.kind
                            && plan.steps.last()?.next_pc == prefix.pc
                        {
                            prefix.commit_prefix(&mut plan.steps, body, pc, previous_move)?;
                            previous.end = u16::try_from(plan.steps.len()).ok()?;
                            previous.prepares_call = true;
                        }
                        continue;
                    }
                    prefix.commit_prefix(&mut plan.steps, body, pc, previous_move)?;
                    let index = plan.groups.len() as u16;
                    plan.groups.push(Group {
                        receiver: chain.receiver,
                        type_id,
                        fields: field_count,
                        callee,
                        prepares_call: false,
                        staged,
                        begin,
                        end: 0,
                        linked: index,
                        limit: index + 1,
                        unary: false,
                        ready: None,
                    });
                    (dst, Op::Call(args.start, callee))
                }
                _ => continue,
            };
            chain.active = dst;
            if chain.pending.is_none() {
                plan.steps.push(Wire { pc, next_pc, dst, op });
                plan.groups.last_mut()?.end = u16::try_from(plan.steps.len()).ok()?;
            }
            flow = Some(chain);
        }
        if cursor != body.len() || plan.groups.is_empty() {
            return None;
        }
        // A lone reader has no native route. Keep its precise wire slice
        // for preparation, without allocating a one-entry lookup table.
        if plan.groups.len() > 1 {
            plan.by_pc = crate::interpreter::AddrTable::with_capacity(plan.groups.len());
            plan.by_pc.insert(plan.groups[0].entry(&plan.steps), 0);
        }
        // Only physically adjacent sites share one native invocation.
        // Across a gap the two sites reuse their own compiled entries,
        // each with a fresh loan, guard checks and point of resumption.
        for i in (1..plan.groups.len()).rev() {
            let (left, right) = plan.groups.as_mut_slice().split_at_mut(i);
            let previous = &mut left[i - 1];
            let next = &mut right[0];
            plan.by_pc.insert(next.entry(&plan.steps), i as u16);
            if !previous.same_root(next) {
                continue;
            }
            plan.has_many = true;
            if plan.steps[usize::from(previous.end) - 1].next_pc
                == plan.steps[usize::from(next.begin)].pc
            {
                previous.limit = next.limit;
            } else if !previous.staged {
                previous.unary = true;
                // A longer entry on the right always retains priority.
                next.unary = usize::from(next.limit) == i + 1;
            }
        }
        Some(Box::new(plan))
    }

    #[inline]
    fn lookup_pc(&self, pc: u32) -> Option<u16> {
        self.by_pc.get(&pc).copied()
    }

    // Only cold planning inspects an isolated call. Dispatch and linking
    // still require the image-local index of a possible multi-site body.
    fn wire_index(&self, pc: u32) -> Option<u16> {
        if let [only] = self.groups.as_slice() {
            return (only.entry(&self.steps) == pc).then_some(0);
        }
        self.lookup_pc(pc)
    }

    fn prepare(&mut self, module: &VbcModule, slots: &[JitSlot], pc: u32) -> bool {
        let Some(start) = self.wire_index(pc) else {
            return false;
        };
        let index = usize::from(start);
        let head = &self.groups[index];
        if head.ready.is_some() {
            return true;
        }
        let mut cursor = head.linked;
        let limit = head.limit.min(start + MAX_READERS as u16);
        while cursor < limit {
            let group = &self.groups[usize::from(cursor)];
            match slots.get(group.callee.0 as usize) {
                Some(JitSlot::Compiled(child)) if group.accepts(module, child) => {
                    // Reuse a suffix already linked from its own entry.
                    cursor = group.linked.max(cursor + 1).min(limit);
                }
                // No speculation. Normal dispatch can warm a missing child.
                Some(JitSlot::Unseen | JitSlot::Compiling) => break,
                _ => {
                    self.groups[index].limit = cursor;
                    break;
                }
            }
        }
        let head = &mut self.groups[index];
        head.linked = cursor;
        // A later Unseen slot is not a permanent boundary. Preserve the
        // usable prefix, but delay machine code until the full run is known.
        if cursor == limit.min(head.limit)
            && (cursor - start >= 2 || (head.unary && cursor > start))
        {
            head.ready = Some(Box::new(Ready::Fresh));
        }
        cursor > start
    }

    // A fused run starts before its last wire reader. Its suffix need
    // never be installed separately. When the target arrives, inspect only
    // heads within the reader bound. When a head arrives, try its exact end.
    #[cold]
    fn link_group_exit(&mut self, module: &VbcModule, caller: FunctionId, installed: u16) {
        let i = usize::from(installed);
        let end = usize::from(self.groups[i].linked);
        let (target, heads) = if end == i + 1 {
            (i, i.saturating_sub(MAX_READERS - 1)..i.saturating_sub(1))
        } else if end > i + 1 && end - i < MAX_READERS {
            (end, i..i + 1)
        } else {
            return;
        };
        if heads.is_empty() || target >= self.groups.len() {
            return;
        }
        let (prefix, suffix) = self.groups.as_mut_slice().split_at_mut(target);
        let next = &suffix[0];
        if !next.unary
            || next.prepares_call
            || usize::from(next.limit) != target + 1
            || usize::from(next.linked) != target + 1
            || prefix[target - 1].prepares_call
        {
            return;
        }
        let Some(Ready::Native { pc, group: child }) = next.ready.as_deref() else {
            return;
        };
        for start in heads {
            let head = &mut prefix[start];
            if usize::from(head.linked) != target
                || head.limit != head.linked
                || !head.same_root(next)
            {
                continue;
            }
            if let Some(Ready::Native { group, .. }) = head.ready.as_deref_mut() {
                group.link_group_exit(module, caller, target - start, child, (*pc, target as u16));
            }
        }
    }

    // The second installation is the only point at which this adjacent
    // pair can become complete. Neither native descriptor can be replaced
    // without discarding the whole image-local Body.
    #[cold]
    fn link_edge(
        &mut self,
        module: &VbcModule,
        caller: FunctionId,
        next: u16,
        arena: &mut super::ExecCodeArena,
    ) {
        let i = usize::from(next);
        let Some([a, b]) = self.groups.as_mut_slice().get_mut(i.saturating_sub(1)..=i) else {
            return;
        };
        if !a.unary
            || !b.unary
            || a.prepares_call
            || b.prepares_call
            || a.limit != next
            || Some(b.limit) != next.checked_add(1)
            || !a.same_root(b)
        {
            return;
        }
        if let (
            Some(Ready::Native { group: first, .. }),
            Some(Ready::Native { pc, group: second }),
        ) = (a.ready.as_deref_mut(), b.ready.as_deref())
        {
            first.link_edge(module, caller, second, (*pc, next), arena);
        } else {
            return;
        }
        // Recompute descendant capacity in reverse wire order. A fused head
        // jumps over its own children, which need no standalone entry. Its
        // exclusive end names the first possible successor. At most one
        // bounded backward pass is needed, even for overlapping heads.
        for start in (i.saturating_sub(MAX_READERS - 1)..i).rev() {
            let target = usize::from(self.groups[start].linked);
            if target <= start || target > i {
                continue;
            }
            let (prefix, suffix) = self.groups.as_mut_slice().split_at_mut(target);
            let (Some(Ready::Native { group: left, .. }), Some(Ready::Native { group: right, .. })) =
                (prefix[start].ready.as_deref_mut(), suffix[0].ready.as_deref())
            else {
                continue;
            };
            left.reserve_successor(target as u16, right);
        }
    }

    // Dispatch and every linked edge carry a local ordinal. Check its
    // exact PC against the sealed entry without chasing head.begin into
    // the cold operand stream or retaining any live register binding.
    #[inline]
    pub(super) fn native_at(&self, pc: u32, index: u16) -> Option<&super::borrowed_run::Group> {
        let head = self.groups.get(usize::from(index))?;
        let Ready::Native { pc: start, group } = head.ready.as_deref()? else {
            return None;
        };
        (*start == pc).then_some(group)
    }

    fn selected<'a>(
        &'a self,
        slots: &'a [JitSlot],
        caller: FunctionId,
        pc: u32,
    ) -> Option<Sequence<'a>> {
        let start = self.wire_index(pc)?;
        let head = &self.groups[usize::from(start)];
        if head.linked <= start {
            return None;
        }
        let last = &self.groups[usize::from(head.linked) - 1];
        let begin = usize::from(head.begin);
        Some(Sequence {
            caller,
            receiver: head.receiver,
            required: head.required(),
            prepares_call: last.prepares_call,
            staged: head.staged.then(|| self.steps[begin].dst),
            steps: &self.steps.as_slice()[begin + usize::from(head.staged)..usize::from(last.end)],
            slots,
        })
    }
}

impl JitCache {
    /// Only the immutable wire shape can rule out this entire caller.
    /// A not-yet-selected site, cold child or failed live check cannot.
    pub(crate) fn excludes_reader_groups(
        &self,
        module: &Arc<VbcModule>,
        caller: FunctionId,
    ) -> bool {
        self.is_bound_to(module)
            && self
                .borrowed_plans
                .get(&caller)
                .is_some_and(|cached| cached.as_deref().is_none_or(|body| !body.has_many))
    }

    /// A never-inspected caller gets one cold preparation. An inspected
    /// caller, including a rejected body, is authoritative for this image.
    #[inline]
    pub(super) fn borrowed_route(
        &self,
        module: &Arc<VbcModule>,
        caller: FunctionId,
        pc: u32,
        present: impl FnOnce(u16) -> bool,
    ) -> Option<BorrowedRoute> {
        if self.metered != Some(false)
            || caller.0 as usize >= self.verified_functions
            || !self.is_bound_to(module)
        {
            return None;
        }
        let Some(cached) = self.borrowed_plans.get(&caller) else {
            return Some(BorrowedRoute::Prepare);
        };
        let body = cached.as_deref()?;
        let start = body.lookup_pc(pc)?;
        let head = &body.groups[usize::from(start)];
        if let Some(ready) = head.ready.as_deref() {
            return match ready {
                Ready::Native { .. } => Some(BorrowedRoute::Native(start)),
                _ => ready.can_link(present).then_some(BorrowedRoute::Link),
            };
        }
        if head.linked >= head.limit || (head.limit == start + 1 && !head.unary) {
            return None;
        }
        // Only the first unresolved child can advance this prefix. A final
        // rejection may also close a prefix of two or more usable calls.
        let next = body.groups[usize::from(head.linked)].callee;
        match self.slots.get(next.0 as usize) {
            Some(JitSlot::Unseen | JitSlot::Compiling) => None,
            _ => Some(BorrowedRoute::Prepare),
        }
    }

    pub(crate) fn prepare_borrowed_calls(
        &mut self,
        module: &Arc<VbcModule>,
        caller: FunctionId,
        pc: u32,
    ) -> bool {
        if self.metered != Some(false)
            || !self.is_bound_to(module)
            || caller.0 as usize >= self.verified_functions
        {
            return false;
        }
        if !self.borrowed_plans.contains_key(&caller) {
            self.borrowed_plans.insert(caller, Body::read(module, caller));
        }
        self.borrowed_plans
            .get_mut(&caller)
            .and_then(|cached| cached.as_deref_mut())
            .is_some_and(|body| body.prepare(module, self.slots.as_slice(), pc))
    }

    pub(crate) fn borrowed_sequence(
        &self,
        module: &Arc<VbcModule>,
        caller: FunctionId,
        pc: u32,
    ) -> Option<Sequence<'_>> {
        if self.metered != Some(false) || !self.is_bound_to(module) {
            return None;
        }
        self.borrowed_plans
            .get(&caller)?
            .as_deref()?
            .selected(self.slots.as_slice(), caller, pc)
    }

    #[inline]
    pub(super) fn reader_body(&self, caller: FunctionId) -> Option<&Body> {
        self.borrowed_plans.get(&caller)?.as_deref()
    }

    fn ready_borrowed_plan(&self, caller: FunctionId, pc: u32) -> Option<&Ready> {
        let body = self.borrowed_plans.get(&caller)?.as_deref()?;
        let index = usize::from(body.lookup_pc(pc)?);
        body.groups.get(index)?.ready.as_deref()
    }

    /// Once a site is missing, probe only that operand before rebuilding
    /// the complete reader group. Never cache a loan or a convention check.
    pub(crate) fn borrowed_group_can_link(
        &self,
        caller: FunctionId,
        pc: u32,
        present: impl FnOnce(u16) -> bool,
    ) -> bool {
        self.ready_borrowed_plan(caller, pc)
            .is_some_and(|ready| ready.can_link(present))
    }

    fn update_borrowed_plan(
        &mut self,
        caller: FunctionId,
        pc: u32,
        next: Ready,
    ) -> Option<(&mut Body, u16, &mut super::ExecCodeArena)> {
        let body = self.borrowed_plans.get_mut(&caller)?.as_deref_mut()?;
        let index = body.lookup_pc(pc)?;
        let head = body.groups.get_mut(usize::from(index))?;
        let begin = usize::from(head.begin);
        let first = body.steps.get(begin)?;
        if head.staged {
            let call = body.steps.get(begin + 1)?;
            if call.pc != pc
                || !matches!(first.op, Op::Mov(src) if src == head.receiver)
                || first.next_pc != call.pc
                || !matches!(call.op, Op::Call(arg, id) if arg == first.dst && id == head.callee)
            {
                return None;
            }
        } else if first.pc != pc || !matches!(first.op, Op::Ref) {
            return None;
        }
        let plan = head.ready.as_deref_mut()?;
        if !matches!(plan, Ready::Fresh | Ready::Waiting(_)) {
            return None;
        }
        *plan = next;
        Some((body, index, &mut self.arena))
    }

    pub(crate) fn defer_borrowed_group(&mut self, caller: FunctionId, pc: u32, call_pc: u32) {
        // The verifier names the opcode, Sites::plain_body its first operand.
        let next = match call_pc.checked_add(1).and_then(|p| u16::try_from(p).ok()) {
            Some(operand) => Ready::Waiting(operand),
            None => Ready::Unaddressable,
        };
        let _ = self.update_borrowed_plan(caller, pc, next);
    }

    #[cfg(test)]
    pub(super) fn borrowed_group_at(
        &self,
        caller: FunctionId,
        pc: u32,
        index: u16,
    ) -> Option<&super::borrowed_run::Group> {
        self.reader_body(caller)?.native_at(pc, index)
    }

    #[cfg(test)]
    pub(super) fn borrowed_group(
        &self,
        caller: FunctionId,
        pc: u32,
    ) -> Option<&super::borrowed_run::Group> {
        let body = self.reader_body(caller)?;
        body.native_at(pc, body.lookup_pc(pc)?)
    }

    #[cold]
    pub(super) fn install_borrowed_group(
        &mut self,
        module: &VbcModule,
        caller: FunctionId,
        pc: u32,
        group: super::borrowed_run::Group,
    ) -> Option<u16> {
        let (body, index, arena) =
            self.update_borrowed_plan(caller, pc, Ready::Native { pc, group })?;
        body.link_group_exit(module, caller, index);
        body.link_edge(module, caller, index, arena);
        if let Some(next) = index.checked_add(1) {
            body.link_edge(module, caller, next, arena);
        }
        Some(index)
    }

    #[cfg(test)]
    pub(crate) fn borrowed_calls(
        &mut self,
        module: &Arc<VbcModule>,
        caller: FunctionId,
        pc: u32,
    ) -> Option<Sequence<'_>> {
        self.prepare_borrowed_calls(module, caller, pc)
            .then(|| self.borrowed_sequence(module, caller, pc))?
    }
}

#[cfg(test)]
#[path = "../../tests/interpreter/jit_borrowed_calls.rs"]
mod tests;

#[cfg(test)]
#[path = "../../tests/interpreter/jit_borrowed_fallback.rs"]
mod fallback;

#[cfg(test)]
#[path = "../../tests/interpreter/jit_borrowed_lifetime.rs"]
mod lifetime;
