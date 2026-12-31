//! Prove exclusive construction of a freshly allocated List. A slot
//! address may only enter the immediately following append. The dynamic
//! guard must still witness the real built-in on each such visit.
use super::{Function, I, List, Maybe, Reg, Step, VbcModule, decode_instruction};

pub(in crate::interpreter) struct AppendPlan {
    pub binding: Reg,
    pub sites: List<(u32, u32)>,
    pub protected: u64,
    // Reads of the binding require every successful append to have
    // supplied an actual scalar. A declaration or witness is insufficient.
    pub reads_ints: bool,
}

pub(super) struct Node {
    pub(super) step: Step,
    // At a folded borrow + append, the receiver slot remains a reference.
    pub(super) borrow: Maybe<Reg>,
    copy: bool,
}

fn bit(reg: Reg) -> u64 {
    1u64 << reg.0
}

// The shared decoder also supports instructions whose handlers can consult
// implicit registers or dispatch through wrappers. Admit only operations
// with a closed set of inputs. The paired RefLocal + append is handled
// separately and still needs the built-in's completion at the recorded PC.
pub(super) fn closed_operands(m: &VbcModule, op: &I) -> bool {
    match op {
        I::Nop
        | I::Mov { .. }
        | I::LoadI { .. }
        | I::LoadF { .. }
        | I::LoadNil { .. }
        | I::LoadTrue { .. }
        | I::LoadFalse { .. }
        | I::LoadUnit { .. }
        | I::BinaryI { .. }
        | I::CmpI { .. }
        | I::Ref { .. }
        | I::GetE { .. }
        | I::DropTyped { .. }
        | I::Jmp { .. }
        | I::JmpIf { .. }
        | I::JmpNot { .. }
        | I::TryBegin { .. }
        | I::TryEnd
        | I::RethrowException
        | I::Ret { .. }
        | I::RetV => true,
        // The Views decoder checks the complete operand envelope. Neither
        // byte operation can export an address, but a read in *any* position
        // must still reject a builder or a live alias in the graph below.
        I::MemExtended { sub_op, .. } => {
            m.header.version_minor >= crate::format::BYTES_SPAN_OPS_VERSION
                && Step::byte_span_reads(*sub_op).is_some()
        }
        I::TextExtended { sub_op, .. } => matches!(
            super::TextSubOpcode::from_byte(*sub_op),
            Some(super::TextSubOpcode::AsBytes | super::TextSubOpcode::ByteLen)
        ),
        I::CloneTyped { type_ref, .. } => *type_ref == crate::TypeRef::Concrete(crate::TypeId::U8),
        // A cache miss for Call and *every* unmatched method selection
        // revoke retirement before the next growth. CallG has no such
        // hook: require an exact, non-interceptible body on both paths.
        I::Call { .. } | I::CallM { .. } => true,
        I::CallG { func_id, args, .. } => {
            let id = m
                .resolve_band_id(*func_id)
                .unwrap_or(crate::FunctionId(*func_id));
            m.get_function(id).is_some_and(|f| {
                f.id == id
                    && f.bytecode_length != 0
                    && !f.requires_intrinsic_implementation()
                    && !f.is_generator
                    && f.closure_capture_count.is_none()
                    && f.contexts.is_empty()
                    && f.params.len() == usize::from(args.count)
                    && m.strings.get(f.name).is_some_and(|name| {
                        !crate::interpreter::dispatch_table::handlers::wrapper_name_matches(name)
                    })
            })
        }
        _ => false,
    }
}

impl AppendPlan {
    pub fn prove(m: &VbcModule, f: &Function, root: Reg, after: u32) -> Maybe<Self> {
        Self::build(m, f, root, after, true).map(|(plan, _)| plan)
    }

    // Also used by descriptor retirement. Reuse the *same* branch boundaries,
    // paired appends, closed-operand checks and rethrow-only handlers.
    pub(super) fn graph(
        m: &VbcModule,
        f: &Function,
        root: Reg,
        after: u32,
    ) -> Maybe<(Self, List<Node>)> {
        Self::build(m, f, root, after, false)
    }

    fn build(
        m: &VbcModule,
        f: &Function,
        root: Reg,
        after: u32,
        indexed: bool,
    ) -> Maybe<(Self, List<Node>)> {
        let width = f.register_count;
        if width > 64
            || root.0 >= width
            || usize::from(root.0) < f.params.len()
            || f.bytecode_length > 4096
        {
            return None;
        }
        let start = f.bytecode_offset as usize;
        let wire = m
            .bytecode
            .get(start..start.checked_add(f.bytecode_length as usize)?)?;
        let mut pc = 0;
        // A straight-line initializer may compute scalar inputs before
        // allocation. No loan or handler can outlive that prefix. All
        // subsequent control-flow targets must be inside the suffix.
        loop {
            let at = pc;
            let op = decode_instruction(wire, &mut pc).ok()?;
            if pc == after as usize && matches!(op, I::NewList { dst, .. } if dst == root) {
                break;
            }
            if !indexed || pc >= after as usize {
                return None;
            }
            match op {
                I::Mov { .. } | I::LoadI { .. } | I::BinaryI { .. } | I::CmpI { .. } => {}
                I::CallG { .. } if closed_operands(m, &op) => {}
                _ => return None,
            }
            Step::decode(at, pc, &op, width, super::Vocabulary::Views)?;
        }
        let mut look = pc;
        let binding = match decode_instruction(wire, &mut look).ok()? {
            I::Mov { dst, src } if src == root => {
                if dst.0 >= width || usize::from(dst.0) < f.params.len() {
                    return None;
                }
                pc = look;
                dst
            }
            _ => root,
        };
        let fixed = bit(root) | bit(binding);
        let mut nodes = List::new();
        let mut sites = List::new();
        let mut addressed = 0u64;
        let mut reads_ints = false;
        while pc < wire.len() {
            if nodes.len() >= 256 {
                return None;
            }
            let at = pc;
            let op = decode_instruction(wire, &mut pc).ok()?;
            let (mut step, borrow) = if let I::RefLocal { dst, src } = op {
                if src != binding || dst.0 >= width || fixed & bit(dst) != 0 || sites.len() >= 16 {
                    return None;
                }
                let from = pc;
                let mut call = decode_instruction(wire, &mut pc).ok()?;
                if matches!(call, I::SetCallWitness { .. }) {
                    call = decode_instruction(wire, &mut pc).ok()?;
                }
                let I::CallM {
                    receiver,
                    method_id,
                    args,
                    ..
                } = call
                else {
                    return None;
                };
                if receiver != dst
                    || args.start == dst
                    || !crate::intrinsics::registry::appends_owned_element(
                        verum_common::well_known_types::WellKnownType::List,
                        m.get_string(crate::types::StringId(method_id))?
                            .rsplit('.')
                            .next()?,
                        usize::from(args.count),
                    )
                {
                    return None;
                }
                let mut step = Step::decode(at, pc, &call, width, super::Vocabulary::Views)?;
                step.reads.fill(None); // Receiver is freshly defined. Explicit args remain live.
                sites.push((from as u32, pc as u32));
                (step, Some(dst))
            } else {
                if !closed_operands(m, &op)
                    && !(indexed
                        && matches!(
                            op,
                            I::CloneTyped {
                                type_ref: crate::TypeRef::Concrete(crate::TypeId::INT),
                                ..
                            }
                        ))
                {
                    return None;
                }
                let mut other = Step::decode(at, pc, &op, width, super::Vocabulary::Views)?;
                if indexed && matches!(op, I::GetE { arr, .. } if arr == binding) {
                    // Only the exact, never-rebound owner is admissible.
                    // Preserve the index read (including a loan alias), the
                    // destination kill and all actual GetE bounds checks.
                    other.reads[0] = None;
                    reads_ints = true;
                }
                // A reference to an unrelated value may outlive it.
                if let Some(reg) = other.borrow.or(other.receiver) {
                    addressed |= bit(reg);
                }
                (other, None)
            };
            if step.writes.is_some_and(|d| fixed & bit(d) != 0) {
                return None;
            }
            // A handler may clean up the list, but may never rejoin a grow.
            if step.handler {
                let mut handler = step.target.take()?;
                let mut remaining = 16usize;
                loop {
                    remaining = remaining.checked_sub(1)?;
                    match decode_instruction(wire, &mut handler).ok()? {
                        I::DropTyped { .. } => {}
                        I::RethrowException => break,
                        _ => return None,
                    }
                }
            }
            nodes.push(Node {
                step,
                borrow,
                copy: matches!(op, I::Mov { .. }),
            });
        }
        if sites.is_empty() || nodes.is_empty() {
            return None;
        }
        let mut marks = List::new();
        marks.resize(nodes.len(), 0u64);
        marks[0] = fixed;
        let mut work = List::new();
        work.push(0usize);
        let mut budget = 2048usize;
        while let Some(i) = work.pop() {
            budget = budget.checked_sub(1)?;
            let Node { step, borrow, copy } = &nodes[i];
            let mut mask = marks[i];
            let reads = step.reads.iter().flatten().any(|reg| mask & bit(*reg) != 0)
                || step.args.is_some_and(|a| {
                    (0..a.count).any(|k| mask & bit(Reg(a.start.0 + u16::from(k))) != 0)
                });
            if reads && !copy && step.fallthrough {
                return None;
            }
            if let Some(r) = borrow {
                mask |= bit(*r);
            }
            if mask & addressed != 0 {
                return None;
            }
            if let Some(r) = step.writes {
                mask &= !bit(r);
                if reads {
                    mask |= bit(r);
                }
            }
            if mask & addressed != 0 {
                return None;
            }
            let jump = match step.target {
                Some(target) => Some(
                    nodes
                        .as_slice()
                        .binary_search_by_key(&target, |n| n.step.pc)
                        .ok()?,
                ),
                None => None,
            };
            for j in [jump, step.fallthrough.then_some(i + 1)]
                .into_iter()
                .flatten()
            {
                let slot = marks.get_mut(j)?;
                if mask & !*slot != 0 {
                    *slot |= mask;
                    work.push(j);
                }
            }
        }
        Some((
            Self {
                binding,
                sites,
                protected: 0,
                reads_ints,
            },
            nodes,
        ))
    }
}

// A local builder need not start the function or be returned. Prove
// confinement only until the last possible append. It is legitimate to
// read or export the final list later. Its live buffer stays allocated.
impl AppendPlan {
    pub(in crate::interpreter) fn local(
        m: &VbcModule,
        f: &Function,
        root: Reg,
        after: u32,
    ) -> Maybe<Self> {
        if !f.params.is_empty() || f.register_count > 64 || f.bytecode_length > 4096 {
            return None;
        }
        let body = super::Body::read_with(m, f, super::Vocabulary::Append, None)?;
        let steps = &body.steps;
        let start = body.index(after as usize)?;
        let new = start.checked_sub(1)?;
        let op = |i: usize| {
            let mut at = steps.get(i)?.pc;
            decode_instruction(body.wire, &mut at).ok()
        };
        if new == 0 || !matches!(op(new)?, I::NewList { dst, .. } if dst == root) {
            return None;
        }
        let I::Mov { dst: binding, src } = op(start)? else {
            return None;
        };
        if src != root || binding == root {
            return None;
        }
        let fixed = bit(root) | bit(binding);
        let mut protected = fixed;
        let mut borrowed = 0;
        let mut sites = List::new();
        let mut incoming = List::from(vec![false; steps.len()]);
        let mut parents = List::from(vec![List::new(); steps.len()]);
        for (i, s) in steps.iter().enumerate() {
            if let Some(t) = s.target {
                incoming[t] = true;
                parents[t].push(i);
            }
            if s.fallthrough {
                parents[i + 1].push(i);
            }
        }
        if incoming[start] {
            return None;
        }
        let mut calls = List::from(vec![false; steps.len()]);
        let mut pending = List::new();
        for (i, s) in steps.iter().enumerate() {
            let instr = op(i)?;
            if matches!(instr, I::SetCallWitness { .. })
                && (!steps.get(i + 1)?.plain_method || incoming[i + 1])
            {
                return None;
            }
            if let I::RefLocal { src, dst } = instr
                && src == binding
            {
                let mut j = i + 1;
                if matches!(op(j)?, I::SetCallWitness { .. }) {
                    j += 1;
                }
                let I::CallM {
                    receiver,
                    method_id,
                    args,
                    ..
                } = op(j)?
                else {
                    return None;
                };
                if receiver != dst
                    || fixed & bit(dst) != 0
                    || args.start == dst
                    || incoming[i + 1]
                    || incoming[j]
                    || sites.len() == 16
                    || !crate::intrinsics::registry::appends_owned_element(
                        verum_common::well_known_types::WellKnownType::List,
                        m.get_string(crate::types::StringId(method_id))?
                            .rsplit('.')
                            .next()?,
                        usize::from(args.count),
                    )
                {
                    return None;
                }
                protected |= bit(dst);
                sites.push((steps[i + 1].pc as u32, steps.get(j + 1)?.pc as u32));
                calls[j] = true;
                pending.push(j);
            } else if let Some(r) = s.borrow {
                borrowed |= bit(r);
            }
        }
        if sites.is_empty() || borrowed & protected != 0 {
            return None;
        }

        // Reverse reachability includes exceptional targets. No entry to
        // a paired call may bypass the constructor and initializing move.
        let mut region = List::from(vec![false; steps.len()]);
        while let Some(i) = pending.pop() {
            if i == new || std::mem::replace(&mut region[i], true) {
                continue;
            }
            if i == 0 {
                return None;
            }
            pending.extend(parents[i].iter().copied());
        }
        if !region[start]
            || steps
                .iter()
                .any(|s| s.handler && s.target.is_some_and(|t| region[t]))
        {
            return None;
        }
        // The reverse walk stopped at NewList. Check its predecessors
        // separately: a loop through the constructor (possibly via the
        // prologue) could bring an earlier binding or loan back into the
        // entry. A handler can transfer control from anywhere in its scope.
        let mut prefix = List::from(vec![false; steps.len()]);
        pending.push(new);
        while let Some(i) = pending.pop() {
            if std::mem::replace(&mut prefix[i], true) {
                continue;
            }
            for &parent in &parents[i] {
                let s = &steps[parent];
                if parent == new
                    || s.handler && s.target == Some(i)
                    || s.borrow.is_some_and(|src| protected & bit(src) != 0)
                {
                    return None;
                }
                pending.push(parent);
            }
        }
        let mut marks = List::from(vec![0u64; steps.len()]);
        marks[start] = fixed;
        pending.push(start);
        let mut budget = 2048usize;
        while let Some(i) = pending.pop() {
            budget = budget.checked_sub(1)?;
            let s = &steps[i];
            let mut mask = marks[i];
            let pair = s.borrow == Some(binding);
            if s.writes.is_some_and(|r| i != start && bit(r) & fixed != 0)
                || i != start
                    && !pair
                    && !calls[i]
                    && s.reads.iter().flatten().any(|r| mask & bit(*r) != 0)
                || s.args.is_some_and(|args| {
                    (0..args.count).any(|a| mask & bit(Reg(args.start.0 + u16::from(a))) != 0)
                })
                || s.receiver.is_some() && !s.plain_method
            {
                return None;
            }
            // Direct and method calls require an additional runtime check
            // of the selected operands, including empty argument ranges.
            match op(i)? {
                I::Nop
                | I::LoadSmallI { .. }
                | I::LoadI { .. }
                | I::LoadK { .. }
                | I::LoadUnit { .. }
                | I::LoadFalse { .. }
                | I::LoadTrue { .. }
                | I::BinaryI { .. }
                | I::CmpI { .. }
                | I::CmpG { .. }
                | I::Not { .. }
                | I::Jmp { .. }
                | I::JmpIf { .. }
                | I::JmpNot { .. }
                | I::TryBegin { .. }
                | I::TryEnd
                | I::DropTyped { .. }
                | I::Ref { .. }
                | I::RefLocal { .. }
                | I::ChkRef { .. }
                | I::Deref { .. }
                | I::Len { .. }
                | I::GetE { .. }
                | I::Mov { .. }
                | I::CloneTyped { .. }
                | I::Concat { .. }
                | I::TextExtended { .. }
                | I::SetCallWitness { .. }
                | I::Call { .. }
                | I::CallM { .. } => {}
                _ => return None,
            }
            if let Some(r) = s.writes
                && i != start
            {
                if pair {
                    mask |= bit(r);
                } else {
                    mask &= !bit(r);
                }
            }
            for j in [s.target, s.fallthrough.then_some(i + 1)]
                .into_iter()
                .flatten()
            {
                if region[j] && mask & !marks[j] != 0 {
                    marks[j] |= mask;
                    pending.push(j);
                }
            }
        }
        Some(Self {
            binding,
            sites,
            protected,
            reads_ints: false,
        })
    }
}
