//! Prove exclusive construction of a freshly allocated List. A slot
//! address may only enter the immediately following append. The dynamic
//! guard must still witness the real built-in on each such visit.
use super::{Function, I, List, Maybe, Reg, Step, VbcModule, decode_instruction};

pub(in crate::interpreter) struct AppendPlan {
    pub binding: Reg,
    pub sites: List<(u32, u32)>,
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
        Self::graph(m, f, root, after).map(|(plan, _)| plan)
    }

    // Also used by descriptor retirement. Reuse the *same* branch boundaries,
    // paired appends, closed-operand checks and rethrow-only handlers.
    pub(super) fn graph(
        m: &VbcModule,
        f: &Function,
        root: Reg,
        after: u32,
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
        if !matches!(decode_instruction(wire,&mut pc).ok()?,I::NewList{dst,..} if dst==root)
            || pc != after as usize
        {
            return None;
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
                step.reads = [None; 3]; // Receiver is freshly defined. Explicit args remain live.
                sites.push((from as u32, pc as u32));
                (step, Some(dst))
            } else {
                if !closed_operands(m, &op) {
                    return None;
                }
                let other = Step::decode(at, pc, &op, width, super::Vocabulary::Views)?;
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
        Some((Self { binding, sites }, nodes))
    }
}
