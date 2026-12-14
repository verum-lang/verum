//! Carry a fresh typed copy from one selected call to its actual reads.
//! Every read is conditional on the final emitted call and, where present,
//! a raw projection of the exact constructor field. A mismatch at a join
//! invalidates the entire proof, including aliases that a drop could consume.
use super::{Edges, InstructionFlow};
use crate::llvm::{
    Result,
    array_storage::{
        ContainerInputs, SelectedContainer, byte_copies::ByteCopy, operands::Operands,
    },
};
use verum_common::{List, Map, Maybe, Set};
use verum_vbc::instruction::{Instruction as I, MemSubOpcode, Reg};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(in crate::llvm) struct Read {
    pub call: usize,
    pub dst: Reg,
    pub copy: ByteCopy,
    pub projection: Maybe<(usize, Reg)>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Carrier {
    Shell,
    Packed,
}

#[derive(Clone, PartialEq, Eq)]
struct State {
    read: Read,
    aliases: Map<Reg, Carrier>,
}

/// For a fallthrough payload read, the tag test must own both the branch
/// operand and the unique path into the projection. In particular a second
/// jump directly to the projection invalidates the proof at that use.
fn guarded_field(body: &[I], incoming: &[u8], pc: usize, shell: Reg, tag: u32) -> bool {
    if pc < 2 || incoming[pc - 1] != 1 || incoming[pc] != 1 {
        return false;
    }
    matches!((&body[pc - 2], &body[pc - 1]),
        (I::IsVar { value, dst, tag: tested }, I::JmpNot { cond, .. })
            if *value == shell && *tested == tag && dst == cond)
}

impl State {
    fn new(call: usize, dst: Reg, copy: ByteCopy) -> Self {
        let mut aliases = Map::new();
        aliases.insert(
            dst,
            if copy.variant.is_some() {
                Carrier::Shell
            } else {
                Carrier::Packed
            },
        );
        Self {
            read: Read {
                call,
                dst,
                copy,
                projection: None,
            },
            aliases,
        }
    }

    fn step(&mut self, pc: usize, body: &[I], incoming: &[u8]) -> Maybe<()> {
        let op = &body[pc];
        let tracked = |reg: &Reg| self.aliases.contains_key(reg);
        let mut issued = None;
        let dst = match op {
            I::Mov { dst, src } => {
                issued = self.aliases.get(src).copied();
                *dst
            }
            I::IsVar { dst, value, tag }
                if self.aliases.get(value) == Some(&Carrier::Shell)
                    && self.read.copy.variant?.1 == *tag =>
            {
                *dst
            }
            I::GetVariantData {
                dst,
                variant,
                field: 0,
            } if self.aliases.get(variant) == Some(&Carrier::Shell)
                && self.read.projection.is_none()
                && !tracked(dst) =>
            {
                if self.read.copy.guarded
                    && !guarded_field(body, incoming, pc, *variant, self.read.copy.variant?.1)
                {
                    return None;
                }
                self.read.projection = Some((pc, *dst));
                issued = Some(Carrier::Packed);
                *dst
            }
            I::LoadI { dst, .. }
            | I::LoadSmallI { dst, .. }
            | I::LoadTrue { dst }
            | I::LoadFalse { dst }
            | I::LoadUnit { dst } => *dst,
            I::CmpI { dst, a, b, .. } if !tracked(a) && !tracked(b) => *dst,
            I::GetE { dst, arr, idx }
                if self.aliases.get(arr) == Some(&Carrier::Packed) && !tracked(idx) =>
            {
                *dst
            }
            I::DropTyped { src, type_ref }
                if !tracked(src) && verum_vbc::drop_plan::has_trivial_cleanup(type_ref) =>
            {
                return Some(());
            }
            I::JmpIf { cond, .. } | I::JmpNot { cond, .. } | I::Assert { cond, .. }
                if !tracked(cond) =>
            {
                return Some(());
            }
            I::Jmp { .. } | I::Nop => return Some(()),
            I::MemExtended { sub_op, .. } if *sub_op == MemSubOpcode::ByteArrayStore.to_byte() => {
                // A store through the original allocation is precisely
                // why the result must have a separate owning allocation.
                let roles = Operands::decode(op)?;
                if tracked(&roles.packed_base?) || roles.escapes.iter().any(tracked) {
                    return None;
                }
                return Some(());
            }
            _ => return None,
        };
        self.aliases.remove(&dst);
        if let Some(role) = issued {
            self.aliases.insert(dst, role);
        }
        (!self.aliases.is_empty() && self.aliases.len() <= 32).then_some(())
    }
}

impl InstructionFlow {
    pub(in crate::llvm) fn copied_byte_inputs(
        &self,
        body: &[I],
        selected: impl Fn(u32, u8) -> Maybe<SelectedContainer>,
    ) -> Result<Maybe<(ContainerInputs, Set<Read>)>> {
        if body.len() > 4096 || !body.iter().any(|op| matches!(op, I::GetE { .. })) {
            return Ok(None);
        }
        let mut copies = Map::new();
        for (pc, op) in body.iter().enumerate() {
            if let I::Call { dst, func_id, args } = op
                && let Some(SelectedContainer::ByteCopy(copy)) = selected(*func_id, args.count)
            {
                if args.count != 1 || copies.len() >= 32 {
                    return Ok(None);
                }
                copies.insert(pc, (*dst, copy));
            }
        }
        if copies.is_empty() {
            return Ok(None);
        }
        let mut incoming = List::new();
        if copies.values().any(|(_, copy)| copy.guarded) {
            incoming = List::from_elem(0u8, body.len() + 1);
            for (pc, op) in body.iter().enumerate() {
                Edges::of(op).successors(pc, body.len(), |next| {
                    incoming[next] = incoming[next].saturating_add(1);
                })?;
            }
        }
        let mut proven = true;
        let mut inputs = ContainerInputs::new();
        let mut reads = Set::new();
        self.propagate(
            body,
            None::<State>,
            &None,
            |block, state| {
                for pc in block {
                    let op = &body[pc];
                    if let Some(&(dst, copy)) = copies.get(&pc) {
                        *state = Some(State::new(pc, dst, copy));
                        continue;
                    }
                    let access = matches!(op, I::GetE { .. } | I::SetE { .. } | I::Len { .. });
                    if let Some(active) = state.as_mut()
                        && active.step(pc, body, &incoming).is_some()
                    {
                        if let I::GetE { arr, .. } = op {
                            inputs.insert(pc, (*arr, Some(active.read.copy.fact())));
                            reads.insert(active.read);
                        }
                    } else {
                        if access {
                            proven = false;
                        }
                        *state = None;
                    }
                }
            },
            |prior, next| {
                if prior.is_some() && prior != next {
                    *prior = None;
                    return true;
                }
                false
            },
        )?;
        Ok((proven && !reads.is_empty()).then_some((inputs, reads)))
    }
}
