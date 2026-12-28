//! Carry a fresh typed copy from one selected call to its actual reads.
//! Every read is conditional on the final emitted call and, where present,
//! a raw projection of the exact constructor field. A mismatch at a join
//! invalidates the entire proof, including aliases that a drop could consume.
use super::{Edges, InstructionFlow};
use crate::llvm::{
    Result,
    array_storage::{
        ContainerInputs, SelectedContainer,
        byte_copies::ByteCopy,
        operands::{Assignment, Operands},
    },
};
use verum_common::{List, Map, Maybe, Set};
use verum_vbc::{
    VbcModule,
    drop_plan::{self, DropPlan},
    instruction::{Instruction as I, MemSubOpcode, Reg},
    types::{TypeKind, TypeRef},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(in crate::llvm) struct Read {
    pub call: usize,
    pub dst: Reg,
    pub copy: ByteCopy,
    pub projection: Maybe<(usize, Reg)>,
}

/// Copies still require proof about their selected native call and payload.
/// Each reused input register additionally needs one physical slot check,
/// covering *all* uses of its address in the final caller, across every path.
pub(in crate::llvm) struct CopyInputs {
    pub inputs: ContainerInputs,
    pub reads: Set<Read>,
    pub call_slots: Set<(usize, Reg)>,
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

    fn step(&mut self, pc: usize, body: &[I], incoming: &[u8], slots: &mut Slots<'_>) -> Maybe<()> {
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
                if !tracked(src) && drop_plan::has_trivial_cleanup(type_ref) =>
            {
                return Some(());
            }
            I::JmpIf { cond, .. } | I::JmpNot { cond, .. } | I::Assert { cond, .. }
                if !tracked(cond) =>
            {
                return Some(());
            }
            // propagate drops the state on the exceptional edge. A normal
            // loop over a local iterator can still read the same fresh copy.
            I::Jmp { .. } | I::Nop | I::TryBegin { .. } | I::TryEnd => return Some(()),
            I::MemExtended { sub_op, .. }
                if *sub_op != MemSubOpcode::ByteArrayStore.to_byte()
                    && *sub_op != MemSubOpcode::ByteArrayLoad.to_byte() =>
            {
                return None;
            }
            I::MemExtended { .. }
            | I::BinaryI { .. }
            | I::New { .. }
            | I::SetF { .. }
            | I::IterNew { .. }
            | I::IterNext { .. }
            | I::BindMethodReceiver { .. }
            | I::Call { .. }
            | I::CallM { .. }
            | I::GetVariantData { .. }
            | I::IsVar { .. }
            | I::DropRef { .. }
            | I::DropTyped { .. } => {
                // A local comparison or loop may touch the original array,
                // but must never expose the copy, its shell or an alias. In
                // particular, a slot addressed earlier is not private.
                let roles = Operands::decode(op)?;
                if roles.packed_base.as_ref().is_some_and(tracked)
                    || roles.escapes.iter().any(tracked)
                    || self.aliases.keys().any(|r| slots.exposed.contains(r))
                {
                    return None;
                }
                // Normal loop exit can release an independent iterator before
                // another read of the copy. Check the source against the full
                // alias set above, then prove cleanup touches only its shell.
                if let I::DropTyped { type_ref, .. } = op {
                    slots.record_shell_only(type_ref)?;
                }
                // The obligation set is monotone across all reachable
                // paths. Rebinding a register cannot revoke an address.
                for reg in self.aliases.keys() {
                    if let Some(&site) = slots.call_inputs.get(reg) {
                        slots.required.insert((site, *reg));
                    }
                }
                match roles.assignment {
                    Assignment::None => return Some(()),
                    Assignment::Overwrite(dst) if !tracked(&dst) => dst,
                    Assignment::OverwritePair(a, b) if !tracked(&a) && !tracked(&b) => {
                        return Some(());
                    }
                    Assignment::OverwriteRange(range) if !range.iter().any(|dst| tracked(&dst)) => {
                        return Some(());
                    }
                    _ => return None,
                }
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

#[derive(Default)]
struct Slots<'module> {
    module: Maybe<&'module VbcModule>,
    call_inputs: Map<Reg, usize>,
    required: Set<(usize, Reg)>,
    exposed: Set<Reg>,
}

impl<'module> Slots<'module> {
    // Match the same declaration-owned cleanup as native DropTyped. A
    // structural record with ignored fields releases only its own object.
    // No cleanup glue, field traversal, or inferred layout is admissible.
    fn record_shell_only(&self, ty: &TypeRef) -> Maybe<()> {
        let module = self.module?;
        let owner = ty.base_type_id()?;
        let declaration = module.get_type(owner)?;
        if declaration.id != owner || declaration.kind != TypeKind::Record {
            return None;
        }
        let DropPlan::Record { owner: actual, fields, .. } = drop_plan::build(module, ty).ok()? else {
            return None;
        };
        (actual == owner && fields.iter().all(|field| matches!(field, DropPlan::Ignore)))
            .then_some(())
    }

    fn of(flow: &InstructionFlow, body: &[I], module: Maybe<&'module VbcModule>) -> Maybe<Self> {
        let mut slots = Self { module, ..Self::default() };
        for (pc, op) in body.iter().enumerate() {
            // The emitter skips unreachable instructions. They cannot
            // provide an anchor for a later use of the same register.
            if !*flow.reachable.get(pc)? {
                continue;
            }
            if let I::Call { args, .. } = op {
                // A direct argument, like a method receiver, may pass
                // only its value. Require the emitted alloca proof. A
                // call consuming the live alias still fails in step().
                args.start.0.checked_add(u16::from(args.count.saturating_sub(1)))?;
                for reg in args.iter() {
                    slots.call_inputs.entry(reg).or_insert(pc);
                }
            } else if let I::CallM { receiver, args, .. } = op {
                slots.call_inputs.entry(*receiver).or_insert(pc);
                // A receiver also appearing in the argument range is exposed.
                args.start
                    .0
                    .checked_add(u16::from(args.count.saturating_sub(1)))?;
                slots.exposed.extend(args.iter());
            } else if let Some(roles) = Operands::decode(op)
                && roles.takes_places
            {
                slots.exposed.extend(roles.escapes);
            }
        }
        Some(slots)
    }
}

impl InstructionFlow {
    pub(in crate::llvm) fn copied_byte_inputs(
        &self,
        body: &[I],
        module: Maybe<&VbcModule>,
        selected: impl Fn(u32, u8) -> Maybe<SelectedContainer>,
    ) -> Result<Maybe<CopyInputs>> {
        if body.len() > 4096 || !body.iter().any(|op| matches!(op, I::GetE { .. })) {
            return Ok(None);
        }
        let mut copies = Map::new();
        for (pc, op) in body.iter().enumerate() {
            if let I::Call { dst, func_id, args } = op
                && let Some(SelectedContainer::ByteCopy(copy)) = selected(*func_id, args.count)
            {
                if args.count != u8::from(copy.borrowed()) || copies.len() >= 32 {
                    return Ok(None);
                }
                copies.insert(pc, (*dst, copy));
            }
        }
        if copies.is_empty() {
            return Ok(None);
        }
        let Some(mut slots) = Slots::of(self, body, module) else {
            return Ok(None);
        };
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
                        && active.step(pc, body, &incoming, &mut slots).is_some()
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
        Ok((proven && !reads.is_empty()).then_some(CopyInputs {
            inputs,
            reads,
            call_slots: slots.required,
        }))
    }
}
