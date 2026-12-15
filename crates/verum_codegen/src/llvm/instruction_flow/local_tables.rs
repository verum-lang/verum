//! Disjointness of local packed tables from generic container operations.
//! This proof never assigns a type to another operand, or authorizes a
//! generic read through the table itself.
use super::InstructionFlow;
use crate::llvm::{Result, array_storage::operands::{Assignment, Operands}};
use verum_common::{Map, Maybe, Set};
use verum_vbc::{
    array_storage::{ArrayResultFact, ArrayResultFacts, PackedElement},
    encoding::{PackedArrayLayout, PackedArrayOperands},
    instruction::{Instruction as I, MemSubOpcode as M, Reg},
    types::TypeRef,
};

fn memory(op: &I, kind: M) -> Maybe<PackedArrayOperands> {
    let I::MemExtended { sub_op, operands } = op else {
        return None;
    };
    if *sub_op != kind.to_byte() {
        return None;
    }
    PackedArrayLayout::for_subopcode(*sub_op)?
        .decode(operands, &mut 0)
        .ok()
}

/// A private table may be read or updated only at these typed accesses.
/// Guards are committed together with ownership after the CFG converges.
#[derive(Default)]
pub(in crate::llvm) struct PrivateTables {
    pub(in crate::llvm) allocations: Set<Reg>,
    pub(in crate::llvm) bounds: Map<usize, (Reg, u64)>,
}

struct Table {
    site: usize,
    moved: usize,
    temp: Reg,
    owner: Reg,
    inputs: [Reg; 2],
    width: u8,
    length: u64,
}

impl Table {
    // Return the index, the other operand (load destination or stored
    // value), and the physical format. Neither operand may alias the table.
    fn access(&self, op: &I) -> Maybe<(Reg, Reg, u8)> {
        if let Some(load) = memory(op, M::TypedArrayLoad) {
            let [dst, base, index] = load.regs;
            return (base == self.owner).then_some((index, dst, load.format));
        }
        let store = memory(op, M::TypedArrayStore)?;
        let [base, index, value] = store.regs;
        (base == self.owner).then_some((index, value, store.format))
    }

    // The allocation, literal stores and handoff must be in a single basic
    // block. Disallow branches into the middle of an initializer.
    fn initializer(
        body: &[I],
        flow: &InstructionFlow,
        site: usize,
        params: usize,
        kind: M,
    ) -> Maybe<Self> {
        let alloc = memory(&body[site], kind)?;
        let [temp, size, fill] = alloc.regs;
        if (kind == M::NewTypedArray && !matches!(alloc.format, 2 | 4 | 8))
            || temp == size || temp == fill || size == fill {
            return None;
        }
        // Only the extent controls allocation geometry. The scalar seed may be
        // a parameter or a computed value. Its producer need not be adjacent
        // to the allocation, and its value cannot certify a literal index.
        let block = flow.starts.partition_point(|&pc| pc <= site).checked_sub(1)?;
        let mut facts = ArrayResultFacts::default();
        let size_input = Set::from_iter([size]);
        let mut defined = usize::from(fill.0) < params;
        for op in &body[flow.starts[block]..site] {
            let prior = facts.get(size);
            let known = facts.observe(op);
            let Some(roles) = Operands::decode(op) else {
                defined = false;
                continue;
            };
            // A call can produce the seed without touching the count.
            // Restore only this register's integer fact. The whole-CFG
            // check below separately excludes address-taken input slots.
            if !known && let Some(value @ ArrayResultFact::Integer(_)) = prior
                && roles.preserves_slice_parameters(&size_input)
            {
                facts.record_selected_result(size, value);
            }
            match roles.assignment {
                Assignment::Overwrite(dst) | Assignment::Move(dst, _) if dst == fill => {
                    defined = !matches!(op, I::LoadUnit { .. } | I::LoadNil { .. });
                }
                Assignment::OverwriteRange(range) if range.iter().any(|reg| reg == fill) => defined = false,
                Assignment::OverwritePair(a, b) if a == fill || b == fill => defined = false,
                Assignment::Allocate(dst) if dst == fill => defined = false,
                _ if matches!(op, I::DropTyped { src, .. } | I::DropRef { src } if *src == fill) => defined = false,
                _ => {}
            }
        }
        let ArrayResultFact::Integer(value) = facts.get(size)? else {
            return None;
        };
        if !defined || value <= 0 {
            return None;
        }
        let length = value as u64;
        value.checked_mul(i64::from(alloc.format))?;
        let mut literals = Map::from_iter([(size, value)]);
        if let Some(ArrayResultFact::Integer(seed)) = facts.get(fill) {
            literals.insert(fill, seed);
        }
        let mut pc = site + 1;
        loop {
            if flow.starts.binary_search(&pc).is_ok() {
                return None;
            }
            match body.get(pc)? {
                I::LoadI { dst, value } if *dst != temp => {
                    literals.insert(*dst, *value);
                }
                I::Mov { dst, src }
                    if *src == temp && *dst != temp && usize::from(dst.0.min(temp.0)) >= params =>
                {
                    let owner = *dst;
                    if owner == size
                        || owner == fill
                        || body[site + 1..pc].iter().any(|op| match op {
                            I::LoadI { dst, .. } => *dst == owner,
                            _ => memory(op, M::TypedArrayStore)
                                .is_none_or(|m| m.regs.contains(&owner)),
                        })
                    {
                        return None;
                    }
                    return Some(Self {
                        site,
                        moved: pc,
                        temp,
                        owner,
                        inputs: [size, fill],
                        width: alloc.format,
                        length,
                    });
                }
                op => {
                    let store = memory(op, M::TypedArrayStore)?;
                    let index = u64::try_from(*literals.get(&store.regs[1])?).ok()?;
                    if index >= length
                        || !literals.contains_key(&store.regs[2])
                        || store.regs[0] != temp
                        || store.regs[1..].contains(&temp)
                        || store.format != alloc.format
                    {
                        return None;
                    }
                }
            }
            pc += 1;
        }
    }
}

// The shared operand decoder records aliases and escapes, but some read-only
// uses are irrelevant to that decoder. They matter to a disjointness proof.
fn independent(op: &I, protected: &Set<Reg>, private: &Set<Reg>) -> bool {
    let absent = |r: &Reg| !protected.contains(r);
    match op {
        I::AsVar { dst, value, .. } => return absent(dst) && absent(value),
        I::Ret { value } => return absent(value),
        I::JmpIf { cond, .. } | I::JmpNot { cond, .. } => return absent(cond),
        I::JmpCmp { a, b, .. } => return absent(a) && absent(b),
        I::Len { arr, .. } | I::GetE { arr, .. } | I::SetE { arr, .. } if !absent(arr) => {
            return false;
        }
        I::TryEnd | I::RethrowException => return true,
        I::BindMethodReceiver { .. }
        | I::BindProtocolReceiver { .. }
        | I::CbgrExtended { .. }
        | I::LocalStorage { .. }
        | I::AsyncYield
        | I::Panic { .. } => return false,
        I::MemExtended { sub_op, .. } if PackedArrayLayout::for_subopcode(*sub_op).is_none() => {
            return false;
        }
        _ => {}
    }
    Operands::decode(op).is_some_and(|roles| {
        roles.preserves_slice_parameters(protected)
            && !(roles.takes_places && roles.escapes.iter().any(|r| private.contains(r)))
    })
}

impl InstructionFlow {
    pub(in crate::llvm) fn private_typed_tables(
        &self,
        body: &[I],
        params: usize,
    ) -> Result<PrivateTables> {
        const BEFORE: u8 = 1;
        const UNIT: u8 = 2;
        const OWNED: u8 = 4;
        const DROPPED: u8 = 8;
        const CLEANUP: u8 = 16;
        // A handler installed after the handoff sees a live owner. Its
        // normal path may not unwind back to the handler once it drops it.
        const GUARDED: u8 = 32;
        const RETIRING: u8 = 64;
        const LIVE: u8 = OWNED | GUARDED | CLEANUP | RETIRING;

        let mut allowed = PrivateTables::default();
        if body.len() > 4096 || body.is_empty() {
            return Ok(allowed);
        }
        let mut unique = Set::new();
        let mut handlers = 0;
        for op in body {
            if matches!(op, I::TryBegin { .. }) {
                handlers += 1;
            }
            if let I::MemExtended { sub_op, .. } = op
                && *sub_op == M::NewTypedArray.to_byte()
            {
                let Some(alloc) = memory(op, M::NewTypedArray) else {
                    return Ok(allowed);
                };
                if unique.len() >= 16 || !unique.insert(alloc.regs[0]) {
                    return Ok(allowed);
                }
            }
        }
        if unique.is_empty() {
            return Ok(allowed);
        }
        let cleanup = super::unwind_cleanup_ranges(body);
        for pc in 0..body.len() {
            if !self.reachable[pc] {
                continue;
            }
            let Some(t) = Table::initializer(body, self, pc, params, M::NewTypedArray) else {
                continue;
            };
            let reserved = Set::from_iter([t.owner]);
            let both = Set::from_iter([t.owner, t.temp]);
            let setup = Set::from_iter([t.temp, t.inputs[0], t.inputs[1]]);
            let mut valid = true;
            let mut indices = Map::new();
            self.propagate(
                body,
                BEFORE,
                &CLEANUP,
                |block, state| {
                    for i in block {
                        if !valid {
                            return;
                        }
                        let op = &body[i];
                        // A final fallthrough cannot retire a live allocation.
                        if i + 1 == body.len() && *state & LIVE != 0 {
                            valid = false;
                            return;
                        }
                        // Only non-throwing scalar drops may precede the
                        // matching TryEnd. A second drop, branch or call in
                        // this window could re-enter the same cleanup.
                        if *state & RETIRING != 0 {
                            valid = *state == RETIRING
                                && match op {
                                    I::TryEnd => {
                                        *state = DROPPED;
                                        true
                                    }
                                    I::DropTyped {
                                        src,
                                        type_ref: TypeRef::Concrete(id),
                                    } => id.is_numeric() && !both.contains(src),
                                    _ => false,
                                };
                            continue;
                        }
                        if i == t.site {
                            valid = *state == BEFORE || *state == UNIT;
                            *state = OWNED;
                            continue;
                        }
                        if (t.site + 1..=t.moved).contains(&i) {
                            continue;
                        }
                        if *state & LIVE != 0
                            && matches!(op, I::Ret { .. } | I::RetV | I::RethrowException)
                        {
                            valid = false;
                            return;
                        }
                        valid = match op {
                            I::LoadUnit { dst } if *dst == t.owner && *state == BEFORE => {
                                *state = UNIT;
                                true
                            }
                            I::TryBegin { handler_offset } => {
                                // The exceptional edge is checked separately
                                // from CLEANUP, including release type and size.
                                // Never merge a live and uninitialized owner or
                                // infer the active handler for nested scopes.
                                i.checked_add_signed(*handler_offset as isize).is_some_and(
                                    |target| target != i + 1 && cleanup.contains_key(&target),
                                ) && match *state {
                                    UNIT => true,
                                    OWNED if handlers == 1 => {
                                        *state = GUARDED;
                                        true
                                    }
                                    _ => false,
                                }
                            }
                            I::TryEnd if *state & GUARDED != 0 => false,
                            I::DropTyped {
                                src,
                                type_ref: TypeRef::Array { element, length },
                            } if *src == t.owner => {
                                let live = matches!(*state, OWNED | GUARDED | CLEANUP);
                                *state = if *state == GUARDED { RETIRING } else { DROPPED };
                                live && *length == t.length
                                    && PackedElement::for_element(element)
                                        == Some(PackedElement {
                                            width: usize::from(t.width),
                                            float: false,
                                        })
                            }
                            _ if let Some((index, other, format)) = t.access(op) => {
                                indices.insert(i, index);
                                matches!(*state, OWNED | GUARDED)
                                    && format == t.width
                                    && !both.contains(&index)
                                    && !both.contains(&other)
                            }
                            _ => {
                                let before = *state & !(BEFORE | UNIT) == 0;
                                if before {
                                    independent(op, &reserved, &setup)
                                } else {
                                    independent(op, &both, &both)
                                }
                            }
                        };
                    }
                },
                |prior, next| {
                    let old = *prior;
                    *prior |= *next;
                    old != *prior
                },
            )?;
            if valid && !indices.is_empty() {
                allowed.allocations.insert(t.temp);
                for (pc, index) in indices {
                    allowed.bounds.insert(pc, (index, t.length));
                }
            }
        }
        Ok(allowed)
    }
}

// A selected packed result can coexist with reads from unrelated containers.
// The return proof identifies its layout but does not justify those reads.
// Follow the allocation through its private owner to the outgoing word. No
// input, call or sibling table inherits a layout from this proof.
impl InstructionFlow {
    pub(in crate::llvm) fn private_byte_output(
        &self,
        body: &[I],
        params: usize,
        length: u64,
    ) -> Result<Maybe<(Reg, Map<usize, (Reg, u64)>)>> {
        const BEFORE: u8 = 1;
        const UNIT: u8 = 2;
        const WRITING: u8 = 4;
        const OUTGOING: u8 = 8;
        const CLEANUP: u8 = 16;
        const RELEASED: u8 = 32;

        if body.is_empty() || body.len() > 4096 || self.reachable[body.len()] {
            return Ok(None);
        }
        let mut allocation = None;
        let mut result = None;
        for (pc, op) in body.iter().enumerate() {
            match op {
                I::MemExtended { sub_op, .. } if *sub_op == M::NewByteArray.to_byte() => {
                    if allocation.replace(pc).is_some() {
                        return Ok(None);
                    }
                }
                I::Ret { value } if self.reachable[pc] => {
                    if result.replace(*value).is_some() {
                        return Ok(None);
                    }
                }
                _ => {}
            }
        }
        let (Some(site), Some(output)) = (allocation, result) else {
            return Ok(None);
        };
        let Some(t) = Table::initializer(body, self, site, params, M::NewByteArray) else {
            return Ok(None);
        };
        if t.length != length
            || t.moved != site + 1
            || usize::from(output.0) < params
            || [t.temp, t.owner].contains(&output)
        {
            return Ok(None);
        }
        let owner = Set::from_iter([t.owner]);
        let writing = Set::from_iter([t.temp, t.owner]);
        let leaving = Set::from_iter([t.temp, t.owner, output]);
        let setup = Set::from_iter([t.temp, t.owner, output, t.inputs[0], t.inputs[1]]);
        let cleanup = super::unwind_cleanup_ranges(body);
        let releases_owner: Set<_> = cleanup
            .iter()
            .filter_map(|(&start, &end)| {
                body[start..end]
                    .iter()
                    .any(|op| matches!(op, I::DropTyped { src, .. } if *src == t.owner))
                    .then_some(start)
            })
            .collect();
        let mut valid = true;
        let mut bounds = Map::new();
        self.propagate(
            body,
            BEFORE,
            &CLEANUP,
            |block, state| {
                for pc in block {
                    if !valid || state.count_ones() != 1 {
                        valid = false;
                        return;
                    }
                    let op = &body[pc];
                    if pc == site {
                        valid = matches!(*state, BEFORE | UNIT);
                        *state = WRITING;
                        continue;
                    }
                    if pc == t.moved {
                        // initializer proved one basic block and the exact move.
                        continue;
                    }
                    valid = match op {
                        I::LoadUnit { dst } if *dst == t.owner && *state == BEFORE => {
                            *state = UNIT;
                            true
                        }
                        I::TryBegin { handler_offset } => {
                            let entry = pc.checked_add_signed(*handler_offset as isize);
                            entry.is_some_and(|start| {
                                start != pc + 1
                                    && cleanup.contains_key(&start)
                                    && (*state != BEFORE || !releases_owner.contains(&start))
                            })
                        }
                        I::DropTyped {
                            src,
                            type_ref:
                                TypeRef::Array {
                                    element,
                                    length: count,
                                },
                        } if *src == t.owner && *state == CLEANUP => {
                            *state = RELEASED;
                            *count == length
                                && **element == TypeRef::Concrete(verum_vbc::TypeId::U8)
                        }
                        I::RethrowException => matches!(*state, CLEANUP | RELEASED),
                        I::Mov { dst, src }
                            if *dst == output && *src == t.owner && *state == WRITING =>
                        {
                            *state = OUTGOING;
                            true
                        }
                        I::Ret { value } => *value == output && *state == OUTGOING,
                        I::RetV => false,
                        _ if let Some(store) = memory(op, M::ByteArrayStore)
                            && store.regs[0] == t.owner =>
                        {
                            let [_, index, value] = store.regs;
                            bounds.insert(pc, (index, length));
                            *state == WRITING
                                && !writing.contains(&index)
                                && !writing.contains(&value)
                        }
                        _ => {
                            // The compiler may reuse the temporary and outgoing
                            // registers before their moves. An address of either
                            // slot would outlive that reuse.
                            let (protected, private) = match *state {
                                BEFORE | UNIT => (&owner, &setup),
                                WRITING => (&writing, &leaving),
                                _ => (&leaving, &leaving),
                            };
                            if matches!(op, I::CbgrExtended { sub_op, .. }
                                if *sub_op == verum_vbc::instruction::CbgrSubOpcode::RefSlice as u8)
                            {
                                Operands::decode(op).is_some_and(|roles| {
                                    roles.preserves_slice_parameters(protected)
                                })
                            } else {
                                independent(op, protected, private)
                            }
                        }
                    };
                }
            },
            |prior, next| {
                let old = *prior;
                *prior |= *next;
                old != *prior
            },
        )?;
        Ok((valid && !bounds.is_empty()).then_some((t.temp, bounds)))
    }
}
