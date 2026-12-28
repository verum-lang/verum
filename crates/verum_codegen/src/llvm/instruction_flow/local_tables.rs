//! Disjointness of local packed tables from generic container operations.
//! This proof never assigns a type to another operand, or authorizes a
//! generic read through the table itself.
use super::InstructionFlow;
use crate::llvm::array_storage::ContainerInputs;
use crate::llvm::{Result, array_storage::operands::{Assignment, Operands}};
use verum_common::{Map, Maybe, Set};
use verum_vbc::{
    array_storage::{ArrayResultFact, ArrayResultFacts, PackedElement},
    encoding::{PackedArrayLayout, PackedArrayOperands},
    instruction::{Instruction as I, MemSubOpcode as M, Reg, UnaryFloatOp},
    module::Constant,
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
    float: bool,
    length: u64,
}

// Track the last definition of each scalar slot. Registers are reused for
// indices and literal values, even within a single array initialization.
#[derive(Clone, Copy)]
enum Literal {
    Integer(i64),
    Float64,
    Float32,
}

impl Table {
    // Return the index, the other operand (load destination or stored
    // value), and the physical format. Neither operand may alias the table.
    fn access(&self, op: &I) -> Maybe<(Reg, Reg, u8)> {
        let (load_kind, store_kind) = if self.width == 1 {
            (M::ByteArrayLoad, M::ByteArrayStore)
        } else {
            (M::TypedArrayLoad, M::TypedArrayStore)
        };
        if let Some(load) = memory(op, load_kind) {
            let [dst, base, index] = load.regs;
            if (load.format & 0x80 != 0) != self.float {
                return None;
            }
            return (base == self.owner).then_some((index, dst, load.format & 0x7f));
        }
        // Stores encode only a stride. Outside the proven literal sequence
        // there is no evidence for the incoming floating-point lane.
        if self.float {
            return None;
        }
        let store = memory(op, store_kind)?;
        let [base, index, value] = store.regs;
        (base == self.owner).then_some((index, value, store.format))
    }

    // A shared slice publishes a new view, never the owner's raw storage
    // register. Require the projection pass to agree on this exact use after
    // all predecessor and slot-escape checks. Bounds remain checked by RefSlice.
    fn shared_slice(&self, op: &I, pc: usize, projections: &ContainerInputs) -> bool {
        use verum_vbc::{
            encoding::{ProjectionAccess, SliceProjectionLayout},
            instruction::CbgrSubOpcode,
        };
        let I::CbgrExtended { sub_op, operands } = op else { return false };
        if *sub_op != CbgrSubOpcode::RefSlice.to_byte() {
            return false;
        }
        let mut cursor = 0;
        let Ok(([dst, source, start, len], layout)) = SliceProjectionLayout::decode(operands, &mut cursor)
        else { return false };
        cursor == operands.len()
            && source == self.owner
            && layout.access == ProjectionAccess::Shared
            && layout.stride == u16::from(self.width)
            && [dst, start, len].iter().all(|r| *r != self.temp && *r != self.owner)
            && projections.get(&pc) == Some(&(source, Some(ArrayResultFact::Packed {
                width: usize::from(self.width),
                count: self.length,
                float: self.float,
            })))
    }

    // The allocation, literal stores and handoff must be in a single basic
    // block. Disallow branches into the middle of an initializer.
    fn initializer(
        body: &[I],
        flow: &InstructionFlow,
        site: usize,
        params: usize,
        kind: M,
        constants: &[Constant],
    ) -> Maybe<Self> {
        let alloc = memory(&body[site], kind)?;
        let [temp, size, fill] = alloc.regs;
        let width = alloc.format & 0x7f;
        let float = alloc.format & 0x80 != 0;
        if (kind == M::NewTypedArray && !matches!(width, 2 | 4 | 8))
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
        value.checked_mul(i64::from(width))?;
        let mut touched = Set::from_iter([size, fill]);
        let mut literals = Map::from_iter([(size, Literal::Integer(value))]);
        if let Some(ArrayResultFact::Integer(seed)) = facts.get(fill) {
            literals.insert(fill, Literal::Integer(seed));
        }
        let store_kind = if kind == M::NewByteArray {
            M::ByteArrayStore
        } else {
            M::TypedArrayStore
        };
        let mut pc = site + 1;
        loop {
            if flow.starts.binary_search(&pc).is_ok() {
                return None;
            }
            match body.get(pc)? {
                I::LoadI { dst, value } if *dst != temp => {
                    touched.insert(*dst);
                    literals.insert(*dst, Literal::Integer(*value));
                }
                I::LoadK { dst, const_id } if float && *dst != temp
                    && matches!(constants.get(*const_id as usize), Some(Constant::Float(_))) =>
                {
                    touched.insert(*dst);
                    literals.insert(*dst, Literal::Float64);
                }
                I::UnaryF { op: UnaryFloatOp::Neg, dst, src } if float && *dst != temp
                    && matches!(literals.get(src), Some(Literal::Float64)) =>
                {
                    touched.insert(*dst);
                    literals.insert(*dst, Literal::Float64);
                }
                op if float && width == 4 && let Some((dst, src)) = Operands::float_truncation(op) => {
                    if dst == temp || !matches!(literals.get(&src), Some(Literal::Float64)) {
                        return None;
                    }
                    touched.insert(dst);
                    literals.insert(dst, Literal::Float32);
                }
                I::Mov { dst, src }
                    if *src == temp && *dst != temp && usize::from(dst.0.min(temp.0)) >= params =>
                {
                    let owner = *dst;
                    if touched.contains(&owner) {
                        return None;
                    }
                    return Some(Self {
                        site,
                        moved: pc,
                        temp,
                        owner,
                        inputs: [size, fill],
                        width,
                        float,
                        length,
                    });
                }
                op => {
                    let store = memory(op, store_kind)?;
                    let Literal::Integer(index) = *literals.get(&store.regs[1])? else {
                        return None;
                    };
                    let index = u64::try_from(index).ok()?;
                    let value_matches = matches!(
                        (float, width, literals.get(&store.regs[2])?),
                        (false, _, Literal::Integer(_))
                            | (true, 4, Literal::Float32)
                            | (true, 8, Literal::Float64)
                    );
                    if index >= length
                        || !value_matches
                        || store.regs[0] != temp
                        || store.regs[1..].contains(&temp)
                        || store.format != width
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
        | I::LocalStorage { .. }
        | I::AsyncYield
        | I::Panic { .. } => return false,
        I::CbgrExtended { sub_op, .. } => {
            use verum_vbc::instruction::CbgrSubOpcode as C;
            if !matches!(
                C::from_byte(*sub_op),
                Some(C::RefField | C::RefSlice | C::CapAttenuate)
            ) {
                return false;
            }
            return Operands::for_packed_result(op).is_some_and(|roles| {
                roles.preserves_slice_parameters(protected)
                    && !(roles.takes_places && roles.escapes.iter().any(|r| private.contains(r)))
            });
        }
        I::MemExtended { sub_op, .. }
            if PackedArrayLayout::for_subopcode(*sub_op).is_none()
                && *sub_op != M::NewByteList.to_byte() =>
        {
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
        projections: &ContainerInputs,
        constants: &[Constant],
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
        for op in body {
            if let I::MemExtended { sub_op, .. } = op
                && let Some(kind) = M::from_byte(*sub_op)
                    .filter(|k| matches!(k, M::NewTypedArray | M::NewByteArray))
            {
                let Some(alloc) = memory(op, kind) else {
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
        let cleanup_end_to_start: Map<usize, usize> =
            cleanup.iter().map(|(&start, &end)| (end, start)).collect();
        for pc in 0..body.len() {
            if !self.reachable[pc] {
                continue;
            }
            let kind = match &body[pc] {
                I::MemExtended { sub_op, .. } if *sub_op == M::NewTypedArray.to_byte() => {
                    M::NewTypedArray
                }
                I::MemExtended { sub_op, .. } if *sub_op == M::NewByteArray.to_byte() => {
                    M::NewByteArray
                }
                _ => continue,
            };
            let Some(t) = Table::initializer(body, self, pc, params, kind, constants) else {
                continue;
            };
            let releases_owner: Set<_> = cleanup
                .iter()
                .filter_map(|(&start, &end)| {
                    body[start..end]
                        .iter()
                        .any(|op| matches!(op, I::DropTyped { src, .. } if *src == t.owner))
                        .then_some(start)
                })
                .collect();
            // Outer cleanups for earlier locals (e.g. a List<Byte> allocated
            // before this table) may coexist only when the table's own cleanup
            // is installed immediately after its handoff move, leaving zero
            // window where a live table can unwind directly into an outer block.
            let has_immediate_guard = releases_owner.len() == 1
                && matches!(
                    body.get(t.moved + 1),
                    Some(I::TryBegin { handler_offset })
                        if (t.moved + 1)
                            .checked_add_signed(*handler_offset as isize)
                            .is_some_and(|target| releases_owner.contains(&target))
                );
            let reserved = Set::from_iter([t.owner]);
            let both = Set::from_iter([t.owner, t.temp]);
            let setup = Set::from_iter([t.temp, t.inputs[0], t.inputs[1]]);
            let mut valid = true;
            let mut indices = Map::new();
            let mut projected = false;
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
                            let outer_rethrow = matches!(op, I::RethrowException)
                                && *state == CLEANUP
                                && has_immediate_guard
                                && cleanup_end_to_start
                                    .get(&i)
                                    .is_some_and(|start| !releases_owner.contains(start));
                            if !outer_rethrow {
                                valid = false;
                                return;
                            }
                            continue;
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
                                i.checked_add_signed(*handler_offset as isize).is_some_and(|target| {
                                    target != i + 1
                                        && cleanup.contains_key(&target)
                                        && match *state {
                                            BEFORE => {
                                                has_immediate_guard
                                                    && !releases_owner.contains(&target)
                                            }
                                            UNIT => {
                                                releases_owner.contains(&target)
                                                    || (has_immediate_guard
                                                        && !releases_owner.contains(&target))
                                            }
                                            OWNED => {
                                                releases_owner.len() == 1
                                                    && releases_owner.contains(&target)
                                            }
                                            _ => false,
                                        }
                                }) && {
                                    if *state == OWNED {
                                        *state = GUARDED;
                                    }
                                    true
                                }
                            }
                            I::TryEnd if *state & GUARDED != 0 => false,
                            I::CloneTyped {
                                dst,
                                src,
                                type_ref: TypeRef::Array { element, length },
                            } if *src == t.owner => {
                                matches!(*state, OWNED | GUARDED)
                                    && !both.contains(dst)
                                    && *length == t.length
                                    && PackedElement::for_element(element)
                                        == Some(PackedElement {
                                            width: usize::from(t.width),
                                            float: t.float,
                                        })
                            }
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
                                            float: t.float,
                                        })
                            }
                            _ if kind == M::NewTypedArray && t.shared_slice(op, i, projections) => {
                                projected = true;
                                matches!(*state, OWNED | GUARDED)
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
            if valid && (projected || !indices.is_empty()) {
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
        let Some(t) = Table::initializer(body, self, site, params, M::NewByteArray, &[]) else {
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

impl InstructionFlow {
    /// A private move of an immutable slice keeps the parameter's existing
    /// ABI. It never grants a packed layout, a List header or a mutable view.
    pub(in crate::llvm) fn independent_slice_moves(
        &self,
        body: &[I],
        reads: &Set<usize>,
        parameter_count: usize,
        immutable: impl Fn(Reg) -> bool,
    ) -> Result<bool> {
        if body.len() > 4096 || reads.is_empty() {
            return Ok(false);
        }
        // Follow every requested read back to its unique parameter. Check
        // *all* writes below, including those before a move or on a backedge.
        let mut protected = Set::new();
        let mut roots = Set::new();
        let mut pending = verum_common::List::new();
        for &pc in reads {
            let Some(I::GetE { arr, .. }) = body.get(pc) else {
                return Ok(false);
            };
            pending.push(*arr);
        }
        while let Some(reg) = pending.pop() {
            if !protected.insert(reg) {
                continue;
            }
            if protected.len() > 64 {
                return Ok(false);
            }
            if usize::from(reg.0) < parameter_count {
                if !immutable(reg) {
                    return Ok(false);
                }
                roots.insert(reg);
                continue;
            }
            let mut writers = body.iter().filter_map(|op| match op {
                I::Mov { dst, src } if *dst == reg => Some(*src),
                _ => None,
            });
            let Some(source) = writers.next() else {
                return Ok(false);
            };
            if writers.any(|other| other != source) {
                return Ok(false);
            }
            pending.push(source);
        }
        // No other slot can become an untracked alias. Generic element
        // operations do not list their base among Operand escapes, so check
        // the read explicitly and leave all writes to the rejection path.
        if roots.is_empty()
            || !body.iter().all(|op| match op {
                I::Mov { dst, src } if protected.contains(dst) => {
                    !roots.contains(dst) && protected.contains(src)
                }
                I::GetE { arr, idx, dst } if protected.contains(arr) => {
                    !protected.contains(idx) && !protected.contains(dst)
                }
                I::TryBegin { .. } => true,
                I::Call { .. } | I::CallG { .. } | I::CallM { .. } | I::Spawn { .. } => false,
                // Even a disjoint operand can invoke arbitrary retain or
                // destruction code. Admit only statically inert cleanup.
                I::CloneTyped { .. } | I::DropRef { .. } => false,
                I::DropTyped { type_ref, .. }
                    if !verum_vbc::drop_plan::has_trivial_cleanup(type_ref)
                        && !matches!(type_ref, TypeRef::Array { element, .. }
                            if verum_vbc::drop_plan::has_trivial_cleanup(element)) => false,
                _ => independent(op, &protected, &protected),
            })
        {
            return Ok(false);
        }

        // A unique writer is insufficient: a branch could bypass that writer.
        // Intersect initialized slots and erase them on exceptional entry.
        let mut valid = true;
        self.propagate(
            body,
            roots,
            &Set::new(),
            |block, live| {
                for pc in block {
                    match body[pc] {
                        I::Mov { dst, src } if protected.contains(&dst) => {
                            if !live.contains(&src) {
                                valid = false;
                            }
                            live.insert(dst);
                        }
                        I::GetE { arr, .. } if protected.contains(&arr) => {
                            valid &= live.contains(&arr);
                        }
                        _ => {}
                    }
                }
            },
            |before, after| {
                let old = before.len();
                before.retain(|reg| after.contains(reg));
                old != before.len()
            },
        )?;
        Ok(valid)
    }
}
