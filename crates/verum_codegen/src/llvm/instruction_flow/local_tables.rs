//! Disjointness of local packed tables from generic container operations.
//! This proof never assigns a type to another operand, or authorizes a
//! generic read through the table itself.
use super::InstructionFlow;
use crate::llvm::{Result, array_storage::operands::Operands};
use verum_common::{Maybe, Set};
use verum_vbc::{
    array_storage::PackedElement,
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

struct Table {
    site: usize,
    moved: usize,
    temp: Reg,
    owner: Reg,
    width: u8,
    length: u64,
}

impl Table {
    // The allocation, literal stores and handoff must be in a single basic
    // block. Disallow branches into the middle of an initializer.
    fn initializer(body: &[I], flow: &InstructionFlow, site: usize, params: usize) -> Maybe<Self> {
        let alloc = memory(&body[site], M::NewTypedArray)?;
        let [temp, size, fill] = alloc.regs;
        if !matches!(alloc.format, 2 | 4 | 8) || temp == size || temp == fill || size == fill {
            return None;
        }
        let [
            I::LoadI { dst, value },
            I::LoadI {
                dst: init,
                value: fill_value,
            },
        ] = &body[site.checked_sub(2)?..site]
        else {
            return None;
        };
        if *dst != size
            || *init != fill
            || *value <= 0
            || flow.starts.binary_search(&(site - 1)).is_ok()
            || flow.starts.binary_search(&site).is_ok()
        {
            return None;
        }
        let length = *value as u64;
        value.checked_mul(i64::from(alloc.format))?;
        let mut literals = verum_common::Map::from_iter([(size, *value), (fill, *fill_value)]);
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
fn independent(op: &I, protected: &Set<Reg>, temp: Reg) -> bool {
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
            && !(roles.takes_places && roles.escapes.contains(&temp))
    })
}

impl InstructionFlow {
    pub(in crate::llvm) fn private_typed_tables(
        &self,
        body: &[I],
        params: usize,
    ) -> Result<Set<Reg>> {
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

        let mut allowed = Set::new();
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
            let Some(t) = Table::initializer(body, self, pc, params) else {
                continue;
            };
            let reserved = Set::from_iter([t.owner]);
            let both = Set::from_iter([t.owner, t.temp]);
            let mut valid = true;
            let mut read = false;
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
                            _ if let Some(load) = memory(op, M::TypedArrayLoad)
                                && load.regs[1] == t.owner =>
                            {
                                read = true;
                                matches!(*state, OWNED | GUARDED)
                                    && load.format == t.width
                                    && !both.contains(&load.regs[0])
                                    && !both.contains(&load.regs[2])
                            }
                            _ => {
                                let before = *state & !(BEFORE | UNIT) == 0;
                                independent(op, if before { &reserved } else { &both }, t.temp)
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
            if valid && read {
                allowed.insert(t.temp);
            }
        }
        Ok(allowed)
    }
}
