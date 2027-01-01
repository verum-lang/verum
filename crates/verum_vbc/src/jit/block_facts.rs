//! Facts valid on the fallthrough path of one native basic block.
//!
//! Emitters own register allocation and the instructions implementing guards.
//! They publish a fact only on the success edge and invalidate its physical
//! register before reuse. All value numbers and memory facts expire together
//! at a join, call boundary or other cache reset. A store can change contents
//! through an alias, but cannot resize a verified view.

use super::verify::{ArrayElemKind, ScalarSlotKind};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum CseOperand {
    Vn(u32),
    Const(i64),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum CseBinOp {
    Add,
    Sub,
    Mul,
}

type BinaryKey = (CseBinOp, CseOperand, CseOperand);
type ElementKey = (u8, CseOperand, ArrayElemKind);
type FieldKey = (u8, u16, ScalarSlotKind);

impl CseBinOp {
    fn key(self, a: CseOperand, b: CseOperand) -> BinaryKey {
        match self {
            Self::Add | Self::Mul if b < a => (self, b, a),
            _ => (self, a, b),
        }
    }
}

/// Bounded compile-time storage. Reuse holes before evicting in round-robin
/// order. Eviction loses only an optimization, never a runtime value.
struct Table<T, const N: usize> {
    slots: [Option<T>; N],
    next: usize,
}

impl<T: Copy, const N: usize> Table<T, N> {
    const EMPTY: Self = Self {
        slots: [None; N],
        next: 0,
    };

    fn insert(&mut self, value: T) {
        if let Some(slot) = self.slots.iter_mut().find(|s| s.is_none()) {
            *slot = Some(value);
        } else {
            self.slots[self.next] = Some(value);
            self.next = (self.next + 1) % N;
        }
    }

    fn clear(&mut self) {
        self.slots = [None; N];
    }
}

#[derive(Clone, Copy)]
struct ResultIn<K, H> {
    key: K,
    vn: u32,
    hw: H,
}

impl<K: Copy + Eq, H: Copy + Eq, const N: usize> Table<ResultIn<K, H>, N> {
    fn lookup(&self, key: K) -> Option<(u32, H)> {
        self.slots
            .iter()
            .flatten()
            .find(|r| r.key == key)
            .map(|r| (r.vn, r.hw))
    }

    fn invalidate(&mut self, hw: H, bank: impl Fn(K) -> bool) {
        for slot in &mut self.slots {
            if slot.is_some_and(|r| r.hw == hw && bank(r.key)) {
                *slot = None;
            }
        }
    }

    fn uses(&self, hw: H, bank: impl Fn(K) -> bool) -> bool {
        self.slots
            .iter()
            .flatten()
            .any(|r| r.hw == hw && bank(r.key))
    }
}

#[derive(Clone, Copy)]
struct CheckedBound {
    view: u8,
    fixed_len: Option<u64>,
    index: CseOperand,
}

/// H is the backend's physical register number. Integer and floating-point
/// banks may use the same number. A view id alone never proves its contents.
pub(super) struct BlockFacts<H> {
    epoch: u32,
    next_vn: u32,
    vn_epoch: [u32; 256],
    reg_vn: [u32; 256],
    arithmetic: Table<ResultIn<BinaryKey, H>, 12>,
    elements: Table<ResultIn<ElementKey, H>, 8>,
    fields: Table<ResultIn<FieldKey, H>, 8>,
    bounds: Table<CheckedBound, 8>,
}

impl<H: Copy> Default for BlockFacts<H> {
    fn default() -> Self {
        Self {
            epoch: 1,
            next_vn: 0,
            vn_epoch: [0; 256],
            reg_vn: [0; 256],
            arithmetic: Table::EMPTY,
            elements: Table::EMPTY,
            fields: Table::EMPTY,
            bounds: Table::EMPTY,
        }
    }
}

impl<H: Copy + Eq> BlockFacts<H> {
    pub(super) fn clear(&mut self) {
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.epoch = 1;
            self.vn_epoch.fill(0);
        }
        self.next_vn = 0;
        self.arithmetic.clear();
        self.clear_view_reads();
        self.bounds.clear();
    }

    #[inline]
    pub(super) fn fresh_vn(&mut self) -> u32 {
        self.next_vn = self.next_vn.wrapping_add(1).max(1);
        self.next_vn
    }

    #[inline]
    pub(super) fn vn_of(&mut self, reg: u16) -> u32 {
        let i = usize::from(reg);
        if i >= self.reg_vn.len() {
            // Untracked registers never acquire a reusable identity.
            return self.fresh_vn();
        }
        if self.vn_epoch[i] != self.epoch || self.reg_vn[i] == 0 {
            self.reg_vn[i] = self.fresh_vn();
            self.vn_epoch[i] = self.epoch;
        }
        self.reg_vn[i]
    }

    #[inline]
    pub(super) fn set_reg_vn(&mut self, reg: u16, vn: u32) {
        let i = usize::from(reg);
        if i < self.reg_vn.len() {
            self.vn_epoch[i] = self.epoch;
            self.reg_vn[i] = vn;
        }
    }

    pub(super) fn invalidate_cse_gpr(&mut self, hw: H) {
        self.arithmetic.invalidate(hw, |_| true);
        self.elements
            .invalidate(hw, |k| k.2 != ArrayElemKind::Float);
        self.fields.invalidate(hw, |k| k.2 != ScalarSlotKind::Float);
    }

    pub(super) fn invalidate_cse_fp(&mut self, hw: H) {
        self.elements
            .invalidate(hw, |k| k.2 == ArrayElemKind::Float);
        self.fields.invalidate(hw, |k| k.2 == ScalarSlotKind::Float);
    }

    pub(super) fn is_gpr_in_cse(&self, hw: H) -> bool {
        self.arithmetic.uses(hw, |_| true)
            || self.elements.uses(hw, |k| k.2 != ArrayElemKind::Float)
            || self.fields.uses(hw, |k| k.2 != ScalarSlotKind::Float)
    }

    pub(super) fn is_fp_in_cse(&self, hw: H) -> bool {
        self.elements.uses(hw, |k| k.2 == ArrayElemKind::Float)
            || self.fields.uses(hw, |k| k.2 == ScalarSlotKind::Float)
    }

    pub(super) fn clear_view_reads(&mut self) {
        self.elements.clear();
        self.fields.clear();
    }

    /// A successful numeric store proves the next read of this exact cell.
    /// A scratch register may already contain the boxed representation, so
    /// callers supply only a tracked, unboxed result or None.
    pub(super) fn after_sete(
        &mut self,
        view: u8,
        index: CseOperand,
        elem: ArrayElemKind,
        resident: Option<(u32, H)>,
    ) {
        self.clear_view_reads();
        if let (ArrayElemKind::Float | ArrayElemKind::Int, Some((vn, hw))) = (elem, resident) {
            self.insert_gete_cse(view, index, elem, vn, hw);
        }
    }

    pub(super) fn find_bin_cse(
        &self,
        op: CseBinOp,
        a: CseOperand,
        b: CseOperand,
    ) -> Option<(u32, H)> {
        self.arithmetic.lookup(op.key(a, b))
    }

    pub(super) fn insert_bin_cse(
        &mut self,
        op: CseBinOp,
        a: CseOperand,
        b: CseOperand,
        vn: u32,
        hw: H,
    ) {
        self.arithmetic.insert(ResultIn {
            key: op.key(a, b),
            vn,
            hw,
        });
    }

    pub(super) fn find_gete_cse(
        &self,
        view: u8,
        index: CseOperand,
        elem: ArrayElemKind,
    ) -> Option<(u32, H)> {
        self.elements.lookup((view, index, elem))
    }

    pub(super) fn insert_gete_cse(
        &mut self,
        view: u8,
        index: CseOperand,
        elem: ArrayElemKind,
        vn: u32,
        hw: H,
    ) {
        self.elements.insert(ResultIn {
            key: (view, index, elem),
            vn,
            hw,
        });
    }

    pub(super) fn find_getf_cse(
        &self,
        view: u8,
        field: u16,
        kind: ScalarSlotKind,
    ) -> Option<(u32, H)> {
        self.fields.lookup((view, field, kind))
    }

    pub(super) fn insert_getf_cse(
        &mut self,
        view: u8,
        field: u16,
        kind: ScalarSlotKind,
        vn: u32,
        hw: H,
    ) {
        self.fields.insert(ResultIn {
            key: (view, field, kind),
            vn,
            hw,
        });
    }

    #[inline]
    pub(super) fn is_bound_checked(
        &self,
        view: u8,
        fixed_len: Option<u64>,
        index: CseOperand,
    ) -> bool {
        self.bounds.slots.iter().flatten().any(|b| {
            b.index == index
                && (b.view == view || (fixed_len.is_some() && b.fixed_len == fixed_len))
        })
    }

    pub(super) fn record_bound_checked(
        &mut self,
        view: u8,
        fixed_len: Option<u64>,
        index: CseOperand,
    ) {
        self.bounds.insert(CheckedBound {
            view,
            fixed_len,
            index,
        });
    }
}

#[cfg(test)]
#[path = "../../tests/interpreter/jit_block_facts.rs"]
mod tests;
