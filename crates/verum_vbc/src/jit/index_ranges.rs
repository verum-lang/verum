//! Integer ranges on the final verified native CFG. An OSR entry has no
//! initial facts. Keep persistent rows only at branch targets. Backedges
//! widen expanding endpoints. No permission survives exhaustion of either
//! budget or a pass that still changes a previously visited row.

use super::backend::view_fixed_len;
use super::verify::{MAX_JIT_REGISTERS, ScalarSlotKind, VerifiedInstruction, VerifiedScalarRegion};
use crate::instruction::{BinaryIntOp, CompareOp, Instruction as I, Reg, UnaryIntOp};
use verum_common::List;

const MAX_PASSES: usize = 8;
const MAX_SAVED_CELLS: usize = 8192;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Range {
    lo: i64,
    hi: i64,
    // A Len of an immutable extent or an exact copy.
    length_of: Option<u8>,
    // A signed comparison proved this value strictly below Len(view).
    below: Option<u8>,
}

impl Range {
    const ANY: Self = Self {
        lo: i64::MIN,
        hi: i64::MAX,
        length_of: None,
        below: None,
    };
    fn exact(value: i64) -> Self {
        Self {
            lo: value,
            hi: value,
            ..Self::ANY
        }
    }
    fn join(&mut self, other: Self, widen: bool) {
        if other.lo < self.lo {
            self.lo = if widen { i64::MIN } else { other.lo };
        }
        if other.hi > self.hi {
            self.hi = if widen { i64::MAX } else { other.hi };
        }
        if self.length_of != other.length_of {
            self.length_of = None;
        }
        if self.below != other.below {
            self.below = None;
        }
    }
    // Native arithmetic wraps. Use a mathematical interval only if every
    // possible result fits, including all four corners of a product.
    fn binary(self, op: BinaryIntOp, rhs: Self) -> Option<Self> {
        let (lo, hi) = match op {
            BinaryIntOp::Add => (self.lo.checked_add(rhs.lo)?, self.hi.checked_add(rhs.hi)?),
            BinaryIntOp::Sub => (self.lo.checked_sub(rhs.hi)?, self.hi.checked_sub(rhs.lo)?),
            BinaryIntOp::Mul => {
                let a = self.lo.checked_mul(rhs.lo)?;
                let b = self.lo.checked_mul(rhs.hi)?;
                let c = self.hi.checked_mul(rhs.lo)?;
                let d = self.hi.checked_mul(rhs.hi)?;
                (a.min(b).min(c).min(d), a.max(b).max(c).max(d))
            }
            _ => return None,
        };
        Some(Self {
            lo,
            hi,
            ..Self::ANY
        })
    }
}
fn view(item: &VerifiedInstruction, arr: Reg) -> Option<u8> {
    match item.in_slot_kinds.get(usize::from(arr.0))? {
        ScalarSlotKind::ArrayView { view_idx, .. } => Some(*view_idx),
        _ => None,
    }
}

fn is_int(item: &VerifiedInstruction, reg: Reg) -> bool {
    item.in_slot_kinds.get(usize::from(reg.0)) == Some(&ScalarSlotKind::Int)
}

fn transfer(region: &VerifiedScalarRegion, item: &VerifiedInstruction, regs: &mut [Range]) {
    let read = |r: Reg| regs[usize::from(r.0)];
    if item.fused_method_noop {
        return;
    }
    let (dst, fact) = match item.instr {
        I::LoadI { dst, value } => (dst, Range::exact(value)),
        I::LoadSmallI { dst, value } => (dst, Range::exact(i64::from(value))),
        I::Len { dst, arr, .. } => {
            let length_of = view(item, arr).filter(|&v| {
                !matches!(
                    region.view_params.get(usize::from(v)).map(|vp| vp.kind),
                    Some(super::verify::ViewKind::LocalOwned { .. })
                )
            });
            let range = length_of
                .and_then(|v| view_fixed_len(region, v))
                .and_then(|n| i64::try_from(n).ok())
                .map_or(Range::ANY, Range::exact);
            (dst, Range { length_of, ..range })
        }
        I::Mov { dst, src } | I::CloneTyped { dst, src, .. } if is_int(item, src) => {
            (dst, read(src))
        }
        I::BinaryI { op, dst, a, b } if is_int(item, a) && is_int(item, b) => {
            (dst, read(a).binary(op, read(b)).unwrap_or(Range::ANY))
        }
        I::UnaryI { op, dst, src } if is_int(item, src) => {
            let v = read(src);
            let result = match op {
                UnaryIntOp::Inc => v.binary(BinaryIntOp::Add, Range::exact(1)),
                UnaryIntOp::Dec => v.binary(BinaryIntOp::Sub, Range::exact(1)),
                UnaryIntOp::Neg => Range::exact(0).binary(BinaryIntOp::Sub, v),
                _ => None,
            };
            (dst, result.unwrap_or(Range::ANY))
        }
        I::Nop | I::SetE { .. } | I::SetF { .. } => return,
        I::DropTyped { src, .. } => (src, Range::ANY),
        _ => {
            // Use the destination model of deopt liveness. Unknown
            // operations cannot preserve proofs across their execution.
            let mut defined = false;
            super::backend::instr_uses_defs(
                item,
                region.direct_methods.as_slice(),
                region.register_count,
                |_| {},
                |r| {
                    regs[usize::from(r)] = Range::ANY;
                    defined = true;
                },
            );
            if !defined {
                regs.fill(Range::ANY);
            }
            return;
        }
    };
    regs[usize::from(dst.0)] = fact;
}
// Refine true and false edges separately. For inconsistent intervals,
// conservatively keep the original facts instead of pruning a path.
fn ordered(regs: &mut [Range], a: Reg, b: Reg, strict: bool) {
    let a = usize::from(a.0);
    let b = usize::from(b.0);
    let (mut left, mut right) = (regs[a], regs[b]);
    if a == b || left.lo > right.hi || (strict && left.lo == right.hi) {
        return;
    }
    // A possible strict comparison implies right.hi > MIN and left.lo < MAX.
    left.hi = left.hi.min(right.hi - i64::from(strict));
    right.lo = right.lo.max(left.lo + i64::from(strict));
    if strict && right.length_of.is_some() {
        left.below = right.length_of;
    }
    regs[a] = left;
    regs[b] = right;
}

fn split(
    region: &VerifiedScalarRegion,
    pc: usize,
    incoming: &[u32],
    taken: &mut [Range],
    fall: &mut [Range],
) {
    let item = &region.instructions[pc];
    let (op, a, b, truth) = match item.instr {
        I::JmpCmp { op, a, b, .. } => (op, a, b, true),
        I::JmpIf { cond, .. } | I::JmpNot { cond, .. } if pc > 0 && incoming[pc] == 0 => {
            // No alternate predecessor, intervening definition or destructive comparison.
            let I::CmpI { op, dst, a, b } = region.instructions[pc - 1].instr else {
                return;
            };
            if dst != cond || a == dst || b == dst {
                return;
            }
            (op, a, b, matches!(item.instr, I::JmpIf { .. }))
        }
        _ => return,
    };
    if !is_int(item, a) || !is_int(item, b) {
        return;
    }
    let (yes, no) = if truth { (taken, fall) } else { (fall, taken) };
    let (l, r) = match op {
        CompareOp::Lt | CompareOp::Le => (a, b),
        CompareOp::Gt | CompareOp::Ge => (b, a),
        _ => return,
    };
    let strict = matches!(op, CompareOp::Lt | CompareOp::Gt);
    ordered(yes, l, r, strict);
    ordered(no, r, l, !strict);
}

struct Entry {
    start: usize,
    reached: bool,
}

impl Entry {
    fn merge(&mut self, saved: &mut [Range], input: &[Range], back: bool) -> bool {
        let cells = &mut saved[self.start..self.start + input.len()];
        if !self.reached {
            cells.copy_from_slice(input);
            self.reached = true;
            return true;
        }
        let mut changed = false;
        for (dst, &src) in cells.iter_mut().zip(input) {
            let old = *dst;
            dst.join(src, back);
            changed |= *dst != old;
        }
        changed
    }
}
/// One flag per instruction. An empty result preserves all guards.
pub(super) fn proven_bounds(region: &VerifiedScalarRegion, incoming: &[u32]) -> List<bool> {
    let n = region.instructions.len();
    let width = usize::from(region.register_count);
    if region.view_params.is_empty()
        || region.has_runtime_ops
        || region.has_calls
        || n != incoming.len()
        || width == 0
        || width > usize::from(MAX_JIT_REGISTERS)
        || !(region
            .view_params
            .iter()
            .any(|v| view_fixed_len(region, v.view_idx).is_some())
            || region
                .instructions
                .iter()
                .any(|i| matches!(i.instr, I::Len { .. })))
    {
        return List::new();
    }
    let mut cells = 0;
    let mut entries = List::with_capacity(n);
    for &count in incoming {
        entries.push(if count == 0 {
            None
        } else {
            let start = cells;
            cells += width;
            if cells > MAX_SAVED_CELLS {
                return List::new();
            }
            Some(Entry {
                start,
                reached: false,
            })
        });
    }
    let mut saved = List::from_elem(Range::ANY, cells);
    let mut regs = List::from_elem(Range::ANY, width);
    let mut taken = List::from_elem(Range::ANY, width);
    let mut result = List::from_elem(false, n);
    for _ in 0..MAX_PASSES {
        let mut changed = false;
        let mut reachable = true;
        regs.fill(Range::ANY);
        for (pc, item) in region.instructions.iter().enumerate() {
            if let Some(entry) = &mut entries[pc] {
                if reachable {
                    entry.merge(&mut saved, &regs, false);
                }
                reachable = entry.reached;
                if reachable {
                    regs.copy_from_slice(&saved.as_slice()[entry.start..entry.start + width]);
                }
            }
            if !reachable {
                continue;
            }
            if item.deopt_to_tier0 || matches!(item.instr, I::Ret { .. } | I::RetV) {
                reachable = false;
                continue;
            }
            if matches!(item.instr, I::TryBegin { .. } | I::TryEnd | I::Call { .. }) {
                return List::new();
            }
            if let Some((target, _, _)) = item.branch_target {
                let Some(Some(entry)) = entries.get_mut(target) else {
                    return List::new();
                };
                taken.copy_from_slice(&regs);
                split(region, pc, incoming, &mut taken, &mut regs);
                let back = target <= pc;
                changed |= entry.merge(&mut saved, &taken, back) && back;
                reachable = !matches!(item.instr, I::Jmp { .. });
                continue;
            }
            if let I::GetE { arr, idx, .. } | I::SetE { arr, idx, .. } = item.instr {
                let index = regs[usize::from(idx.0)];
                result[pc] = is_int(item, idx)
                    && index.lo >= 0
                    && view(item, arr).is_some_and(|v| {
                        index.below == Some(v)
                            || view_fixed_len(region, v).is_some_and(|n| (index.hi as u64) < n)
                    });
            }
            transfer(region, item, &mut regs);
        }
        if !changed {
            return result;
        }
    }
    List::new()
}

#[cfg(test)]
#[path = "../../tests/interpreter/jit_index_ranges.rs"]
mod tests;

#[cfg(test)]
#[path = "../../tests/interpreter/jit_index_boundaries.rs"]
mod boundary;
