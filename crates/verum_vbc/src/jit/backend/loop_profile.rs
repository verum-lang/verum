//! Shared baseline JIT loop weights and register liveness at loop headers.

use super::ViewKind;

/// A fixed extent reaches Len as a literal on both native targets. An
/// indexed access may still need a length register for the bounds guard.
#[derive(Clone, Copy, Default)]
pub(super) struct ViewScore {
    pub(super) data: u32,
    pub(super) len: u32,
    literal_len: bool,
    short_bound: bool,
}

#[inline]
pub(super) fn extent(kind: &ViewKind) -> Option<u64> {
    match *kind {
        ViewKind::FixedArray { length, .. } => Some(length),
        ViewKind::RecordFieldArray { fixed_len, .. } => fixed_len,
        _ => None,
    }
}

impl ViewScore {
    pub(super) fn new(kind: &ViewKind) -> Self {
        let n = extent(kind);
        Self {
            literal_len: n.is_some_and(|n| i64::try_from(n).is_ok()),
            short_bound: n.is_some_and(|n| n < 4096),
            ..Self::default()
        }
    }

    #[inline]
    pub(super) fn length(&mut self, weight: u32) {
        if !self.literal_len {
            self.len = self.len.saturating_add(weight);
        }
    }

    // The selected entry needs data even when its proof removes this
    // guard. Other accesses and explicit Len still have their own costs.
    #[inline]
    pub(super) fn indexed(&mut self, weight: u32, proven: bool) {
        self.data = self.data.saturating_add(weight);
        if !proven && !self.short_bound {
            self.len = self.len.saturating_add(weight);
        }
    }
}

/// Both output slices start at zero. The verifier supplies at most one
/// backedge per instruction. The weights count intervals, including every
/// branch to a shared header, whereas live-ins are a set union.
pub(super) fn summarize(
    weights: &mut [u32],
    mut backedge: impl FnMut(usize) -> Option<usize>,
    stride: usize,
    live_in: &[u64],
    headers: &mut [u64],
) -> bool {
    let n = weights.len();
    let mut depth = 0usize;
    let mut found = false;
    for idx in (0..n).rev() {
        if let Some(target) = backedge(idx).filter(|&t| t < n) {
            found = true;
            depth += 1;
            // Unvisited slots hold counts of intervals ending on the reverse
            // walk. A verified region is bounded well below u32::MAX.
            weights[target.min(idx)] += 1;
            let row = &live_in[target * stride..(target + 1) * stride];
            for (w, bits) in headers.iter_mut().enumerate() {
                // Match RegionLiveness::is_live_in for unrepresented registers.
                *bits |= row.get(w).copied().unwrap_or(u64::MAX);
            }
        }
        let ending = weights[idx];
        // Include both endpoints. Cap only the score (8^4), never depth:
        // overlapping intervals can subsequently leave the saturated range.
        weights[idx] = 1 << (3 * depth.min(4));
        depth -= ending as usize;
    }
    debug_assert_eq!(depth, 0);
    found
}

#[cfg(test)]
#[path = "../../../tests/interpreter/jit_loop_profile.rs"]
mod tests;
