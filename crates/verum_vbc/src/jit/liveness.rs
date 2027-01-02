//! Backward register demand for the verified JIT graphs.
//!
//! Each instruction has fallthrough and at most one other normal successor.
//! Store fallthrough implicitly and thread the incoming branches through the
//! source rows. Each row also owns its work-list link. Memory is fixed at
//! graph construction, even for a backedge to a high fan-in loop header.

use verum_common::List;

const END: u16 = u16::MAX;
const IDLE: u16 = END - 1;
// A loop interval can append at most one synthetic exit per instruction.
const _: () = assert!(2 * super::verify::MAX_JIT_INSTRUCTIONS < IDLE as usize);

#[derive(Clone, Copy)]
struct Row {
    first_branch: u16,
    next_branch: u16,
    pending: u16,
    definition: u16,
    falls_through: bool,
}

pub(super) struct Flow {
    rows: List<Row>,
    pending: u16,
}

impl Flow {
    pub(super) fn new(len: usize) -> Self {
        assert!(len <= usize::from(IDLE));
        let mut rows = List::with_capacity(len);
        let mut pending = END;
        // Visit in reverse program order. Straight-line graphs settle in
        // one pass without having to discover and enqueue their leaves.
        for i in 0..len {
            rows.push(Row {
                first_branch: END,
                next_branch: END,
                pending,
                definition: END,
                falls_through: false,
            });
            pending = i as u16;
        }
        Self { rows, pending }
    }

    pub(super) fn set(
        &mut self,
        i: usize,
        definition: Option<u16>,
        falls_through: bool,
        target: Option<usize>,
    ) {
        self.rows[i].definition = definition.unwrap_or(END);
        self.rows[i].falls_through = falls_through;
        if let Some(t) = target
            && t != i
            && !(falls_through && t == i + 1)
        {
            self.rows[i].next_branch = self.rows[t].first_branch;
            self.rows[t].first_branch = i as u16;
        }
    }

    /// Schedule `idx` for re-propagation after externally growing `live[idx]`.
    pub(super) fn enqueue(&mut self, idx: usize) {
        if self.rows[idx].pending == IDLE {
            self.rows[idx].pending = self.pending;
            self.pending = idx as u16;
        }
    }

    /// Seed live-in with local reads before solving. For p -> i, merge
    /// live[i] minus the successful definition of p into live[p]. A read of
    /// the destination by p itself is never killed. Self edges cannot add
    /// demand. At most one pending copy of any row can exist, and a revisit
    /// requires a new bit, so there are at most rows * registers revisits.
    pub(super) fn solve(&mut self, mut merge: impl FnMut(usize, usize, Option<u16>) -> bool) {
        while self.pending != END {
            let i = usize::from(self.pending);
            let row = self.rows[i];
            self.pending = row.pending;
            self.rows[i].pending = IDLE;
            let fall = i != 0 && self.rows[i - 1].falls_through;
            let mut propagate = |p: usize| {
                let pred = &mut self.rows[p];
                let def = (pred.definition != END).then_some(pred.definition);
                if merge(p, i, def) && pred.pending == IDLE {
                    pred.pending = self.pending;
                    self.pending = p as u16;
                }
                pred.next_branch
            };
            if fall {
                propagate(i - 1);
            }
            let mut branch = row.first_branch;
            while branch != END {
                branch = propagate(usize::from(branch));
            }
        }
    }
}

#[cfg(test)]
#[path = "../../tests/interpreter/jit_liveness.rs"]
mod tests;
