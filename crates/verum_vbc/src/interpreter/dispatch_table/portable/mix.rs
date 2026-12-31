//! A physical dispatch may contain many operations. Charge only completed
//! work, then merge once per productive visit into the bounded heap census.
use super::{Progress, plan::Op};
use crate::{interpreter::heap::Heap, module::FunctionId};

#[derive(Default)]
pub(super) struct Mix {
    moves: u32,
    loads: u32,
    arithmetic: u32,
    comparisons: u32,
    branches: u32,
    reads: u32,
    stores: u32,
    clones: u32,
    drops: u32,
    nops: u32,
    pub(super) blocks: u32,
    pub(super) block_steps: u32,
    pub(super) actions: u32,
    pub(super) outputs: u32,
}

impl Mix {
    pub(super) fn commit_block(&mut self, ops: &[Op], actions: usize, outputs: usize) {
        self.blocks += 1;
        self.block_steps += ops.len() as u32;
        self.actions += actions as u32;
        self.outputs += outputs as u32;
        for &op in ops {
            self.complete(op);
        }
    }

    #[inline]
    pub(super) fn complete(&mut self, op: Op) {
        // A visit is bounded by MAX_STEPS, including backedges.
        const { assert!(super::MAX_STEPS <= u32::MAX as u64) }
        let count = match op {
            Op::Exit => return,
            Op::Nop => &mut self.nops,
            Op::Mov { .. } => &mut self.moves,
            Op::Load { .. } => &mut self.loads,
            Op::UnaryI { .. }
            | Op::BinaryI { .. }
            | Op::BinaryF { .. }
            | Op::SqrtF64 { .. }
            | Op::AbsF { .. } => &mut self.arithmetic,
            Op::CmpI { .. } | Op::CmpF { .. } => &mut self.comparisons,
            Op::Branch { .. } | Op::Jump { .. } | Op::JmpCmp { .. } => &mut self.branches,
            Op::GetE { .. } | Op::Project { .. } | Op::ReadProjected { .. } => &mut self.reads,
            Op::SetE { .. } => &mut self.stores,
            Op::CloneTyped { .. } => &mut self.clones,
            Op::DropTyped { .. } => &mut self.drops,
        };
        *count += 1;
    }
}

impl Progress {
    pub(super) fn record(&self, heap: &mut Heap, id: FunctionId, pc: u32) {
        let m = &self.mix;
        let counts = [
            ("portable_move", m.moves),
            ("portable_load", m.loads),
            ("portable_arithmetic", m.arithmetic),
            ("portable_compare", m.comparisons),
            ("portable_branch", m.branches),
            ("portable_get", m.reads),
            ("portable_set", m.stores),
            ("portable_clone", m.clones),
            ("portable_drop", m.drops),
            ("portable_nop", m.nops),
        ];
        debug_assert_eq!(
            counts.iter().map(|&(_, n)| n as usize).sum::<usize>(),
            self.steps
        );
        heap.record_probe(id, pc, id, "portable_steps", self.steps as u64);
        heap.record_probe(id, pc, id, "portable_visits", 1);
        heap.record_probe(
            id,
            pc,
            id,
            "portable_published_slots",
            u64::from(self.published),
        );
        for (name, n) in counts.into_iter().chain([
            ("portable_blocks", m.blocks),
            ("portable_block_steps", m.block_steps),
            ("portable_actions", m.actions),
            ("portable_outputs", m.outputs),
        ]) {
            if n != 0 {
                heap.record_probe(id, pc, id, name, u64::from(n));
            }
        }
    }
}
