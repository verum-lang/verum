//! Close ordinary read-only call obligations with the same forward
//! analysis as the descriptor issuer. An edge promises an integer result
//! only provisionally: no plan is installed until every reachable body
//! proves this promise. Increasing depth also rejects recursive promises.
use super::super::Step;
use super::{Fact, FunctionId, List, Maybe, Row, VbcModule, ViewPlan, WIDTH};

pub(super) const DEPTH: u8 = 8;
const MAX_FRAMES: usize = 16;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Frame {
    pub id: FunctionId,
    pub depth: u8,
    pub window: u16,
}

impl Frame {
    pub fn owner(id: FunctionId) -> Self {
        Self {
            id,
            depth: 0,
            window: 0,
        }
    }
}

#[derive(Default)]
pub(super) struct Readers {
    frames: List<Frame>,
    cursor: usize,
}

impl Readers {
    pub fn next(&mut self) -> Maybe<Frame> {
        let frame = *self.frames.get(self.cursor)?;
        self.cursor += 1;
        Some(frame)
    }

    pub fn call(
        &mut self,
        module: &VbcModule,
        parent: Frame,
        plan: &mut ViewPlan,
        target: u32,
        step: &Step,
        row: &Row,
    ) -> Maybe<Fact> {
        let args = step.args?;
        let first = usize::from(args.start.0);
        let values = row.get(first..first + usize::from(args.count))?;
        if !values.iter().any(|v| v.owned()) {
            return Some(Fact::Unknown);
        }
        // A dynamic or intercepted call revokes the active loan before
        // the handler reads any arguments. Only a cached direct body can
        // discharge this exact edge, including on a cold backedge.
        if parent.depth >= DEPTH
            || !matches!(values.first(), Some(Fact::View(_)))
            || values[1..].iter().any(|v| *v != Fact::Int)
        {
            return None;
        }
        let id = module.resolve_band_id(target).unwrap_or(FunctionId(target));
        let f = module.get_function(id)?;
        if f.id != id
            || f.is_generator
            || f.closure_capture_count.is_some()
            || !f.contexts.is_empty()
            || f.requires_intrinsic_implementation()
            || f.params.len() != values.len()
            || usize::from(f.register_count) > WIDTH
        {
            return None;
        }
        let frame = Frame {
            id,
            depth: parent.depth + 1,
            window: parent.window.checked_add(f.register_count)?,
        };
        if !self.frames.contains(&frame) {
            if self.frames.len() >= MAX_FRAMES {
                return None;
            }
            self.frames.push(frame);
            plan.reader_window = plan.reader_window.max(frame.window);
            plan.reader_depth = plan.reader_depth.max(frame.depth);
        }
        Some(Fact::Int)
    }
}
