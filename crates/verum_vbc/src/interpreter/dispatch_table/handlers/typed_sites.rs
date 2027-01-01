//! Link immutable operands to the verified image, never to a runtime value.
//! A site identifies the first operand after the extended opcode. One visit
//! uses the ordinary decoder and declaration builder. Subsequent visits can
//! enter the same executor with the correct continuation already known.
//! Frame witnesses, storage, callbacks, instruction charges and work budgets
//! remain the responsibility of that executor on every visit.

use super::flat_drop::Prepared;
use crate::{
    copy_plan::{CopyNode, CopyPlan},
    instruction::Reg,
    interpreter::{state::InterpreterState, transient},
    module::FunctionId,
};
use verum_common::{List, Maybe, Shared};

// A collision only removes a prediction. Unlike a dense decoded image this
// storage does not scale with the number of imported functions or wire bytes.
const CAPACITY: usize = 256;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Site {
    function: FunctionId,
    operands: u32,
}

#[derive(Clone)]
pub(super) enum Action {
    Retire { reference: bool },
    RetireArray { length: u64 },
    Text,
    Destroy(Shared<Prepared>),
    GenericDrop(Shared<crate::types::TypeRef>),
    CopyText { dst: Reg },
    Copy { dst: Reg, plan: Shared<CopyPlan> },
    GenericCopy { dst: Reg, template: Shared<crate::types::TypeRef> },
    CallWitness(std::sync::Arc<[crate::types::TypeRef]>),
}

struct Entry {
    site: Site,
    next: u32,
    src: Reg,
    action: Action,
}

#[derive(Default)]
pub(in crate::interpreter) struct Table {
    slots: List<Maybe<Entry>>,
}

impl Site {
    #[inline]
    pub(super) fn current(state: &InterpreterState) -> Maybe<Self> {
        let f = state.call_stack.current()?;
        // The image admission holds a weak identity and resets this table
        // on replacement. An inner payload has its own visible byte range.
        if f.operand_end != u32::MAX
            || !f.parameter_convention_checked
            || !transient::verified_entry(state, f.function)
        {
            return None;
        }
        Some(Self {
            function: f.function,
            operands: f.pc,
        })
    }

    fn slot(self) -> usize {
        (self.function.0.wrapping_mul(31) ^ self.operands ^ (self.operands >> 8)) as usize
            % CAPACITY
    }

    #[inline]
    pub(super) fn lookup(self, state: &InterpreterState) -> Maybe<(u32, Reg, Action)> {
        let entry = state.transient.typed.slots.get(self.slot())?.as_ref()?;
        (entry.site == self).then(|| (entry.next, entry.src, entry.action.clone()))
    }

    pub(super) fn link(self, state: &mut InterpreterState, src: Reg, action: Action) {
        let next = state.pc();
        let slots = &mut state.transient.typed.slots;
        if slots.is_empty() {
            slots.resize_with(CAPACITY, || None);
        }
        slots[self.slot()] = Some(Entry {
            site: self,
            next,
            src,
            action,
        });
    }
}

/// Bound retained edges as well as nodes. A single variant may carry a
/// large field list. Callable and shared nodes can retain arbitrary type
/// arguments or forwarding evidence, so they keep the ordinary path.
pub(super) fn compact(plan: &CopyPlan) -> bool {
    let mut remaining = 64usize;
    if plan.nodes.capacity() > remaining {
        return false;
    }
    remaining -= plan.nodes.capacity();
    for node in &plan.nodes {
        let edges = match node {
            CopyNode::Record { fields, .. } => fields.capacity(),
            CopyNode::Sum { variants, .. } => {
                if variants.capacity() > remaining {
                    return false;
                }
                variants.iter().fold(variants.capacity(), |n, (_, fields)| {
                    n.saturating_add(fields.capacity())
                })
            }
            CopyNode::Callable(_) | CopyNode::Shared { .. } => return false,
            CopyNode::Identity
            | CopyNode::Text
            | CopyNode::TensorStorage
            | CopyNode::Alias(_)
            | CopyNode::List { .. }
            | CopyNode::Map { .. }
            | CopyNode::Deque { .. }
            | CopyNode::Array { .. } => 0,
        };
        if edges > remaining {
            return false;
        }
        remaining -= edges;
    }
    true
}
