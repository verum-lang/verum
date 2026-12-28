//! A constant-size cursor into a runtime-generated destruction plan.
//!
//! A queue can hold a cursor for every element of a long sequence. Neither
//! copying a subtree nor copying a path per element is bounded by that count.
//! Only declaration data is shared here. The two walks independently check
//! the live value, its extent, tag, generation and the remaining work budget.

use super::{CleanupPlan, WorkPlan};
use std::ptr::NonNull;
use verum_common::Shared;

/// Keep both fields private. All cursors are read-only and every projection
/// is made from a node already owned by the same immutable root.
#[derive(Clone)]
pub(super) struct OwnedPlan {
    root: Shared<CleanupPlan>,
    node: NonNull<CleanupPlan>,
}

impl OwnedPlan {
    pub(super) fn new(plan: CleanupPlan) -> Self {
        let root = Shared::new(plan);
        let node = NonNull::from(&*root);
        Self { root, node }
    }

    pub(super) fn plan(&self) -> &CleanupPlan {
        // SAFETY: new takes the address after placement in stable shared
        // storage. child selects only fields owned transitively by this
        // allocation. No cursor exposes mutable access or the owning handle,
        // so the tree and its buffers never move. Every cursor keeps the
        // root alive and this reference is scoped to the borrow of self.
        unsafe { self.node.as_ref() }
    }

    pub(super) fn child(&self, variant: usize, index: usize) -> Self {
        let child = WorkPlan::at(self.plan(), variant, index);
        Self {
            root: self.root.clone(),
            node: NonNull::from(child),
        }
    }
}
