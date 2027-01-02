//! Atomic native operations discovered before the OSR interval walk.
//! A wire instruction belongs to at most one operation. All members of a
//! witnessed call refer to the same checked target and recovery points.
use super::{MAX_JIT_INSTRUCTIONS, OsrDirectMethodSite, Reg};
use verum_common::List;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct OsrRefCallSite {
    pub ref_idx: usize,
    pub call_idx: usize,
    pub owner_reg: Reg,
    pub ref_pc: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Step {
    Plain,
    Borrow,
    Check,
    Deref(Reg),
    Receiver(u16),
    Witness(u16),
    /// Interior setup instruction of a fused direct-method sequence (emits no code).
    FusedSetup(u16),
    Call(u16),
    /// Trailing elided instruction absorbed into a fused direct-method call (emits no code).
    FusedTail(u16),
    /// Leading non-escaping `Ref` of an atomic `Ref + [Mov] + Call` to a borrowed-owner native callee.
    RefCallBorrow(u16),
    /// Optional intermediate `Mov` of an atomic `Ref + Mov + Call` sequence.
    RefCallMov(u16),
    /// Terminal `Call` of an atomic `Ref + [Mov] + Call` sequence.
    RefCall(u16),
}

impl Step {
    pub(super) fn is_method(self) -> bool {
        matches!(
            self,
            Self::Receiver(_)
                | Self::Witness(_)
                | Self::FusedSetup(_)
                | Self::Call(_)
                | Self::FusedTail(_)
        )
    }

    pub(super) fn is_ref_call(self) -> bool {
        matches!(
            self,
            Self::RefCallBorrow(_) | Self::RefCallMov(_) | Self::RefCall(_)
        )
    }
}

// Each entry requires at least one distinct instruction in this function.
const _: () = assert!(MAX_JIT_INSTRUCTIONS <= u16::MAX as usize);

pub(super) struct Sites {
    len: usize,
    steps: List<Step>,
    methods: List<OsrDirectMethodSite>,
    ref_calls: List<OsrRefCallSite>,
}

impl Sites {
    pub(super) fn new(len: usize) -> Self {
        Self {
            len,
            steps: List::new(),
            methods: List::new(),
            ref_calls: List::new(),
        }
    }

    // Scalar and portable bodies do not need a table.
    fn steps_mut(&mut self) -> &mut [Step] {
        if self.steps.is_empty() {
            self.steps.resize(self.len, Step::Plain);
        }
        self.steps.as_mut_slice()
    }

    pub(super) fn record_borrow(&mut self, index: usize, src: Reg) {
        let steps = &mut self.steps_mut()[index..index + 3];
        debug_assert!(steps.iter().all(|s| *s == Step::Plain));
        steps.copy_from_slice(&[Step::Borrow, Step::Check, Step::Deref(src)]);
    }

    pub(super) fn record_method(&mut self, site: OsrDirectMethodSite) {
        debug_assert!(self.methods.len() < self.len && self.len <= MAX_JIT_INSTRUCTIONS);
        let id = self.methods.len() as u16;
        let is_insert = matches!(
            site.entry.kind,
            crate::interpreter::dispatch_table::handlers::map_probe::DirectMethodKind::MapInsert { .. }
        );
        let steps = &mut self.steps_mut()[site.resume_idx..=site.end_idx];
        debug_assert!(steps.iter().all(|s| *s == Step::Plain));
        for (offset, slot) in steps.iter_mut().enumerate() {
            let full_idx = site.resume_idx + offset;
            *slot = if full_idx == site.call_idx {
                Step::Call(id)
            } else if full_idx > site.call_idx {
                Step::FusedTail(id)
            } else if offset == 0 && is_insert {
                Step::Receiver(id)
            } else if full_idx + 1 == site.call_idx {
                Step::Witness(id)
            } else {
                Step::FusedSetup(id)
            };
        }
        self.methods.push(site);
    }

    pub(super) fn record_ref_call(&mut self, site: OsrRefCallSite) {
        debug_assert!(self.ref_calls.len() < self.len && self.len <= MAX_JIT_INSTRUCTIONS);
        debug_assert!(site.call_idx > site.ref_idx && site.call_idx - site.ref_idx <= 2);
        let id = self.ref_calls.len() as u16;
        let steps = &mut self.steps_mut()[site.ref_idx..=site.call_idx];
        debug_assert!(steps.iter().all(|s| *s == Step::Plain));
        steps[0] = Step::RefCallBorrow(id);
        if site.call_idx - site.ref_idx == 2 {
            steps[1] = Step::RefCallMov(id);
            steps[2] = Step::RefCall(id);
        } else {
            steps[1] = Step::RefCall(id);
        }
        self.ref_calls.push(site);
    }

    #[inline]
    pub(super) fn at(&self, index: usize) -> Step {
        self.steps.get(index).copied().unwrap_or(Step::Plain)
    }

    /// Includes the setup and fused tail instructions, for interval admission only.
    pub(super) fn method(&self, index: usize) -> Option<&OsrDirectMethodSite> {
        match self.at(index) {
            Step::Receiver(id)
            | Step::Witness(id)
            | Step::FusedSetup(id)
            | Step::Call(id)
            | Step::FusedTail(id) => Some(&self.methods[usize::from(id)]),
            _ => None,
        }
    }

    /// Only the terminal call instruction may publish the call.
    pub(super) fn call(&self, index: usize) -> Option<&OsrDirectMethodSite> {
        let Step::Call(id) = self.at(index) else {
            return None;
        };
        Some(&self.methods[usize::from(id)])
    }

    /// Includes `Ref`, optional `Mov`, and `Call` members, for interval admission.
    pub(super) fn ref_call_site(&self, index: usize) -> Option<&OsrRefCallSite> {
        match self.at(index) {
            Step::RefCallBorrow(id) | Step::RefCallMov(id) | Step::RefCall(id) => {
                Some(&self.ref_calls[usize::from(id)])
            }
            _ => None,
        }
    }

    /// Only the terminal `Call` instruction publishes the bridged ref-owner call.
    pub(super) fn ref_call(&self, index: usize) -> Option<&OsrRefCallSite> {
        let Step::RefCall(id) = self.at(index) else {
            return None;
        };
        Some(&self.ref_calls[usize::from(id)])
    }

    /// A cold member makes its entire operation a barrier. Membership at
    /// the edges of a truncated interval is checked during admission.
    pub(super) fn demote(&self, start: usize, cold: &mut [bool]) -> bool {
        let Some(steps) = self.steps.as_slice().get(start..start + cold.len()) else {
            return false;
        };
        let mut changed = false;
        for (i, step) in steps.iter().enumerate() {
            let (begin, end) = match *step {
                Step::Borrow => (i, i + 3),
                Step::Call(id) => {
                    let site = &self.methods[usize::from(id)];
                    let Some(begin) = site.resume_idx.checked_sub(start) else {
                        continue;
                    };
                    let Some(end) = site.end_idx.checked_sub(start).map(|e| e + 1) else {
                        continue;
                    };
                    (begin, end)
                }
                Step::RefCall(id) => {
                    let site = &self.ref_calls[usize::from(id)];
                    let Some(begin) = site.ref_idx.checked_sub(start) else {
                        continue;
                    };
                    let Some(end) = site.call_idx.checked_sub(start).map(|e| e + 1) else {
                        continue;
                    };
                    (begin, end)
                }
                _ => continue,
            };
            if let Some(span) = cold.get_mut(begin..end)
                && span.contains(&true)
            {
                span.fill(true);
                changed = true;
            }
        }
        changed
    }
}
