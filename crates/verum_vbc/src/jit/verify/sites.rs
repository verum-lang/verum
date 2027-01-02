//! Atomic native operations discovered before the OSR interval walk.
//! A wire instruction belongs to at most one operation. All members of a
//! witnessed call refer to the same checked target and recovery points.
use super::{MAX_JIT_INSTRUCTIONS, OsrDirectMethodSite, Reg};
use verum_common::List;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Step {
    Plain,
    Borrow,
    Check,
    Deref(Reg),
    Receiver(u16),
    Witness(u16),
    Call(u16),
}

impl Step {
    pub(super) fn is_method(self) -> bool {
        matches!(self, Self::Receiver(_) | Self::Witness(_) | Self::Call(_))
    }
}

// Each entry requires at least one distinct instruction in this function.
const _: () = assert!(MAX_JIT_INSTRUCTIONS <= u16::MAX as usize);

pub(super) struct Sites {
    len: usize,
    steps: List<Step>,
    methods: List<OsrDirectMethodSite>,
}

impl Sites {
    pub(super) fn new(len: usize) -> Self {
        Self {
            len,
            steps: List::new(),
            methods: List::new(),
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
        let steps = &mut self.steps_mut()[site.resume_idx..=site.call_idx];
        debug_assert!(steps.iter().all(|s| *s == Step::Plain));
        debug_assert_eq!(steps.len(), usize::from(site.entry.step_count));
        let sequence = [Step::Receiver(id), Step::Witness(id), Step::Call(id)];
        steps.copy_from_slice(&sequence[sequence.len() - steps.len()..]);
        self.methods.push(site);
    }

    #[inline]
    pub(super) fn at(&self, index: usize) -> Step {
        self.steps.get(index).copied().unwrap_or(Step::Plain)
    }

    /// Includes the setup instructions, for interval admission only.
    pub(super) fn method(&self, index: usize) -> Option<&OsrDirectMethodSite> {
        match self.at(index) {
            Step::Receiver(id) | Step::Witness(id) | Step::Call(id) => {
                Some(&self.methods[usize::from(id)])
            }
            _ => None,
        }
    }

    /// Only the terminal instruction may publish the call.
    pub(super) fn call(&self, index: usize) -> Option<&OsrDirectMethodSite> {
        let Step::Call(id) = self.at(index) else {
            return None;
        };
        Some(&self.methods[usize::from(id)])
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
                    (begin, i + 1)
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
