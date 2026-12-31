//! A private one-field sum may be populated along different acyclic paths.
//! The graph has no register writes. Until Ret, only the fresh shell's
//! field can change, so each incoming register still denotes its entry
//! version. At a join the chosen source travels with the selected edge.
use super::{Instruction as I, Maybe, Reg, Value, decode_instruction};
use verum_common::List;

const LIMIT: usize = 16;

pub(super) struct Choice(Box<[Step]>);

#[derive(Clone, Copy)]
enum Step {
    Test { cond: Reg, next: [u8; 2] },
    Set { src: Reg, next: u8 },
    Jump(u8),
    Return,
}

#[derive(Default)]
struct Work {
    pending: [(usize, bool); LIMIT],
    len: usize,
}

impl Work {
    // A shared suffix must be reached with the same initialization state.
    // The actual source register may differ on each incoming edge.
    fn add(&mut self, pc: usize, initialized: bool) -> Maybe<u8> {
        if let Some(i) = self.pending[..self.len]
            .iter()
            .position(|&(at, _)| at == pc)
        {
            return (self.pending[i].1 == initialized).then_some(i as u8);
        }
        let index = self.len;
        *self.pending.get_mut(index)? = (pc, initialized);
        self.len += 1;
        Some(index as u8)
    }
}

impl Choice {
    // private_slots already checked all register and branch boundaries in
    // this wire body. Keep both successors and refuse even a cold bad arm.
    #[cold]
    pub(super) fn lower(body: &[u8], start: usize, shell: Reg) -> Maybe<Self> {
        let mut work = Work::default();
        work.add(start, false)?;
        let mut steps = List::new();
        while steps.len() < work.len {
            let (mut pc, initialized) = work.pending[steps.len()];
            let op = decode_instruction(body, &mut pc).ok()?;
            let forward = |offset: i32| pc.checked_add(usize::try_from(offset).ok()?);
            let step = match op {
                I::JmpIf { cond, offset } | I::JmpNot { cond, offset } if cond != shell => {
                    let fallthrough = work.add(pc, initialized)?;
                    let jump = work.add(forward(offset)?, initialized)?;
                    let next = if matches!(op, I::JmpIf { .. }) {
                        [fallthrough, jump]
                    } else {
                        [jump, fallthrough]
                    };
                    Step::Test { cond, next }
                }
                I::Jmp { offset } => Step::Jump(work.add(forward(offset)?, initialized)?),
                I::SetVariantData {
                    variant,
                    field: 0,
                    value,
                } if !initialized && variant == shell && value != shell => Step::Set {
                    src: value,
                    next: work.add(pc, true)?,
                },
                I::Ret { value } if initialized && value == shell => Step::Return,
                _ => return None,
            };
            steps.push(step);
        }
        Some(Self(steps.into_boxed_slice()))
    }

    // Count the exact suffix including Ret. No writes, guest allocation or
    // dispatch until the ordinary projection and budget guards all succeed.
    pub(super) fn select(&self, read: impl Fn(Reg) -> Maybe<Value>) -> Maybe<(Reg, u64)> {
        let mut index = 0u8;
        let mut field = None;
        for distance in 1..=self.0.len() {
            index = match *self.0.get(usize::from(index))? {
                Step::Test { cond, next } => next[usize::from(read(cond)?.try_as_bool()?)],
                Step::Jump(next) => next,
                Step::Set { src, next } => {
                    field = Some(src);
                    next
                }
                Step::Return => return Some((field?, distance as u64)),
            };
        }
        None
    }
}
