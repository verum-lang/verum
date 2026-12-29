//! A selected call proves a result layout, not freshness or permission to
//! write. Keep only read-only paths up to the next possible publication,
//! release or reentry. The emitter must still seal the call and check bounds.
use super::InstructionFlow;
use crate::llvm::{
    Result,
    array_storage::{SELECTION_LIMIT, SelectedContainer, operands::Operands},
};
use verum_common::{Map, Maybe, Set};
use verum_vbc::{
    array_storage::ArrayResultFact,
    instruction::{Instruction as I, Reg},
};

const SLOT_LIMIT: usize = 64;

/// One reaching definition. Another call always ends this interval, even if
/// both calls select the same producer. A move may expose a second name for
/// the result on only one predecessor. It still cannot be a read destination.
#[derive(Clone)]
struct Owner {
    site: usize,
    definite: Set<Reg>,
    possible: Set<Reg>,
    integers: Set<Reg>,
    booleans: Set<Reg>,
    require_words: Set<usize>,
}

impl Owner {
    fn new(site: usize, dst: Reg) -> Self {
        Self {
            site,
            definite: Set::from_iter([dst]),
            possible: Set::from_iter([dst]),
            integers: Set::new(),
            booleans: Set::new(),
            require_words: Set::new(),
        }
    }

    fn advance(&mut self, op: &I, exposed: &Set<Reg>, calls: &Set<(Reg, usize)>) -> bool {
        // A former direct argument can become a scratch scalar only if all
        // reaching calls actually passed words. Other place exposures, alias
        // writes, and possibly owned output words are not covered.
        let (dst, integer, boolean) = match *op {
            I::Mov { dst, src } if dst == src => return true,
            I::Mov { dst, src } => (
                dst,
                self.integers.contains(&src),
                self.booleans.contains(&src),
            ),
            I::LoadI { dst, .. } | I::LoadSmallI { dst, .. } => (dst, true, false),
            I::LoadTrue { dst } | I::LoadFalse { dst } => (dst, false, true),
            I::LoadUnit { dst } => (dst, false, false),
            I::GetE { arr, idx, dst }
                if self.definite.contains(&arr) && self.integers.contains(&idx) =>
            {
                (dst, false, false)
            }
            I::CmpI { dst, a, b, .. } | I::CmpU { dst, a, b, .. }
                if ![a, b].iter().any(|r| self.possible.contains(r)) =>
            {
                (dst, false, true)
            }
            I::JmpIf { cond, .. } | I::JmpNot { cond, .. } => {
                return !self.possible.contains(&cond);
            }
            I::Jmp { .. } | I::Nop | I::TryBegin { .. } | I::TryEnd => return true,
            _ => return false,
        };
        if self.possible.contains(&dst) || exposed.contains(&dst) {
            return false;
        }
        for &(slot, pc) in calls {
            if slot == dst && pc != self.site {
                if !(integer || boolean) {
                    return false;
                }
                self.require_words.insert(pc);
            }
        }
        if let I::Mov { src, .. } = op
            && self.possible.contains(src)
        {
            self.possible.insert(dst);
            if self.definite.contains(src) {
                self.definite.insert(dst);
            }
        }
        self.integers.remove(&dst);
        self.booleans.remove(&dst);
        if integer {
            self.integers.insert(dst);
        }
        if boolean {
            self.booleans.insert(dst);
        }
        self.possible.len() <= SLOT_LIMIT && self.integers.len() + self.booleans.len() <= SLOT_LIMIT
    }

    fn counts(&self) -> [usize; 5] {
        [
            self.definite.len(),
            self.possible.len(),
            self.integers.len(),
            self.booleans.len(),
            self.require_words.len(),
        ]
    }
}

#[derive(Clone, Default)]
struct State {
    // Explicit address exposure is permanent. A direct call additionally
    // carries its site, so the actual ABI can be checked after emission.
    exposed: Set<Reg>,
    calls: Set<(Reg, usize)>,
    owner: Maybe<Owner>,
}

fn merge(prior: &mut Maybe<State>, incoming: &Maybe<State>) -> bool {
    let Some(left) = prior else { return false };
    let Some(right) = incoming else {
        *prior = None;
        return true;
    };
    let old = left.exposed.len() + left.calls.len();
    left.exposed.extend(right.exposed.iter().copied());
    left.calls.extend(right.calls.iter().copied());
    let now = left.exposed.len() + left.calls.len();
    if now > SLOT_LIMIT {
        *prior = None;
        return true;
    }
    let Some(a) = &mut left.owner else {
        return old != now;
    };
    let Some(b) = right.owner.as_ref().filter(|b| b.site == a.site) else {
        left.owner = None;
        return true;
    };
    let counts = a.counts();
    a.definite.retain(|reg| b.definite.contains(reg));
    a.possible.extend(b.possible.iter().copied());
    a.integers.retain(|reg| b.integers.contains(reg));
    a.booleans.retain(|reg| b.booleans.contains(reg));
    a.require_words.extend(b.require_words.iter().copied());
    if a.definite.is_empty() || a.possible.len() > SLOT_LIMIT {
        left.owner = None;
        return true;
    }
    old != now || counts != a.counts()
}

// Before the issuing call we only need to classify possible register
// address publication. A bounded set of non-addressing instructions needs
// no alias transfer, but they are still barriers inside the read interval.
pub(super) fn place_roles(op: &I) -> Maybe<Operands> {
    use verum_vbc::{encoding::decode_reg, instruction::TextSubOpcode};
    match op {
        I::TryBegin { .. } | I::TryEnd | I::DebugPrint { .. } | I::Concat { .. } => {
            Some(Operands::default())
        }
        I::TextExtended { sub_op, operands }
            if matches!(
                TextSubOpcode::from_byte(*sub_op)?,
                TextSubOpcode::IntToText | TextSubOpcode::UIntToText | TextSubOpcode::FloatToText
            ) =>
        {
            let mut cursor = 0;
            decode_reg(operands, &mut cursor).ok()?;
            decode_reg(operands, &mut cursor).ok()?;
            (cursor == operands.len()).then(Operands::default)
        }
        _ => Operands::decode(op),
    }
}

fn transfer(
    state: &mut Maybe<State>,
    pc: usize,
    op: &I,
    producers: &Set<usize>,
) -> Maybe<(Reg, usize)> {
    let active = state.as_mut()?;
    let Some(roles) = place_roles(op) else {
        *state = None;
        return None;
    };
    if let I::Call { dst, .. } = op {
        active.owner = (producers.contains(&pc)
            && !active.exposed.contains(dst)
            && !active.calls.iter().any(|(slot, _)| slot == dst))
        .then(|| Owner::new(pc, *dst));
        active
            .calls
            .extend(roles.escapes.into_iter().map(|slot| (slot, pc)));
    } else if roles.takes_places {
        active.exposed.extend(roles.escapes);
    }
    if active.exposed.len() + active.calls.len() > SLOT_LIMIT {
        *state = None;
        return None;
    }
    if matches!(op, I::Call { .. }) {
        return None;
    }
    let owner = active.owner.as_mut()?;
    if !owner.advance(op, &active.exposed, &active.calls) {
        active.owner = None;
        return None;
    }
    match op {
        I::GetE { arr, .. } if owner.site < pc => Some((*arr, owner.site)),
        _ => None,
    }
}

#[derive(Default)]
pub(in crate::llvm) struct ReadSites {
    pub(in crate::llvm) repeated: Map<usize, (Reg, crate::llvm::array_storage::private_reads::Repeat)>,
    pub(in crate::llvm) checked_slots: Set<(usize, Reg)>,
    pub(in crate::llvm) indices: Map<usize, crate::llvm::array_storage::private_reads::Index>,
    pub(in crate::llvm) identities: Set<usize>,
    pub(in crate::llvm) reads: Map<usize, (Reg, usize)>,
    pub(in crate::llvm) requires: Map<usize, Set<usize>>,
}

impl InstructionFlow {
    pub(in crate::llvm) fn selected_list_read_sites(
        &self,
        body: &[I],
        selected: impl Fn(u32, u8) -> Maybe<SelectedContainer>,
    ) -> Result<ReadSites> {
        let mut reads = ReadSites::default();
        if body.is_empty()
            || body.len() > SELECTION_LIMIT
            || !body.iter().any(|op| matches!(op, I::GetE { .. }))
        {
            return Ok(reads);
        }
        let producers = Set::from_iter(body.iter().enumerate().filter_map(|(pc, op)| {
            let I::Call { func_id, args, .. } = op else {
                return None;
            };
            if !self.reachable[pc] || Operands::decode(op).is_none() {
                return None;
            }
            matches!(
                selected(*func_id, args.count),
                Some(SelectedContainer::Array(ArrayResultFact::List))
            )
            .then_some(pc)
        }));
        if producers.is_empty() {
            return Ok(reads);
        }
        // A handler may resume from any throwing operation in the protected
        // region. Do not import either the producer or an unexposed-place claim.
        let entries = self.propagate_inputs(
            body,
            Some(State::default()),
            &None,
            |block, state| {
                for pc in block {
                    transfer(state, pc, &body[pc], &producers);
                }
            },
            merge,
        )?;
        // No publication on an intermediate visit. A single bad backedge can
        // revoke a previously successful read at the top of a loop.
        for (block, entry) in entries.into_iter().enumerate() {
            let Some(mut state) = entry else { continue };
            for pc in self.reachable_block(block, body.len()) {
                if let Some(fact) = transfer(&mut state, pc, &body[pc], &producers) {
                    reads.reads.insert(pc, fact);
                    if let Some(owner) = state.as_ref().and_then(|s| s.owner.as_ref())
                        && !owner.require_words.is_empty()
                    {
                        reads.requires.insert(pc, owner.require_words.clone());
                    }
                }
            }
        }
        Ok(reads)
    }
}
