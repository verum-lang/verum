//! Provenance of fresh packed allocations at a range projection. An element
//! view can modify the elements but cannot replace the source array's storage.
use super::InstructionFlow;
use crate::llvm::Result;
use crate::llvm::array_storage::operands::{Assignment, Operands};
use verum_common::{List, Map, Maybe, Set};
use verum_vbc::{
    array_storage::{ArrayResultFact, ArrayResultFacts},
    instruction::{CbgrSubOpcode, Instruction as I, MemSubOpcode, Reg},
};

/// Bits identify allocation instructions. A register can refer to multiple
/// producers after a join. Only a live producer shared by every predecessor
/// authorizes a projection. Possible aliases still invalidate it on release.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Origins {
    possible: u16,
    exact: u16,
}

type Slots = Map<Reg, Origins>;

fn invalidate(slots: &mut Slots, released: u16) {
    if released != 0 {
        for origin in slots.values_mut() {
            if origin.exact & released != 0 {
                origin.exact = 0;
            }
        }
    }
}

fn merge(previous: &mut Slots, incoming: &Slots) -> bool {
    let mut changed = false;
    for (register, prior) in previous.iter_mut() {
        let other = incoming.get(register).copied().unwrap_or_default();
        let new = Origins {
            possible: prior.possible | other.possible,
            exact: prior.exact & other.exact,
        };
        changed |= new != *prior;
        *prior = new;
    }
    for (&register, origin) in incoming {
        if !previous.contains_key(&register) {
            previous.insert(
                register,
                Origins {
                    possible: origin.possible,
                    exact: 0,
                },
            );
            changed = true;
        }
    }
    changed
}

impl InstructionFlow {
    /// An entry with unknown geometry records a possible packed input and
    /// prevents a List or raw-stride fallback at that instruction.
    pub(in crate::llvm) fn packed_projections(
        &self,
        body: &[I],
    ) -> Result<Map<usize, (Reg, Maybe<ArrayResultFact>)>> {
        let mut inputs = Map::new();
        if body.len() > 4096 || !body.iter().any(|op| matches!(op, I::CbgrExtended { sub_op, .. }
            if CbgrSubOpcode::from_byte(*sub_op) == Some(CbgrSubOpcode::RefSlice)))
            || !body.iter().any(|op| matches!(op, I::MemExtended { sub_op, .. }
                if matches!(MemSubOpcode::from_byte(*sub_op), Some(MemSubOpcode::NewByteArray | MemSubOpcode::NewTypedArray)))) {
            return Ok(inputs);
        }
        let mut operations = List::with_capacity(body.len());
        let mut allocations = Map::new();
        let mut shapes = List::new();
        let mut exposed = Set::new();
        let mut local = ArrayResultFacts::default();
        let cleanups = super::unwind_cleanup_ranges(body);
        for (pc, op) in body.iter().enumerate() {
            if !self.reachable[pc] {
                operations.push(Operands::default());
                continue;
            }
            // A compiler cleanup ends in rethrow and has no normal successor.
            // Its exception edge cannot carry a stale allocation into a later
            // projection. A general recovery body still needs its own proof.
            let cleanup_control = match op {
                I::TryBegin { handler_offset } => pc.checked_add_signed(*handler_offset as isize)
                    .is_some_and(|handler| cleanups.contains_key(&handler)),
                I::TryEnd | I::RethrowException => !cleanups.is_empty(),
                _ => false,
            };
            let Some(operands) = (if cleanup_control { Some(Operands::default()) } else { Operands::decode(op) }) else {
                return Ok(inputs);
            };
            if self.starts.binary_search(&pc).is_ok() {
                local.clear();
            }
            local.observe(op);
            if let Assignment::Allocate(dst) = operands.assignment {
                if shapes.len() >= u16::BITS as usize {
                    return Ok(inputs);
                }
                allocations.insert(pc, 1u16 << shapes.len());
                shapes.push(local.get(dst));
            }
            if operands.takes_places {
                exposed.extend(operands.escapes.iter().copied());
            }
            operations.push(operands);
        }
        self.propagate(
            body,
            Slots::new(),
            &Slots::new(),
            |block, slots| {
                for pc in block {
                    let op = &operations[pc];
                    if let Some(source) = op.projection {
                        if let Some(origin) = slots.get(&source) {
                            let shape = origin.exact.checked_ilog2()
                                .and_then(|site| shapes[site as usize]);
                            inputs.insert(pc, (source, shape));
                        } else {
                            inputs.remove(&pc);
                        }
                    }
                    let released = op
                        .escapes
                        .iter()
                        .filter_map(|r| slots.get(r))
                        .fold(0, |mask, origin| mask | origin.possible);
                    invalidate(slots, released);
                    let (dst, value) = match op.assignment {
                        Assignment::None => continue,
                        Assignment::OverwriteRange(range) => {
                            for dst in range.iter() { slots.remove(&dst); }
                            continue;
                        }
                        Assignment::Overwrite(dst) => (dst, Origins::default()),
                        Assignment::Move(dst, src) => {
                            (dst, slots.get(&src).copied().unwrap_or_default())
                        }
                        Assignment::Allocate(dst) => {
                            let bit = allocations[&pc];
                            // A loop can execute this site again. Only the new
                            // handle is definitely the current live incarnation.
                            invalidate(slots, bit);
                            (
                                dst,
                                Origins {
                                    possible: bit,
                                    exact: bit,
                                },
                            )
                        }
                    };
                    if value.possible == 0 {
                        slots.remove(&dst);
                    } else {
                        slots.insert(dst, value);
                        if exposed.contains(&dst) {
                            invalidate(slots, value.possible);
                        }
                    }
                }
            },
            merge,
        )?;
        Ok(inputs)
    }
}
