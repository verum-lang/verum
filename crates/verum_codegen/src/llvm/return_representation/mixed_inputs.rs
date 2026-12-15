//! A mutable place can be replaced and read in one call. Its object must be
//! loaded at the individual observation, including observations after a write.
//! Only exact incoming calls authorize that additional dereference.
use super::{BodyFacts, NativeCallReceipt};
use verum_common::{List, Map, Set};
use verum_llvm::{
    module::Linkage,
    values::{AsValueRef, BasicValue, FunctionValue},
};

/// Keep the physical place on opaque or mutating uses, and load it only at
/// individual object observations with a complete incoming carrier proof.
pub(super) fn observes_mixed(demand: u8) -> bool {
    const OBJECT: u8 = 1;
    const PLACE_OR_OPAQUE: u8 = 2 | 8;
    demand & OBJECT != 0 && demand & PLACE_OR_OPAQUE != 0 && demand & !(OBJECT | PLACE_OR_OPAQUE) == 0
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Incoming {
    Cell { indexed: bool },
    Parameter(usize),
}

/// Every use must be one directly selected call. Taking the address, exposing
/// the function externally, or omitting an edge from the receipts defeats proof.
pub(in crate::llvm) fn all_uses_are_calls(function: FunctionValue<'_>, calls: &Set<usize>) -> bool {
    if !matches!(function.get_linkage(), Linkage::Internal | Linkage::Private) || calls.is_empty() {
        return false;
    }
    let mut next = function
        .as_global_value()
        .as_pointer_value()
        .get_first_use();
    let mut count = 0;
    while let Some(usage) = next {
        count += 1;
        if count > calls.len() || !calls.contains(&(usage.get_user().as_value_ref() as usize)) {
            return false;
        }
        next = usage.get_next_use();
    }
    count == calls.len()
}

/// Compute the direct call sites whose parent cannot be entered. Do this before
/// editing the sealed IR. Removing bodies here would invalidate call receipts.
/// Unrecorded users, escaped addresses, externally visible roots and recursive
/// components stay live. Each recorded edge is removed at most once.
pub(super) fn unreachable_calls<'ctx>(
    calls: impl Iterator<Item = verum_llvm::values::CallSiteValue<'ctx>>,
) -> Set<usize> {
    use verum_llvm::values::InstructionValue;

    let mut parents = Map::new();
    let mut outgoing = Map::<usize, List<(usize, usize)>>::new();
    let mut users = Map::<usize, Set<usize>>::new();
    for call in calls {
        let Some(target) = call.get_called_fn_value() else { continue };
        // SAFETY: The resolved call is a live instruction in this module.
        // The graph is built before any of the planned edits are applied.
        let instruction = unsafe { InstructionValue::new(call.as_value_ref()) };
        let Some(function) = instruction.get_parent().and_then(|block| block.get_parent()) else {
            continue;
        };
        let parent = function.as_value_ref() as usize;
        let callee = target.as_value_ref() as usize;
        let site = call.as_value_ref() as usize;
        parents.insert(parent, function);
        if users.entry(callee).or_default().insert(site) {
            outgoing.entry(parent).or_default().push((site, callee));
        }
    }
    let mut pending = List::new();
    let mut remaining = Map::new();
    for (id, function) in parents {
        if !matches!(function.get_linkage(), Linkage::Internal | Linkage::Private) {
            continue;
        }
        if let Some(sites) = users.get(&id) {
            if all_uses_are_calls(function, sites) {
                remaining.insert(id, sites.len());
            }
        } else if function.as_global_value().as_pointer_value().get_first_use().is_none() {
            pending.push(id);
        }
    }
    let mut inactive = Set::new();
    while let Some(id) = pending.pop() {
        if let Some(edges) = outgoing.remove(&id) {
            for (site, target) in edges {
                inactive.insert(site);
                if let Some(left) = remaining.get_mut(&target) {
                    *left -= 1;
                    if *left == 0 {
                        pending.push(target);
                    }
                }
            }
        }
    }
    inactive
}

pub(super) fn resolve(
    calls: &Map<u32, List<(u32, NativeCallReceipt<'_>)>>,
    summaries: &Map<u32, BodyFacts>,
) -> Map<u32, Map<usize, bool>> {
    let mut edges = Map::<_, List<_>>::new();
    for (&caller, receipts) in calls {
        for (target, receipt) in receipts {
            if summaries
                .get(target)
                .is_some_and(|body| body.parameter_uses.iter().copied().any(observes_mixed))
            {
                edges.entry(*target).or_default().push((caller, receipt));
            }
        }
    }
    if edges.is_empty() {
        return Map::new();
    }
    let inactive = unreachable_calls(calls.values().flatten().map(|(_, receipt)| receipt.call));
    let mut requirements = Map::new();
    let mut budget = 1_000_000;
    for (target, mut entries) in edges {
        let Some(function) = entries[0].1.call.get_called_fn_value() else {
            continue;
        };
        let users = entries
            .iter()
            .map(|(_, r)| r.call.as_value_ref() as usize)
            .collect();
        if !all_uses_are_calls(function, &users) {
            continue;
        }
        // Verify completeness against every use before discounting any edge.
        // Dead-only inputs cannot establish an incoming representation.
        entries.retain(|(_, receipt)| !inactive.contains(&(receipt.call.as_value_ref() as usize)));
        if entries.is_empty() {
            continue;
        }
        for (index, &demand) in summaries[&target].parameter_uses.iter().enumerate() {
            if !observes_mixed(demand) {
                continue;
            }
            let sources: Option<List<_>> = entries
                .iter()
                .map(|(caller, receipt)| {
                    let source = summaries
                        .get(caller)?
                        .receiving_cells
                        .get(&receipt.instruction)
                        .and_then(|targets| targets.get(&target)?.get(&index))
                        .copied()
                        .or_else(|| {
                            super::foreign_records::forwarded_parameter(receipt, index, &mut budget)
                                .map(Incoming::Parameter)
                        })?;
                    Some((*caller, source))
                })
                .collect();
            if let Some(sources) = sources {
                requirements.insert((target, index), sources);
            }
        }
    }
    prove_inputs(&requirements)
}

type Input = (u32, usize);
type Requirements = Map<Input, List<(u32, Incoming)>>;

/// A recursive call can forward a cell without being its source. Mark inputs
/// reachable from a concrete cell, then reject every path fed by an unproved
/// parameter. Thus a cycle needs an actual entry and all its outside sources
/// must agree on the cell ABI. An indexed input propagates around the cycle.
///
/// The requirements contain only sealed calls with complete caller sets.
/// Each input is reached at most twice (plain, then indexed) and removed at
/// most once. Work is linear in the supplied argument edges, without recursion.
fn prove_inputs(requirements: &Requirements) -> Map<u32, Map<usize, bool>> {
    let mut forwarded = Map::<Input, List<Input>>::new();
    let mut pending = List::new();
    for (&target, sources) in requirements {
        for &(caller, source) in sources {
            match source {
                Incoming::Cell { indexed } => pending.push((target, indexed)),
                Incoming::Parameter(index) => {
                    forwarded.entry((caller, index)).or_default().push(target);
                }
            }
        }
    }
    let mut reachable = Map::<Input, bool>::new();
    while let Some((input, indexed)) = pending.pop() {
        if reachable.get(&input).is_some_and(|&prior| prior || !indexed) {
            continue;
        }
        reachable.insert(input, indexed);
        if let Some(targets) = forwarded.get(&input) {
            pending.extend(targets.iter().map(|&target| (target, indexed)));
        }
    }

    // A missing requirement can mean an opaque argument, an unrecorded caller
    // or an unseeded cycle. Even one such dependency defeats a concrete seed.
    let mut rejected: List<_> = forwarded.keys().copied()
        .filter(|input| !reachable.contains_key(input)).collect();
    while let Some(input) = rejected.pop() {
        if let Some(targets) = forwarded.get(&input) {
            for &target in targets {
                if reachable.remove(&target).is_some() {
                    rejected.push(target);
                }
            }
        }
    }
    let mut proved: Map<u32, Map<usize, bool>> = Map::new();
    for ((body, parameter), indexed) in reachable {
        proved.entry(body).or_default().insert(parameter, indexed);
    }
    proved
}

#[cfg(test)]
#[path = "../../../tests/llvm/recursive_inputs.rs"]
mod recursive_inputs;
