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
pub(super) fn all_uses_are_calls(function: FunctionValue<'_>, calls: &Set<usize>) -> bool {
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
    let mut requirements = Map::new();
    let mut budget = 1_000_000;
    for (target, entries) in edges {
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
    let mut proved: Map<u32, Map<usize, bool>> = Map::new();
    // This is a must-proof. Recursive forwarding without a bounded proof and
    // incomplete caller sets grant no change to the emitted body.
    for _ in 0..32 {
        let mut newly_proved = List::new();
        for (&(body, parameter), sources) in &requirements {
            let indexed = sources.iter().try_fold(false, |prior, (caller, source)| {
                let current = match source {
                    Incoming::Cell { indexed } => *indexed,
                    Incoming::Parameter(index) => *proved.get(caller)?.get(index)?,
                };
                Some(prior || current)
            });
            if let Some(indexed) = indexed {
                newly_proved.push((body, parameter, indexed));
            }
        }
        if newly_proved.is_empty() {
            break;
        }
        for (body, parameter, indexed) in newly_proved {
            requirements.remove(&(body, parameter));
            proved.entry(body).or_default().insert(parameter, indexed);
        }
    }
    proved
}
