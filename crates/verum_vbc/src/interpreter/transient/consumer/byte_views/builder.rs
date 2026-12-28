//! Intersect descriptor ownership with an independently guarded builder.
//! Unsupported reads poison *all* downstream exits, not merely the lexical
//! branch. This includes paths back into an earlier block. A disjoint early
//! exit may still close its loans, but only with the live append receipt.
use super::super::{Function, Opcode, appends::AppendPlan, decode_instruction};
use super::{Analysis, Body, I, List, MAX_STEPS, Maybe, Transfer, VbcModule};

pub(super) fn candidate(m: &VbcModule, f: &Function) -> bool {
    m.bytecode.get(f.bytecode_offset as usize) == Some(&(Opcode::NewList as u8))
}

pub(super) fn graph<'a>(
    m: &'a VbcModule,
    f: &Function,
    analysis: &mut Analysis,
) -> Maybe<Body<'a>> {
    let start = f.bytecode_offset as usize;
    let wire = m
        .bytecode
        .get(start..start.checked_add(f.bytecode_length as usize)?)?;
    let mut pc = 0;
    let I::NewList { dst, .. } = decode_instruction(wire, &mut pc).ok()? else {
        return None;
    };
    let (_, nodes) = AppendPlan::graph(m, f, dst, u32::try_from(pc).ok()?)?;
    if nodes.len() > MAX_STEPS {
        return None;
    }
    let mut work = List::new();
    let mut steps = List::new();
    // NewList and its optional Mov have no view inputs. The first node
    // follows both, and no jump from the graph may target either operation.
    for (i, node) in nodes.iter().enumerate() {
        let end = nodes.get(i + 1).map_or(wire.len(), |n| n.step.pc);
        let end = u16::try_from(end).ok()?;
        if node
            .step
            .writes
            .is_some_and(|r| usize::from(r.0) < f.params.len())
            || node
                .borrow
                .is_some_and(|r| usize::from(r.0) < f.params.len())
        {
            return None;
        }
        if let Some(slot) = node.borrow {
            analysis.ops.push((Transfer::Append(slot), end));
            continue;
        }
        let mut cursor = node.step.pc;
        let op = decode_instruction(wire, &mut cursor).ok()?;
        if cursor != usize::from(end) {
            return None;
        }
        // Calls other than a proven CallG reader and a guarded method may
        // publish even on a cache hit. Ref creates an addressable slot.
        if matches!(op, I::Call { .. } | I::Ref { .. }) || analysis.record(&op, cursor).is_none() {
            analysis.ops.push((Transfer::Blocked, end));
            work.push(i);
        }
    }
    for n in nodes {
        steps.push(n.step);
    }
    for i in 0..steps.len() {
        // The builder removed only exception edges that cannot reach a
        // return. Its handlers consist solely of cleanup followed by rethrow.
        if steps[i].handler {
            if steps[i].target.is_some() {
                return None;
            }
            steps[i].handler = false;
        }
        if let Some(pc) = steps[i].target {
            steps[i].target = Some(steps.as_slice().binary_search_by_key(&pc, |s| s.pc).ok()?);
        }
        if steps[i].fallthrough && i + 1 == steps.len() {
            return None;
        }
    }
    // Each node is enqueued at most once, independent of loop trip counts.
    while let Some(i) = work.pop() {
        let s = &steps[i];
        for next in [s.target, s.fallthrough.then_some(i + 1)]
            .into_iter()
            .flatten()
        {
            let op = &mut analysis.ops.get_mut(next)?.0;
            if !matches!(op, Transfer::Blocked) {
                *op = Transfer::Blocked;
                work.push(next);
            }
        }
    }
    Some(Body { wire, steps })
}
