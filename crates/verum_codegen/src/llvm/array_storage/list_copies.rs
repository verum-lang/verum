//! A typed array copy is a storage consumer as well as a producer. Its source
//! may cross the out-of-line setup of an unwind scope. Only the normal edge of
//! a successful copy produces a distinct List with a checked length.
use super::{
    ArrayResultFact, ArrayStorage, ContainerInputs, Result, packed_returns::ProjectedReturn,
};
use crate::llvm::vbc_lowering::instruction_flow::InstructionFlow;
use verum_common::{Map, Maybe};
use verum_vbc::{
    array_storage::PackedElement,
    copy_plan::{self, CopyNode},
    instruction::{Instruction as I, Reg},
    module::VbcModule,
    types::TypeRef,
};

impl ArrayStorage {
    pub(in crate::llvm) fn list_copy_inputs(
        &mut self,
        module: &VbcModule,
        flow: &InstructionFlow,
        body: &[I],
        inputs: &mut ContainerInputs,
        selected: impl Fn(u32) -> Maybe<ProjectedReturn>,
    ) -> Result<()> {
        if body.len() > 4096
            || !body.iter().any(|op| {
                matches!(
                    op,
                    I::CloneTyped {
                        type_ref: TypeRef::Array { .. },
                        ..
                    }
                )
            })
        {
            return Ok(());
        }

        // Intersect the producing call *site* at joins. A recovery edge may
        // originate anywhere inside the scope and gets no incoming aliases.
        // Address taking, publication and any drop revoke the whole group.
        if body.iter().any(|op| matches!(op, I::Call { .. })) {
            let mut uses = Map::new();
            flow.propagate(
                body,
                Map::<Reg, usize>::new(),
                &Map::new(),
                |block, state| {
                    for pc in block {
                        match &body[pc] {
                            I::Call { dst, args, .. } if args.count == 0 => {
                                state.clear();
                                state.insert(*dst, pc);
                            }
                            I::Mov { dst, src } => {
                                let site = state.get(src).copied();
                                state.remove(dst);
                                if let Some(site) = site
                                    && state.len() < 64
                                {
                                    state.insert(*dst, site);
                                }
                            }
                            I::LoadUnit { dst }
                            | I::LoadI { dst, .. }
                            | I::LoadSmallI { dst, .. } => {
                                state.remove(dst);
                            }
                            I::Jmp { .. } | I::TryBegin { .. } | I::TryEnd | I::Nop => {}
                            I::JmpIf { cond, .. } | I::JmpNot { cond, .. }
                                if !state.contains_key(cond) => {}
                            I::CloneTyped {
                                dst,
                                src,
                                type_ref: TypeRef::Array { .. },
                            } => {
                                uses.remove(&pc);
                                if dst != src
                                    && let Some(&site) = state.get(src)
                                {
                                    uses.insert(pc, site);
                                }
                                state.clear();
                            }
                            _ => state.clear(),
                        }
                    }
                },
                |before, after| {
                    let old = before.len();
                    before.retain(|reg, site| after.get(reg) == Some(&*site));
                    old != before.len()
                },
            )?;
            for (pc, site) in uses {
                let I::Call { func_id, dst, .. } = body[site] else {
                    continue;
                };
                let I::CloneTyped { src, type_ref, .. } = &body[pc] else {
                    continue;
                };
                let TypeRef::Array { element, .. } = type_ref else {
                    continue;
                };
                if inputs.contains_key(&pc) || PackedElement::for_element(element).is_none() {
                    continue;
                }
                let Some(proof) = selected(func_id) else {
                    continue;
                };
                if proof.fact != ArrayResultFact::List
                    || !module
                        .get_function(proof.target)
                        .is_some_and(|f| &f.return_type == type_ref)
                    || self
                        .projection_calls
                        .get(&site)
                        .is_some_and(|entry| *entry != (dst, proof.target))
                {
                    continue;
                }
                // Seal the actual native callee and result word after all
                // adaptations. Never promote the type annotation to evidence.
                self.projection_calls.insert(site, (dst, proof.target));
                inputs.insert(pc, (*src, Some(ArrayResultFact::List)));
            }
        }

        if !body.iter().any(|op| matches!(op, I::SetF { .. })) {
            return Ok(());
        }
        // Keep this separate from the register-wide linear facts: SetF can
        // invalidate arbitrary aliases. Here both lists and the written
        // element come from one checked, callback-free structural copy.
        for (pc, op) in body.iter().enumerate() {
            let I::CloneTyped { dst, src, type_ref } = op else {
                continue;
            };
            let TypeRef::Array { element, length } = type_ref else {
                continue;
            };
            let TypeRef::Concrete(id) = element.as_ref() else {
                continue;
            };
            if dst == src
                || !flow.reachable[pc]
                || *length == 0
                || inputs.get(&pc) != Some(&(*src, Some(ArrayResultFact::List)))
            {
                continue;
            }
            let Some(record) = module.get_type(*id) else {
                continue;
            };
            if record.is_transparent_wrapper || record.fields.is_empty()
                || !record.fields.iter().all(|field| matches!(field.type_ref,
                    TypeRef::Concrete(t) if t.is_integer() && t != verum_vbc::TypeId::I128 && t != verum_vbc::TypeId::U128))
            {
                continue;
            }
            let Ok(plan) = copy_plan::build(module, type_ref) else {
                continue;
            };
            let Some(CopyNode::Array {
                element,
                fixed_length: Some(n),
                ..
            }) = plan.nodes.first()
            else {
                continue;
            };
            let Some(CopyNode::Record { owner, fields }) = plan.nodes.get(element.0) else {
                continue;
            };
            if n != length
                || owner != id
                || fields.len() != record.fields.len()
                || !fields
                    .iter()
                    .all(|child| matches!(plan.nodes.get(child.0), Some(CopyNode::Identity)))
            {
                continue;
            }
            let mut live = Map::new();
            live.insert(*src, Value::List);
            live.insert(*dst, Value::List);
            // No proof is exported across a block boundary or a second
            // construction. A new use must prove its own origin and index.
            for next in pc + 1..body.len() {
                if flow.starts.binary_search(&next).is_ok() || live.len() >= 64 {
                    break;
                }
                let (reg, value) = match body[next] {
                    I::Mov { dst, src } => (dst, live.get(&src).copied()),
                    I::LoadI { dst, value } => (dst, Some(Value::Integer(value))),
                    I::LoadSmallI { dst, value } => (dst, Some(Value::Integer(i64::from(value)))),
                    I::GetE { arr, idx, dst }
                        if live.get(&arr) == Some(&Value::List)
                            && matches!(live.get(&idx), Some(Value::Integer(i)) if *i >= 0 && (*i as u64) < *length)
                            && !matches!(live.get(&dst), Some(Value::List)) =>
                    {
                        let proof = (arr, Some(ArrayResultFact::List));
                        if inputs.get(&next).is_some_and(|other| *other != proof) {
                            break;
                        }
                        inputs.insert(next, proof);
                        (dst, Some(Value::Element))
                    }
                    I::SetF {
                        obj,
                        field_idx,
                        value,
                    } if live.get(&obj) == Some(&Value::Element)
                        && (field_idx as usize) < fields.len()
                        && matches!(live.get(&value), Some(Value::Integer(_))) =>
                    {
                        continue;
                    }
                    I::Nop => continue,
                    _ => break,
                };
                live.remove(&reg);
                if let Some(value) = value {
                    live.insert(reg, value);
                }
            }
        }
        Ok(())
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Value {
    List,
    Element,
    Integer(i64),
}
