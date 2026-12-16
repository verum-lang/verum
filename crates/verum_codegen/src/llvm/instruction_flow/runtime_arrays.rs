//! A [T; _] formal carries an element type, not its allocation. Issue a
//! conditional List fact only at a copy whose operand is still the exact
//! incoming argument. The final native graph must supply every such argument.
use super::{InstructionFlow, parameter_fields};
use crate::llvm::{
    Result,
    array_storage::{ContainerInputs, operands::Operands},
};
use verum_common::{List, Set};
use verum_vbc::{
    Instruction as I, Reg, TypeId, TypeRef,
    array_storage::{ArrayResultFact as Fact, ArrayResultFacts, PackedElement},
    module::FunctionDescriptor,
};

pub(in crate::llvm) fn copies(
    f: &FunctionDescriptor,
    body: &[I],
    flow: &InstructionFlow,
    inputs: &mut ContainerInputs,
) -> Result<List<(Reg, usize)>> {
    let mut required = List::new();
    if body.len() > parameter_fields::LIMIT || body.is_empty() || flow.entry_is_target {
        return Ok(required);
    }
    let Some(semantic) = f.semantic_parameter_types() else {
        return Ok(required);
    };
    for (index, param) in f.params.iter().enumerate().take(64) {
        let TypeRef::Instantiated {
            base: TypeId::ARRAY,
            args,
        } = &param.type_ref
        else {
            continue;
        };
        let [element] = args.as_slice() else { continue };
        let reg = Reg(index as u16);
        if param.is_mut
            || semantic[index].as_ref() != Some(&param.type_ref)
            || PackedElement::for_element(element).is_none()
            || !body
                .iter()
                .any(|op| matches!(op, I::CloneTyped { src, .. } if *src == reg))
        {
            continue;
        }
        let watched = Set::from_iter([reg]);
        let mut copies = Set::new();
        flow.propagate(
            body,
            true,
            &false,
            |block, live| {
                for pc in block {
                    let op = &body[pc];
                    if let I::CloneTyped { src, dst, type_ref } = op
                        && *src == reg
                        && *type_ref == param.type_ref
                        && usize::from(dst.0) >= f.params.len()
                        && dst.0 < f.register_count
                    {
                        // Reprocessing a join can only weaken the input.
                        if *live {
                            copies.insert(pc);
                        } else {
                            copies.remove(&pc);
                        }
                    }
                    *live = *live
                        && match op {
                            I::TryBegin { .. } | I::TryEnd | I::Assert { .. } => true,
                            I::TypeResource { dst, .. } | I::TypeLayout { dst, .. } => *dst != reg,
                            _ => Operands::decode(op)
                                .is_some_and(|roles| roles.preserves_slice_parameters(&watched)),
                        };
                }
            },
            |prior, incoming| {
                let changed = *prior && !*incoming;
                *prior &= *incoming;
                changed
            },
        )?;
        copies.retain(|pc| !inputs.contains_key(pc));
        if let Some(&first) = copies.iter().min() {
            required.push((reg, first));
            for pc in copies {
                inputs.insert(pc, (reg, Some(Fact::List)));
            }
        }
    }
    Ok(required)
}

/// The selected argument must have an actual local List producer on the
/// unique entry path. Keep only operations whose emitted storage is known.
/// A parameter, packed allocation, opaque instruction or join is insufficient.
pub(in crate::llvm) fn literal(body: &[I], call: usize, reg: Reg) -> bool {
    let mut facts = ArrayResultFacts::default();
    for pc in parameter_fields::path(body) {
        if pc == call {
            return facts.get(reg) == Some(Fact::List);
        }
        let op = &body[pc];
        match op {
            I::TryBegin { .. } | I::TryEnd | I::Jmp { .. } | I::SetCallWitness { .. } => {}
            // An earlier call can consume any existing allocation. A fresh
            // NewList on its normal continuation establishes its own layout.
            I::Call { .. } | I::CallG { .. } | I::CallM { .. } | I::DropTyped { .. } => {
                facts.clear();
            }
            I::NewList { .. }
            | I::Len { .. }
            | I::CmpI { .. }
            | I::Assert { .. }
            | I::Mov { .. }
            | I::ListPush { .. }
            | I::LoadI { .. }
            | I::LoadSmallI { .. }
            | I::LoadF { .. }
            | I::LoadK { .. }
            | I::LoadUnit { .. }
            | I::Nop => {
                if !facts.observe(op) {
                    return false;
                }
            }
            _ => return false,
        }
    }
    false
}
