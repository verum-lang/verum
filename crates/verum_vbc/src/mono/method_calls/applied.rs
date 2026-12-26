//! A declared static method has no runtime self argument. Specialize only on
//! the straight-line path from the caller's declared inputs to its first bind.
//! The declaration selects the body. Independent operand facts justify its ABI.

use super::{
    FunctionDescriptor, I, StringId, TypeId, TypeRef, TypeSubstitution, VbcModule, discovery,
};
use crate::module::CallingConvention;
use crate::types::{PropertySet, TypeKind};
use verum_common::{Map, Maybe, well_known_types::WellKnownType};

// Keep the copy and its potential failure. Only propagate evidence through
// an immediate, non-differentiable argument with exactly the observed type.
fn plain_argument(ty: &TypeRef) -> bool {
    matches!(ty, TypeRef::Concrete(id) if *id == TypeId::BOOL || *id == TypeId::CHAR
        || (id.is_integer() && !matches!(*id, TypeId::I128 | TypeId::U128)))
}

fn argument_facts(
    module: &VbcModule,
    caller: &FunctionDescriptor,
    substitution: &TypeSubstitution,
    path: &[I],
) -> Maybe<Map<u16, TypeRef>> {
    let mut facts = Map::new();
    let semantic = caller.semantic_parameter_types()?;
    for (index, param) in caller.params.iter().enumerate() {
        if semantic[index].as_ref() == Some(&param.type_ref) {
            let ty = substitution.apply(&param.type_ref).ok()?;
            if super::usable(&ty) {
                facts.insert(u16::try_from(index).ok()?, ty);
            }
        }
    }
    for op in path {
        let (dst, fact) = match op {
            // The normal edge only installs the handler. All other entries,
            // including the handler itself, are checked before this walk.
            I::TryBegin { .. } | I::Nop => continue,
            I::GetF {
                dst,
                obj,
                field_idx,
            } => (
                *dst,
                super::field_type(module, facts.get(&obj.0)?, *field_idx)?,
            ),
            I::Mov { dst, src } => (*dst, facts.get(&src.0)?.clone()),
            I::CloneTyped { dst, src, type_ref }
                if plain_argument(type_ref) && facts.get(&src.0) == Some(type_ref) =>
            {
                (*dst, type_ref.clone())
            }
            // Includes calls, writes through aliases, staged witnesses,
            // control transfers and all copy forms with unproved storage.
            _ => return None,
        };
        if dst.0 >= caller.register_count {
            return None;
        }
        facts.insert(dst.0, fact);
    }
    Some(facts)
}

fn direct_call(
    module: &VbcModule,
    caller: &FunctionDescriptor,
    substitution: &TypeSubstitution,
    path: &[I],
) -> Maybe<I> {
    let [
        inputs @ ..,
        I::LoadUnit { dst: slot },
        I::BindProtocolReceiver {
            receiver,
            application,
        },
        I::CallM {
            dst,
            receiver: actual,
            method_id,
            args,
        },
    ] = path
    else {
        return None;
    };
    let TypeRef::Concrete(owner) = receiver else {
        return None;
    };
    let method = StringId(*method_id);
    if slot != actual
        || slot.0 >= caller.register_count
        || dst.0 >= caller.register_count
        || args.count == 0
        || !caller.owned_value_parameters
        || caller.closure_capture_count.is_some()
        || !module
            .get_string(method)?
            .starts_with(crate::receiver_methods::STATIC_PROTOCOL_PREFIX)
        || module.get_type(*owner)?.kind != TypeKind::Record
        || !module.get_type(*owner)?.type_params.is_empty()
        || module.declared_runtime_carrier(*owner).is_some()
        || !discovery::concrete(application)
    {
        return None;
    }

    // Use the interpreter's application lookup including the exact protocol
    // member, implementation scope, receiver pattern and declaration arity.
    // An unresolved or conflicting application must keep its own diagnostic.
    let (id, witnesses) = module
        .try_applied_bound_method(receiver, method, args.count, Some(application), &[])
        .ok()??;
    let target = module.get_function(id)?;
    let (qualifier, name) = module.get_string(target.name)?.rsplit_once('.')?;
    let owner_name = qualifier.rsplit('.').next()?;
    if !witnesses.is_empty()
        || !target.type_params.is_empty()
        || target.is_generic
        || target.id != id
        || discovery::call_target(module, id.0, 0)? != id
        || target.parent_type != Some(*owner)
        || target.source_receiver.as_ref()? != receiver
        || target.return_type != *receiver
        || target.semantic_return.as_ref()? != receiver
        || target.calling_convention != CallingConvention::C
        || !target.contexts.is_empty()
        || target.properties.contains(PropertySet::ASYNC)
        || target.is_gpu_only
        || target.intrinsic_name.is_some()
        || target.closure_capture_count.is_some()
        || target.bytecode_length == 0
        || target.register_count < u16::from(args.count)
        || target.params.len() != usize::from(args.count)
        || module.get_string(target.declaration_identity.as_ref()?.source_name)? != name
        || WellKnownType::from_name(owner_name).is_some()
    {
        return None;
    }
    module.validate_parameter_call(caller, target).ok()?;
    let semantic = target.semantic_parameter_types()?;
    let mut facts = argument_facts(module, caller, substitution, inputs)?;
    facts.remove(&slot.0);
    for (index, param) in target.params.iter().enumerate() {
        let reg = args.start.0.checked_add(index as u16)?;
        if module.get_string(param.name)? == "self"
            || !plain_argument(&param.type_ref)
            || semantic[index].as_ref() != Some(&param.type_ref)
            || facts.get(&reg)? != &param.type_ref
        {
            return None;
        }
    }

    // CallG uses the chosen declaration directly in both backends. An empty
    // witness list installs no table and cannot select another specialization.
    // Ordinary Call would also enable unrelated by-name runtime intercepts.
    Some(I::CallG {
        dst: *dst,
        func_id: id.0,
        args: *args,
        type_args: witnesses,
    })
}

pub(super) fn specialize(
    module: &VbcModule,
    caller: &FunctionDescriptor,
    substitution: &TypeSubstitution,
    entries: &[bool],
    body: &mut Vec<I>,
    prefix: usize,
) {
    let call = prefix + 1;
    if call >= body.len() || entries[..=call].contains(&true) {
        return;
    }
    let Some(replacement) = direct_call(module, caller, substitution, &body[..=call]) else {
        return;
    };

    // Bind and CallM consume one dispatch together. Do not add a charged Nop.
    // All targets are still instruction indices here. No edge enters the
    // removed slot. Only forward crossings are possible in this entry block.
    for (pc, op) in body[..prefix].iter_mut().enumerate() {
        crate::bytecode::map_control_offsets(op, |offset| {
            if pc
                .checked_add_signed(offset as isize)
                .is_some_and(|target| target > call)
            {
                offset - 1
            } else {
                offset
            }
        });
    }
    body[prefix] = replacement;
    body.remove(call);
}
