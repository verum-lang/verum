//! Resolve generic operations from carried receiver and operand facts.
//! No name search: the module's protocol dispatch map owns callee identity.

use super::{TypeSubstitution, discovery};
use crate::instruction::{CompareOp, Instruction as I, RegRange};
use crate::module::{FunctionDescriptor, FunctionId, VbcModule};
use crate::types::{StringId, TypeId, TypeRef};
use std::collections::HashMap;

mod applied;

/// Match declarations after the caller has validated actual generic binder IDs.
/// Pattern and actual generics belong to separate scopes; actuals remain intact.
pub(crate) fn match_declared_types(pattern: &TypeRef, actual: &TypeRef, bindings: &mut TypeSubstitution) -> bool {
    match_declared_types_in_scope(pattern, actual, bindings, 0)
}

/// Continue matching below a caller-owned telescope of paired binders.
/// A local variable is rigid. An outer slot can only receive a witness
/// that is independent of the intervening binders.
pub(crate) fn match_declared_types_in_scope(
    pattern: &TypeRef, actual: &TypeRef, bindings: &mut TypeSubstitution, binders: u32,
) -> bool {
    let mut state = MatchBindings { slots: bindings, deferred: None };
    match_types_scoped(pattern, actual, &mut state, false, binders, 0)
}

/// Native monomorphization may bind only concrete actual declarations.
pub(crate) fn unify(pattern: &TypeRef, actual: &TypeRef, bindings: &mut TypeSubstitution) -> bool {
    let mut state = MatchBindings { slots: bindings, deferred: None };
    match_types_scoped(pattern, actual, &mut state, true, 0, 0)
}

struct MatchBindings<'a> {
    slots: &'a mut TypeSubstitution,
    /// Only operand inference can defer a projection for a rigid comparison.
    deferred: Option<&'a mut bool>,
}

/// Equality of two associated members cannot identify their receivers.
/// Gather evidence from independent positions in either order, then commit
/// only after the caller has checked the complete substituted declaration.
#[cfg(feature = "codegen")]
pub(crate) fn infer_operand_bindings(
    pattern: &TypeRef,
    actual: &TypeRef,
    initial: &TypeSubstitution,
    validate: impl FnOnce(&TypeSubstitution, bool) -> bool,
) -> Option<TypeSubstitution> {
    let mut candidate = initial.clone();
    let mut deferred = false;
    let mut state = MatchBindings { slots: &mut candidate, deferred: Some(&mut deferred) };
    if !match_types_scoped(pattern, actual, &mut state, false, 0, 0) {
        return None;
    }
    validate(&candidate, deferred).then_some(candidate)
}

/// Strengthen `ty` out of `drop_binders` intervening de Bruijn binders.
/// Rejects any occurrence of a local binder (`local_binders .. local_binders + drop_binders`)
/// so a bound skolem/existential `Self` can never escape into an outer generic slot.
fn lower_from_binders(ty: &TypeRef, drop_binders: u32) -> Option<TypeRef> {
    if drop_binders == 0 {
        return Some(ty.clone());
    }
    let mut budget = crate::types::MAX_TYPE_REF_NODES;
    fn lower_inner(ty: &TypeRef, local_binders: u32, drop_binders: u32, depth: usize, budget: &mut usize) -> Option<TypeRef> {
        if depth > crate::types::MAX_TYPE_REF_DEPTH || *budget == 0 {
            return None;
        }
        *budget -= 1;
        use TypeRef as T;
        Some(match ty {
            T::Generic(id) => {
                let idx = u32::from(id.0);
                if idx < local_binders {
                    T::Generic(*id)
                } else if idx < local_binders.checked_add(drop_binders)? {
                    return None;
                } else {
                    let shifted = u16::try_from(idx - drop_binders).ok()?;
                    T::Generic(crate::types::TypeParamId(shifted))
                }
            }
            T::Concrete(_) | T::ConstValue(_) | T::ConstSequence(_) | T::RecordFieldProjection { .. } => ty.clone(),
            T::Instantiated { base, args } => {
                let mut lowered = Vec::with_capacity(args.len());
                for arg in args {
                    lowered.push(lower_inner(arg, local_binders, drop_binders, depth + 1, budget)?);
                }
                T::Instantiated { base: *base, args: lowered }
            }
            T::Reference { inner, mutability, tier } => T::Reference {
                inner: Box::new(lower_inner(inner, local_binders, drop_binders, depth + 1, budget)?),
                mutability: *mutability,
                tier: *tier,
            },
            T::Slice(inner) => T::Slice(Box::new(lower_inner(inner, local_binders, drop_binders, depth + 1, budget)?)),
            T::Array { element, length } => T::Array {
                element: Box::new(lower_inner(element, local_binders, drop_binders, depth + 1, budget)?),
                length: *length,
            },
            T::Tuple(parts) => {
                let mut lowered = Vec::with_capacity(parts.len());
                for part in parts {
                    lowered.push(lower_inner(part, local_binders, drop_binders, depth + 1, budget)?);
                }
                T::Tuple(lowered)
            }
            T::Function { is_async, params, return_type, contexts } => {
                let mut lowered = Vec::with_capacity(params.len());
                for param in params {
                    lowered.push(lower_inner(param, local_binders, drop_binders, depth + 1, budget)?);
                }
                T::Function {
                    is_async: *is_async,
                    params: lowered,
                    return_type: Box::new(lower_inner(return_type, local_binders, drop_binders, depth + 1, budget)?),
                    contexts: contexts.clone(),
                }
            }
            T::Rank2Function { is_async, type_param_count, params, return_type, contexts } => {
                let inner_binders = local_binders.checked_add(u32::from(*type_param_count))?;
                let mut lowered = Vec::with_capacity(params.len());
                for param in params {
                    lowered.push(lower_inner(param, inner_binders, drop_binders, depth + 1, budget)?);
                }
                T::Rank2Function {
                    is_async: *is_async,
                    type_param_count: *type_param_count,
                    params: lowered,
                    return_type: Box::new(lower_inner(return_type, inner_binders, drop_binders, depth + 1, budget)?),
                    contexts: contexts.clone(),
                }
            }
            T::Dynamic(object) => {
                let inner_binders = local_binders.checked_add(1)?;
                let mut bounds = verum_common::List::with_capacity(object.bounds.len());
                for bound in &object.bounds {
                    let mut args = Vec::with_capacity(bound.args.len());
                    for arg in &bound.args {
                        args.push(lower_inner(arg, inner_binders, drop_binders, depth + 1, budget)?);
                    }
                    bounds.push(crate::types::ProtocolApplication { protocol: bound.protocol, args });
                }
                let mut bindings = verum_common::List::with_capacity(object.bindings.len());
                for binding in &object.bindings {
                    let mut owner_args = Vec::with_capacity(binding.owner.args.len());
                    for arg in &binding.owner.args {
                        owner_args.push(lower_inner(arg, inner_binders, drop_binders, depth + 1, budget)?);
                    }
                    bindings.push(crate::types::DynamicAssociatedBinding {
                        owner: crate::types::ProtocolApplication { protocol: binding.owner.protocol, args: owner_args },
                        member: binding.member.clone(),
                        value: lower_inner(&binding.value, inner_binders, drop_binders, depth + 1, budget)?,
                    });
                }
                T::Dynamic(crate::types::DynamicProtocolType { bounds, bindings })
            }
            T::AssociatedProjection { qualifier, args, base, assoc } => {
                let lowered_qualifier = match qualifier {
                    Some(app) => {
                        let mut qargs = Vec::with_capacity(app.args.len());
                        for arg in &app.args {
                            qargs.push(lower_inner(arg, local_binders, drop_binders, depth + 1, budget)?);
                        }
                        Some(crate::types::ProtocolApplication { protocol: app.protocol, args: qargs })
                    }
                    None => None,
                };
                let mut lowered_args = Vec::with_capacity(args.len());
                for arg in args {
                    lowered_args.push(lower_inner(arg, local_binders, drop_binders, depth + 1, budget)?);
                }
                T::AssociatedProjection {
                    qualifier: lowered_qualifier,
                    args: lowered_args,
                    base: Box::new(lower_inner(base, local_binders, drop_binders, depth + 1, budget)?),
                    assoc: assoc.clone(),
                }
            }
        })
    }
    lower_inner(ty, 0, drop_binders, 0, &mut budget)
}

fn match_protocol_application(
    pattern: &crate::types::ProtocolApplication,
    actual: &crate::types::ProtocolApplication,
    bindings: &mut MatchBindings<'_>,
    concrete_only: bool,
    binders: u32,
    depth: usize,
) -> bool {
    pattern.protocol == actual.protocol
        && pattern.args.len() == actual.args.len()
        && pattern.args.iter().zip(&actual.args).all(|(p, a)| {
            match_types_scoped(p, a, bindings, concrete_only, binders, depth + 1)
        })
}

fn match_types_scoped(
    pattern: &TypeRef,
    actual: &TypeRef,
    bindings: &mut MatchBindings<'_>,
    concrete_only: bool,
    binders: u32,
    depth: usize,
) -> bool {
    if depth > crate::types::MAX_TYPE_REF_DEPTH {
        return false;
    }
    use TypeRef as T;
    if matches!(pattern, T::AssociatedProjection { .. })
        && let Some(deferred) = bindings.deferred.as_deref_mut()
    {
        *deferred = true;
        return true;
    }
    match (pattern, actual) {
        (T::Generic(id), _) => {
            let idx = u32::from(id.0);
            if idx < binders {
                return actual == pattern;
            }
            let Ok(outer_raw) = u16::try_from(idx - binders) else {
                return false;
            };
            let outer = crate::types::TypeParamId(outer_raw);
            let Some(lowered) = lower_from_binders(actual, binders) else {
                return false;
            };
            match bindings.slots.get(outer) {
                Some(bound) => bound == &lowered,
                None if !concrete_only || discovery::concrete(&lowered) => {
                    bindings.slots.bind(outer, lowered);
                    true
                }
                _ => false,
            }
        }
        (T::Instantiated { base, args }, T::Array { element, length }) if *base == TypeId::ARRAY => {
            match args.as_slice() {
                [expected] => match_types_scoped(expected, element, bindings, concrete_only, binders, depth + 1),
                [expected, extent] => i64::try_from(*length).is_ok_and(|count| {
                    match_types_scoped(expected, element, bindings, concrete_only, binders, depth + 1)
                        && match_types_scoped(extent, &T::ConstValue(count), bindings, concrete_only, binders, depth + 1)
                }),
                _ => false,
            }
        }
        (T::Instantiated { base: p, args: pa }, T::Instantiated { base: a, args: aa }) => {
            p == a && pa.len() == aa.len() && pa.iter().zip(aa).all(|(p, a)| {
                match_types_scoped(p, a, bindings, concrete_only, binders, depth + 1)
            })
        }
        (
            T::Reference {
                inner: p,
                mutability: pm,
                tier: pt,
            },
            T::Reference {
                inner: a,
                mutability: am,
                tier: at,
            },
        ) => pm == am && pt == at && match_types_scoped(p, a, bindings, concrete_only, binders, depth + 1),
        (T::Tuple(p), T::Tuple(a)) => {
            p.len() == a.len() && p.iter().zip(a).all(|(p, a)| {
                match_types_scoped(p, a, bindings, concrete_only, binders, depth + 1)
            })
        }
        (
            T::Function {
                is_async: py,
                params: p,
                return_type: pr,
                contexts: pc,
            },
            T::Function {
                is_async: ay,
                params: a,
                return_type: ar,
                contexts: ac,
            },
        ) => {
            py == ay && pc == ac
                && p.len() == a.len()
                && p.iter().zip(a).all(|(p, a)| {
                    match_types_scoped(p, a, bindings, concrete_only, binders, depth + 1)
                })
                && match_types_scoped(pr, ar, bindings, concrete_only, binders, depth + 1)
        }
        (
            T::Rank2Function {
                is_async: py,
                type_param_count: pk,
                params: p,
                return_type: pr,
                contexts: pc,
            },
            T::Rank2Function {
                is_async: ay,
                type_param_count: ak,
                params: a,
                return_type: ar,
                contexts: ac,
            },
        ) if !concrete_only => {
            let Some(inner_binders) = binders.checked_add(u32::from(*pk)) else {
                return false;
            };
            py == ay && pk == ak && pc == ac
                && p.len() == a.len()
                && p.iter().zip(a).all(|(p, a)| {
                    match_types_scoped(p, a, bindings, concrete_only, inner_binders, depth + 1)
                })
                && match_types_scoped(pr, ar, bindings, concrete_only, inner_binders, depth + 1)
        }
        (T::Dynamic(p), T::Dynamic(a)) => {
            let Some(inner_binders) = binders.checked_add(1) else {
                return false;
            };
            p.bounds.len() == a.bounds.len()
                && p.bindings.len() == a.bindings.len()
                && p.bounds.iter().zip(&a.bounds).all(|(pb, ab)| {
                    match_protocol_application(pb, ab, bindings, concrete_only, inner_binders, depth)
                })
                && p.bindings.iter().zip(&a.bindings).all(|(pb, ab)| {
                    pb.member == ab.member
                        && match_protocol_application(&pb.owner, &ab.owner, bindings, concrete_only, inner_binders, depth)
                        && match_types_scoped(&pb.value, &ab.value, bindings, concrete_only, inner_binders, depth + 1)
                })
        }
        (
            T::AssociatedProjection {
                qualifier: pq,
                args: pa,
                base: pb,
                assoc: pn,
            },
            T::AssociatedProjection {
                qualifier: aq,
                args: aa,
                base: ab,
                assoc: an,
            },
        ) if !concrete_only => {
            pn == an
                && pa.len() == aa.len()
                && match (pq, aq) {
                    (Some(p), Some(a)) => match_protocol_application(p, a, bindings, concrete_only, binders, depth),
                    (None, None) => true,
                    _ => false,
                }
                && match_types_scoped(pb, ab, bindings, concrete_only, binders, depth + 1)
                && pa.iter().zip(aa).all(|(p, a)| {
                    match_types_scoped(p, a, bindings, concrete_only, binders, depth + 1)
                })
        }
        (
            T::Array {
                element: p,
                length: pl,
            },
            T::Array {
                element: a,
                length: al,
            },
        ) => pl == al && match_types_scoped(p, a, bindings, concrete_only, binders, depth + 1),
        (T::Slice(p), T::Slice(a)) => match_types_scoped(p, a, bindings, concrete_only, binders, depth + 1),
        _ => pattern == actual && (!concrete_only || discovery::concrete(actual)),
    }
}

#[cfg(test)]
#[path = "../../tests/mono/declaration_matching.rs"]
mod declaration_match_tests;

// Unit/PTR are also the old producer's unknown-signature sentinels. They
// cannot establish a receiver/argument fact for devirtualization by themselves.
fn usable(ty: &TypeRef) -> bool {
    discovery::concrete(ty) && !matches!(ty, TypeRef::Concrete(TypeId::UNIT | TypeId::PTR))
}

// GetF reads through references, but its field layout and generic parameters
// belong to the exact nominal owner. Caller/method parameter IDs are a different
// scope and cannot fill a missing owner argument.
fn field_type(module: &VbcModule, mut receiver: &TypeRef, index: u32) -> Option<TypeRef> {
    while let TypeRef::Reference { inner, .. } = receiver {
        receiver = inner;
    }
    let owner = module.get_type(receiver.base_type_id()?)?;
    let field = owner.fields.get(index as usize)?;
    let bindings = match receiver {
        TypeRef::Instantiated { args, .. } if args.len() == owner.type_params.len() => {
            TypeSubstitution::new(&owner.type_params, args)
        }
        TypeRef::Concrete(_) if owner.type_params.is_empty() => TypeSubstitution::empty(),
        _ => return None,
    };
    let result = bindings.apply(&field.type_ref).ok()?;
    usable(&result).then_some(result)
}

fn static_call(
    module: &VbcModule,
    receiver: &TypeRef,
    id: FunctionId,
    args: RegRange,
    values: &HashMap<u16, TypeRef>,
    witness: Option<&TypeSubstitution>,
) -> Option<(u32, Vec<TypeRef>, TypeRef)> {
    let target = module.get_function(id)?;
    if target.params.len() != args.count as usize {
        return None;
    }
    let mut bindings = TypeSubstitution::empty();
    if let Some(pattern) = &target.source_receiver
        && !unify(pattern, receiver, &mut bindings)
    {
        return None;
    }
    if let Some(carried) = witness {
        for parameter in &target.type_params {
            if let Some(actual) = carried.get(parameter.id) {
                if !unify(&TypeRef::Generic(parameter.id), actual, &mut bindings) {
                    return None;
                }
            }
        }
    }
    for (index, param) in target.params.iter().enumerate() {
        let actual = values.get(&args.start.0.checked_add(index as u16)?)?;
        if !usable(actual) || !unify(&param.type_ref, actual, &mut bindings) {
            return None;
        }
    }
    let type_args = target
        .type_params
        .iter()
        .map(|p| bindings.get(p.id).cloned())
        .collect::<Option<Vec<_>>>()?;
    if !type_args.iter().all(discovery::concrete) {
        return None;
    }
    Some((id.0, type_args, bindings.apply(&target.return_type).ok()?))
}

/// Straight-line facts are sufficient for `C.construct(self)` in a generic
/// protocol default. Unknown operations/control flow invalidate facts rather
/// than making a guessed callee permanent. This pass runs after substitution.
pub(super) fn resolve_typed_operations(
    module: &VbcModule,
    function: &FunctionDescriptor,
    substitution: &TypeSubstitution,
    entries: &[bool],
    instructions: &mut Vec<I>,
    stats: &mut super::SpecializerStats,
) -> Result<(), super::SpecializationError> {
    let mut values: HashMap<u16, TypeRef> = function
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| substitution.apply(&p.type_ref).map(|ty| (i as u16, ty)))
        .collect::<Result<HashMap<_, _>, _>>()?;
    values.retain(|_, ty| usable(ty));
    let mut tokens = HashMap::new();
    let mut pending: Option<Vec<TypeRef>> = None;
    let mut pending_index = None;
    let mut consumed_sidecars = Vec::new();
    let mut first_application = None;
    for (index, instruction) in instructions.iter_mut().enumerate() {
        if entries[index] {
            values.clear();
            tokens.clear();
            pending = None;
            pending_index = None;
        }
        // A numeric type argument does not describe every operand of a
        // generic body. Preserve structural equality and explicit dispatch
        // unless both operands have the same proven primitive type here.
        if let I::CmpG { eq: true, dst, a, b, protocol_id: 0 } = *instruction
            && let (Some(TypeRef::Concrete(left)), Some(TypeRef::Concrete(right))) =
                (values.get(&a.0), values.get(&b.0))
            && left == right
            && (left.is_numeric() || *left == TypeId::BOOL)
        {
            let op = CompareOp::Eq;
            *instruction = if left.is_float() {
                I::CmpF { op, dst, a, b }
            } else {
                I::CmpI { op, dst, a, b }
            };
            stats.cmp_g_specialized += 1;
        }
        match instruction {
            I::Nop => {}
            I::LoadI { dst, .. } | I::TypeResource { dst, .. } | I::TypeIdentity { dst, .. } | I::TypeInspect { dst, .. } | I::TypeLayout { dst, .. }
            | I::TargetHasAtomic { dst, .. } | I::TargetHasFeature { dst, .. } => {
                values.insert(dst.0, TypeRef::Concrete(TypeId::INT));
                tokens.remove(&dst.0);
            }
            I::LoadT { dst, type_ref } => {
                values.remove(&dst.0);
                tokens.remove(&dst.0);
                if discovery::concrete(type_ref) {
                    tokens.insert(dst.0, type_ref.clone());
                }
            }
            I::Mov { dst, src } => {
                let value = values.get(&src.0).cloned();
                let token = tokens.get(&src.0).cloned();
                values.remove(&dst.0);
                tokens.remove(&dst.0);
                if let Some(value) = value {
                    values.insert(dst.0, value);
                }
                if let Some(token) = token {
                    tokens.insert(dst.0, token);
                }
            }
            I::GetF {
                dst,
                obj,
                field_idx,
            } => {
                let value = values
                    .get(&obj.0)
                    .and_then(|receiver| field_type(module, receiver, *field_idx));
                // A field read changes only its destination. Keep independent
                // LoadT facts used by C.make(self.field), but never keep stale
                // destination facts when the field's type cannot be proved.
                values.remove(&dst.0);
                tokens.remove(&dst.0);
                if let Some(value) = value {
                    values.insert(dst.0, value);
                }
            }
            I::SetCallWitness { type_args } => {
                super::checked_witness_count(type_args.len() as u64)?;
                pending = Some(type_args.clone());
                pending_index = Some(index);
            }
            I::CallM {
                dst,
                receiver,
                method_id,
                args,
            } => {
                let witness = pending.take();
                let sidecar = pending_index.take();
                let mut target = None;
                if let Some(receiver) = tokens.get(&receiver.0)
                    && let Some(base) = receiver.base_type_id()
                    && let Some(name) = module.get_string(StringId(*method_id))
                {
                    let selected = module.static_protocol_method(base, name, args.count)
                        .map_err(super::SpecializationError::InvalidWitness)?
                        .or_else(|| (!name.contains('.')).then(||
                            module.resolve_protocol_method_by_name(base.0, name)).flatten());
                    if let Some(id) = selected {
                        let carried = witness.as_deref().zip(module.get_function(id))
                            .map(|(args, decl)| TypeSubstitution::from_function(decl, args))
                            .transpose()?;
                        target = static_call(module, receiver, id, *args, &values, carried.as_ref());
                    }
                }
                // Instance calls keep their existing receiver ABI. Qualify
                // only a receiver with a carried concrete type and an exact
                // dispatch-map entry; never substitute an arbitrary slot 0.
                if target.is_none() && !tokens.contains_key(&receiver.0) {
                    let instance = values
                        .get(&receiver.0)
                        .map(|ty| match ty {
                            TypeRef::Reference { inner, .. } => inner.as_ref(),
                            ty => ty,
                        })
                        .and_then(TypeRef::base_type_id);
                    if let Some(base) = instance
                        && let Some(name) = module.get_string(StringId(*method_id))
                        && !name.contains('.')
                        && let Some(id) = module.resolve_protocol_method_by_name(base.0, name)
                        && let Some(callee) = module.get_function(id)
                        && callee.params.len() == args.count as usize + 1
                    {
                        *method_id = callee.name.0;
                    }
                }
                values.remove(&dst.0);
                tokens.remove(&dst.0);
                if let Some((func_id, type_args, result)) = target {
                    if let Some(index) = sidecar {
                        consumed_sidecars.push(index);
                    }
                    if usable(&result) {
                        values.insert(dst.0, result);
                    }
                    *instruction = if type_args.is_empty() {
                        I::Call {
                            dst: *dst,
                            func_id,
                            args: *args,
                        }
                    } else {
                        I::CallG {
                            dst: *dst,
                            func_id,
                            type_args,
                            args: *args,
                        }
                    };
                }
            }
            I::CallG {
                dst,
                func_id,
                type_args,
                ..
            } => {
                pending = None;
                pending_index = None;
                values.remove(&dst.0);
                tokens.remove(&dst.0);
                if let Some(target) = module.get_function(module.resolved_function_id(*func_id)) {
                    let result = TypeSubstitution::from_function(target, type_args)?
                        .apply(&target.return_type)?;
                    if usable(&result) {
                        values.insert(dst.0, result);
                    }
                }
            }
            I::Call { dst, func_id, .. } => {
                let witness = pending.take();
                pending_index = None;
                values.remove(&dst.0);
                tokens.remove(&dst.0);
                if let Some(target) = module.get_function(module.resolved_function_id(*func_id)) {
                    let result =
                        TypeSubstitution::from_function(target, witness.as_deref().unwrap_or(&[]))?
                            .apply(&target.return_type)?;
                    if usable(&result) {
                        values.insert(dst.0, result);
                    }
                }
            }
            I::Ret { .. } => {
                values.clear();
                tokens.clear();
                pending = None;
                pending_index = None;
            }
            _ => {
                if matches!(instruction, I::BindProtocolReceiver { .. }) {
                    first_application.get_or_insert(index);
                }
                values.clear();
                tokens.clear();
                pending = None;
                pending_index = None;
            }
        }
    }
    for index in consumed_sidecars {
        instructions[index] = I::Nop;
    }
    if let Some(prefix) = first_application {
        applied::specialize(module, function, substitution, entries, instructions, prefix);
    }
    Ok(())
}

#[cfg(test)]
#[path = "../../tests/unit/wildcard_array_family.rs"]
mod array_family_tests;
