//! Exact call and closure-creation facts shared by initial and nested discovery.

use super::{
    InstantiationGraph, MonoPhaseConfig, MonoPhaseError, SourceLocation, TypeSubstitution,
};
use crate::instruction::Instruction;
use crate::module::{FunctionDescriptor, FunctionId, VbcModule};
use crate::types::TypeRef;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Parameters {
    Monomorphic,
    LocallyBound,
    CallerScope,
}

// An associated projection is still a deferred type, even when its base is
// concrete. Rank-2 binders need their own substitution scope (T1521).
pub(crate) fn concrete(ty: &TypeRef) -> bool {
    check_term(ty, crate::associated_types::WitnessUse::Signature, Parameters::Monomorphic).is_ok()
}

/// A signature can quantify its own parameters. Such a binder does not
/// provide a monomorphic specialization for the implementation of its body.
pub(crate) fn closed_signature(ty: &TypeRef) -> bool {
    check_term(ty, crate::associated_types::WitnessUse::Signature, Parameters::LocallyBound).is_ok()
}

/// A typed call in a generic body can refer to the caller's lexical parameters.
/// The bytecode validator checks their IDs against that function's declaration.
pub(crate) fn witnessed_signature(ty: &TypeRef) -> bool {
    check_term(ty, crate::associated_types::WitnessUse::Signature, Parameters::CallerScope).is_ok()
}

/// Storage can own a polymorphic callable. Its local binders are part of
/// the value's declaration, while free parameters still require witnesses.
pub(crate) fn closed_storage(ty: &TypeRef) -> bool {
    check_term(ty, crate::associated_types::WitnessUse::Storage, Parameters::LocallyBound).is_ok()
}

#[derive(Clone, Copy)]
enum SignaturePart {
    Signature,
    Parameter(usize),
    Result,
}

/// Keep the outer callable position in the same bounded walk that checks
/// binders. Checking a component on its own would lose rank-2 binders.
pub(crate) fn check_callable_signature(ty: &TypeRef) -> Result<(), verum_common::Text> {
    check_term(ty, crate::associated_types::WitnessUse::Signature, Parameters::LocallyBound)
        .map_err(|(part, why)| {
            let location = match part {
                SignaturePart::Signature => "signature".into(),
                SignaturePart::Parameter(index) => format!("parameter {}", index + 1),
                SignaturePart::Result => "return type".into(),
            };
            format!("callable ownership has an unresolved semantic signature ({location}: {why})").into()
        })
}

fn check_term(
    ty: &TypeRef,
    scope: crate::associated_types::WitnessUse,
    parameters: Parameters,
) -> Result<(), (SignaturePart, &'static str)> {
    // A unary callable needs its argument and result live at the same time.
    // Wider signatures spill under the same node and depth budgets.
    let mut pending = smallvec::SmallVec::<[_; 2]>::new();
    pending.push((ty, 0u32, 0usize, scope, SignaturePart::Signature));
    let mut remaining = crate::types::MAX_TYPE_REF_NODES - 1;
    while let Some((ty, binders, depth, scope, part)) = pending.pop() {
        if depth >= crate::types::MAX_TYPE_REF_DEPTH {
            return Err((part, "type nesting limit exceeded"));
        }
        let child_binders = match ty {
            TypeRef::Generic(id) if parameters != Parameters::CallerScope && u32::from(id.0) >= binders =>
                return Err((part, "unbound type parameter")),
            TypeRef::AssociatedProjection { .. } => return Err((part, "unresolved associated type")),
            TypeRef::RecordFieldProjection { .. } => return Err((part, "unresolved record field type")),
            TypeRef::Rank2Function { type_param_count: 0, .. } =>
                return Err((part, "rank-2 function has no local type parameters")),
            TypeRef::Rank2Function { type_param_count, .. } if parameters != Parameters::Monomorphic =>
                binders + u32::from(*type_param_count),
            TypeRef::Rank2Function { .. } => return Err((part, "expected a monomorphic type")),
            TypeRef::Dynamic(_) => binders + 1,
            _ => binders,
        };
        let Some(child_scope) = scope.child_scope(ty) else { continue; };
        // A closed existential is an exact semantic argument. Its hidden
        // subject is local; free caller slots in every bound and equality
        // still require evidence. Layout is checked independently.
        let mut exhausted = false;
        let mut position = 0;
        ty.for_each_child(|child| {
            if remaining == 0 { exhausted = true; }
            else {
                remaining -= 1;
                let component = match ty {
                    // for_each_child visits parameters in order, then the result.
                    TypeRef::Function { params, .. } | TypeRef::Rank2Function { params, .. }
                        if depth == 0 => {
                            let index = position;
                            position += 1;
                            if index < params.len() { SignaturePart::Parameter(index) }
                            else { SignaturePart::Result }
                        }
                    _ => part,
                };
                pending.push((child, child_binders, depth + 1, child_scope, component));
            }
        });
        if exhausted { return Err((part, "type size limit exceeded")); }
    }
    Ok(())
}

#[cfg(test)]
mod record_projection_tests {
    use super::*;
    use crate::types::TypeId;

    #[test]
    fn record_projection_never_forms_a_concrete_instantiation() {
        let projection = TypeRef::RecordFieldProjection { owner: TypeId(2048), ordinal: 0 };
        assert!(!concrete(&projection));
        assert!(!concrete(&TypeRef::Tuple(vec![TypeRef::Concrete(TypeId::INT), projection.clone()])));
        assert!(!concrete(&TypeRef::Function {
            is_async: false,
            params: vec![], return_type: Box::new(projection), contexts: Default::default(),
        }));
        assert!(concrete(&TypeRef::Concrete(TypeId::INT)));
    }
}

/// Compact only the declared IDs: sparse shadow-witness padding is not an
/// unresolved parameter and must not become a 32769-entry mono key.
pub fn canonical_type_args(func: &FunctionDescriptor, args: &[TypeRef]) -> Option<Vec<TypeRef>> {
    canonical_argument_view(func, args).map(std::borrow::Cow::into_owned)
}

/// Borrow only the complete, unmodified input. Interpreter frames can move
/// the original table when declaration checking proves this identity.
pub(crate) fn canonical_argument_view<'a>(
    func: &FunctionDescriptor,
    args: &'a [TypeRef],
) -> Option<std::borrow::Cow<'a, [TypeRef]>> {
    use std::borrow::Cow;
    // Classification returns no concrete edge for malformed inputs. The
    // discovery entry points diagnose the original count before filtering.
    super::checked_witness_count(args.len() as u64).ok()?;
    if args.is_empty() {
        return None;
    }
    // A full compact vector binds by declaration order. Strictly
    // increasing IDs prove uniqueness, even for sparse shadow parameters.
    // Looking up those IDs in that same order would reproduce the input.
    // All other layouts keep substitution and its duplicate-ID semantics.
    if func.type_params.is_empty()
        || (args.len() == func.type_params.len()
            && func.type_params.windows(2).all(|pair| pair[0].id.0 < pair[1].id.0))
    {
        return args.iter().all(concrete).then_some(Cow::Borrowed(args));
    }
    if args.len() > func.type_params.len() {
        // Old metadata can omit actual const slots. Preserve a concrete
        // indexed vector in full; compacting it would erase specialization
        // identity and leave the body's LoadT for that slot unsubstituted.
        if args.iter().all(concrete) {
            return Some(Cow::Borrowed(args));
        }
        // Only identity padding of an old sparse witness can be discarded.
        // A real undeclared fact mixed with unknown slots is not a complete
        // instantiation and must not be silently truncated.
        if args.iter().enumerate().any(|(index, arg)| {
            !func.type_params.iter().any(|p| p.id.0 as usize == index)
                && !matches!(arg,TypeRef::Generic(id) if id.0 as usize == index)
        }) {
            return None;
        }
    }
    let actual = {
        let subst = TypeSubstitution::from_function(func, args).ok()?;
        func.type_params
            .iter()
            .map(|p| subst.get(p.id).cloned())
            .collect::<Option<Vec<_>>>()?
    };
    actual.iter().all(concrete).then_some(Cow::Owned(actual))
}

pub(super) fn call_target(module: &VbcModule, raw: u32, base: u32) -> Option<FunctionId> {
    let id = module.resolve_band_id(raw).or_else(|| {
        if crate::stub_ranges::is_stub_id(raw) {
            return None;
        }
        raw.checked_add(base).map(FunctionId)
    })?;
    module.get_function(id).map(|_| id)
}

/// Collect the concrete roots for a complete module, including declared
/// specializations and call-site witnesses in decoded or serialized bodies.
pub fn module_instantiations(module: &VbcModule) -> Result<InstantiationGraph, MonoPhaseError> {
    collect_instantiations(module, None)
}

/// Use the same entry and conservative implicit roots as executable lowering.
/// Library consumers must continue to consider every potential export.
pub fn program_instantiations(
    module: &VbcModule,
    expected: Option<&str>,
) -> Result<InstantiationGraph, MonoPhaseError> {
    let entry = match module.entry_main_for(expected) {
        crate::module::EntryMain::Unique { index } => Some(module.functions[index].id.0),
        verdict if expected.is_some() => {
            return Err(super::SpecializationError::InvalidWitness(
                format!("cannot resolve project entry {expected:?}: {verdict:?}"),
            ).into());
        }
        _ => None,
    };
    if !crate::reachability::scope_program_bodies(entry.is_some()) {
        return module_instantiations(module);
    }
    let reach = crate::reachability::analyze_for_program_discovery(module, entry.as_slice())
        .map_err(|error| super::SpecializationError::InvalidWitness(
            format!("cannot determine executable roots: {error}"),
        ))?;
    collect_instantiations(module, Some(&reach))
}

fn collect_instantiations(
    module: &VbcModule,
    reach: Option<&crate::reachability::Reachability>,
) -> Result<InstantiationGraph, MonoPhaseError> {
    let live = |id: FunctionId| reach.is_none_or(|r| r.reachable_ids.contains(&id.0));
    let mut graph = InstantiationGraph::new();
    let limit = MonoPhaseConfig::default().max_instantiations;
    discover_bodies(module, &mut graph, live, true, limit)?;
    graph.program_bodies = reach.map(|scope| scope.reachable_ids.iter().copied().collect());
    if let Some(sites) =
        super::RankedClosureSites::collect_scoped(module, graph.program_bodies.as_ref(), limit)?
    {
        sites.record(module, &mut graph, limit, &mut (0, 0))?;
    }
    Ok(graph)
}

/// Specialized code may expose a concrete destructor or method whose body
/// was outside the initial executable roots. Its own calls participate in
/// the same bounded worklist before any call operands are rewritten.
pub(super) fn expand_program<'a>(
    module: &VbcModule,
    graph: &mut InstantiationGraph,
    bodies: impl IntoIterator<Item = &'a [Instruction]>,
    ranked: Option<&mut super::RankedClosureSites>,
    ranked_count: &mut (usize, usize),
    limit: usize,
) -> Result<(), MonoPhaseError> {
    let Some(mut seen) = graph.program_bodies.take() else { return Ok(()) };
    let reach = crate::reachability::analyze_body_roots_incremental(module, bodies, &seen)
        .map_err(|error| super::SpecializationError::InvalidWitness(
            format!("cannot determine specialized function roots: {error}"),
        ))?;
    let new_body = |id: FunctionId| reach.reachable_ids.contains(&id.0) && !seen.contains(&id.0);
    if let Some(sites) = ranked {
        for function in &module.functions {
            if !new_body(function.id) {
                continue;
            }
            let decoded;
            let instrs = if let Some(instructions) = &function.instructions {
                instructions
            } else {
                let start = function.bytecode_offset as usize;
                let end = start.saturating_add(function.bytecode_length as usize);
                if end > module.bytecode.len() {
                    continue;
                }
                let Ok(d) = crate::bytecode::decode_instructions(&module.bytecode[start..end]) else {
                    continue;
                };
                decoded = d;
                &decoded
            };
            sites.observe(module, instrs, function.func_id_base, limit)?;
        }
        sites.record(module, graph, limit, ranked_count)?;
    }
    discover_bodies(module, graph, new_body, false, limit)?;
    seen.extend(reach.reachable_ids);
    graph.program_bodies = Some(seen);
    Ok(())
}

fn discover_bodies(
    module: &VbcModule,
    graph: &mut InstantiationGraph,
    live: impl Fn(FunctionId) -> bool,
    validate_all: bool,
    limit: usize,
) -> Result<(), MonoPhaseError> {
    for entry in module.specializations.iter().filter(|entry| live(entry.generic_fn)) {
        super::checked_witness_count(entry.type_args.len() as u64).map_err(super::SpecializationError::from)?;
        if let Some(declaration) = module.get_function(entry.generic_fn)
            && let Some(args) = canonical_type_args(declaration, &entry.type_args)
        {
            record_concrete_instantiation(graph, entry.generic_fn, args, limit)?;
        }
    }
    for function in &module.functions {
        if !validate_all && !live(function.id) {
            continue;
        }
        let decoded;
        let body = if let Some(instructions) = &function.instructions {
            instructions
        } else {
            let start = function.bytecode_offset as usize;
            let invalid = |message| super::SpecializationError::InvalidBytecode {
                offset: start,
                message,
            };
            let bytes = module.bytecode.get(start..)
                .and_then(|tail| tail.get(..function.bytecode_length as usize))
                .ok_or_else(|| invalid(format!("body of {:?} exceeds module bytecode", function.id)))?;
            decoded = crate::bytecode::decode_instructions(bytes)
                .map_err(|error| invalid(format!("cannot decode body of {:?}: {error}", function.id)))?;
            &decoded
        };
        // Decode every body and check the shape budget for every witness.
        // Unreachable call sites cannot request executable specializations.
        if !live(function.id) {
            for instruction in body {
                validate_instruction_witness(instruction)?;
            }
            continue;
        }
        discover_with_limit(module, body, function.func_id_base, graph, limit)
            .map_err(|error| witness_in_caller(module, function.id, &[], error))?;
    }
    Ok(())
}

/// Keep the declaring function on failures found after substitution as well
/// as on the initial scan. Instruction offsets are relative to that body.
pub(super) fn witness_in_caller(
    module: &VbcModule,
    caller: FunctionId,
    arguments: &[TypeRef],
    error: MonoPhaseError,
) -> MonoPhaseError {
    let MonoPhaseError::Specialization(super::SpecializationError::InvalidWitness(reason)) = error else {
        return error;
    };
    let name = module.get_function(caller)
        .and_then(|function| module.get_string(function.name))
        .unwrap_or("<unnamed>");
    let mut origin = verum_common::Text::from(name);
    if !arguments.is_empty() {
        origin.push_str("<");
        for (i, argument) in arguments.iter().enumerate() {
            if i != 0 {
                origin.push_str(", ");
            }
            origin.push_str(&module.display_type_ref(argument));
        }
        origin.push_str(">");
    }
    super::SpecializationError::InvalidWitness(format!("in `{origin}`: {reason}")).into()
}

/// Discover calls and closure creations carrying an exact body ID and complete args.
/// Bare CallM names are deliberately not candidates for this graph.
pub fn discover_call_instantiations(
    module: &VbcModule,
    instructions: &[Instruction],
    function_base: u32,
    graph: &mut InstantiationGraph,
) -> Result<(), MonoPhaseError> {
    discover_with_limit(module, instructions, function_base, graph, MonoPhaseConfig::default().max_instantiations)
}

fn validate_instruction_witness(instr: &Instruction) -> Result<(), MonoPhaseError> {
    // Oversized evidence is an error even if its last leaf would make
    // the call generic. Check before canonicalization can defer the edge.
    let operands = match instr {
        Instruction::CallG { type_args, .. } | Instruction::SetCallWitness { type_args } => type_args.as_slice(),
        Instruction::NewClosure { lexical_types, .. }
        | Instruction::Spawn { lexical_types, .. } => lexical_types.as_slice(),
        Instruction::BindProtocolReceiver { receiver, application } => {
            super::substitution::validate_witness_shape(application).map_err(super::SpecializationError::from)?;
            std::slice::from_ref(receiver)
        }
        Instruction::CallClosureTyped { type_ref, .. } | Instruction::BindMethodReceiver { type_ref } | Instruction::DropTyped { type_ref, .. }
        | Instruction::HeapSlot { type_ref, .. } =>
            std::slice::from_ref(type_ref),
        Instruction::ProvideContextMethods { receiver, .. } => std::slice::from_ref(receiver),
        _ => return Ok(()),
    };
    super::checked_witness_count(operands.len() as u64).map_err(super::SpecializationError::from)?;
    for ty in operands {
        super::substitution::validate_witness_shape(ty).map_err(super::SpecializationError::from)?;
    }
    Ok(())
}

pub(super) fn discover_with_limit(
    module: &VbcModule,
    instructions: &[Instruction],
    function_base: u32,
    graph: &mut InstantiationGraph,
    limit: usize,
) -> Result<(), MonoPhaseError> {
    for (index, instr) in instructions.iter().enumerate() {
        validate_instruction_witness(instr)?;
        if let Instruction::ProvideContextMethods { ctx_type, receiver, methods, .. } = instr
            && concrete(receiver) {
            let context = module.structural_context(*ctx_type)
                .map_err(|error| super::SpecializationError::InvalidWitness(error.to_string()))?;
            for (ordinal, target) in methods.iter().enumerate() {
                let arguments = module.context_method_arguments(context, ordinal, receiver, *target)
                    .map_err(|error| super::SpecializationError::InvalidWitness(error.to_string()))?;
                if !arguments.is_empty() && arguments.iter().all(concrete) {
                    record_concrete_instantiation(graph, *target, arguments.into(), limit)?;
                }
            }
        }
        for (callee, args) in concrete_call(module, instr, function_base)
            .into_iter()
            .chain(concrete_drop_calls(module, instr))
            .chain(bound_method_call(module, index.checked_sub(1).map(|i| &instructions[i]), instr, instructions.get(index + 1))
                .map_err(|reason| super::SpecializationError::InvalidWitness(
                    format!("instruction {index}: {reason}")
                ))?.into_iter().filter(|(_, args)| !args.is_empty()))
        {
            record_concrete_instantiation(
                graph,
                callee,
                args,
                limit,
            )?;
        }
    }
    Ok(())
}

/// A sidecar authorizes only its adjacent CallM. Nested discovery revisits the
/// same pair after the caller's generic arguments have become concrete.
pub(super) fn bound_method_call(
    module: &VbcModule,
    previous: Option<&Instruction>,
    witness: &Instruction,
    call: Option<&Instruction>,
) -> Result<Vec<(FunctionId, Vec<TypeRef>)>, String> {
    let Some(Instruction::CallM {
        method_id, args, ..
    }) = call
    else {
        return Ok(Vec::new());
    };
    let method = crate::types::StringId(*method_id);
    let (receiver, application) = match witness {
        Instruction::BindProtocolReceiver { receiver, application } if concrete(receiver) && concrete(application) =>
            (receiver, Some(application)),
        Instruction::BindMethodReceiver { type_ref } if concrete(type_ref) => (type_ref, None),
        Instruction::SetCallWitness { type_args } => {
            return Ok(module.witnessed_source_method(method, args.count, type_args)?.into_iter().collect());
        }
        _ => return Ok(Vec::new()),
    };
    let method_arguments = match previous {
        Some(Instruction::SetCallWitness { type_args }) => type_args.as_slice(),
        _ => &[],
    };
    if !method_arguments.iter().all(concrete) {
        return Ok(Vec::new());
    }
    if let Some(object) = module.object_method_receiver(receiver, method) {
        return Ok(module
            .object_method_candidates(object, method, args.count, application, method_arguments)?
            .into_iter()
            .map(|(_, id, arguments)| (id, arguments))
            .collect());
    }
    Ok(module
        .try_applied_bound_method(receiver, method, args.count, application, method_arguments)?
        .into_iter()
        .collect())
}

/// Reuse discovery's declaration and sidecar rules for executable edges.
/// A dispatch through an object remains open even with a single local owner.
#[allow(dead_code)]
pub(crate) fn closed_method_bodies(
    module: &VbcModule, instructions: &[Instruction], index: usize,
) -> Option<smallvec::SmallVec<[FunctionId; 2]>> {
    closed_method_bodies_with_defer(module, instructions, index, false)
}

/// Same as [`closed_method_bodies`], with an optional pre-mono deferral mode
/// (T5583 / M3B-1B): during pre-specialization program discovery, a concrete
/// witnessed call targeting a generic method (`!arguments.is_empty()`) with a
/// valid definition and no broken specialization receipt is deferred (returns
/// `Some(empty)`) rather than falling through to an unqualified bare-name
/// `CallM` avalanche. `discover_with_limit` schedules `(generic, arguments)`,
/// `MonomorphizationPhase` specializes it, and `expand_program` traces the
/// concrete specialized body.
pub(crate) fn closed_method_bodies_with_defer(
    module: &VbcModule,
    instructions: &[Instruction],
    index: usize,
    defer_concrete: bool,
) -> Option<smallvec::SmallVec<[FunctionId; 2]>> {
    let call @ Instruction::CallM {
        receiver: call_receiver,
        method_id,
        args,
        ..
    } = instructions.get(index)?
    else {
        return None;
    };
    let method = crate::types::StringId(*method_id);
    let prefix = index.checked_sub(1).and_then(|i| instructions.get(i));
    let receiver = match prefix {
        Some(Instruction::BindMethodReceiver { type_ref }) => Some(type_ref),
        Some(Instruction::BindProtocolReceiver { receiver, .. }) => Some(receiver),
        Some(Instruction::SetCallWitness { .. }) => None,
        Some(Instruction::LoadT {
            dst,
            type_ref: TypeRef::Concrete(type_id),
        }) if dst == call_receiver => {
            let selector = module.get_string(method)?;
            return module.source_static_type_bodies(*type_id, selector, args.count);
        }
        _ => {
            // Without a sidecar the native call can still select an instance
            // by its complete selector and declared receiver convention.
            // Never replace an unresolved witness with a name lookup.
            let selector = module.get_string(method)?;
            if !selector.contains('.') || selector.starts_with("dyn:") {
                return None;
            }
            return module.source_instance_bodies(selector, args.count);
        }
    };
    let witness = prefix?;

    if let Some(object) = receiver.and_then(|ty| module.object_method_receiver(ty, method)) {
        let application = match witness {
            Instruction::BindProtocolReceiver { application, .. } => Some(application),
            _ => None,
        };
        let previous = index.checked_sub(2).and_then(|i| instructions.get(i));
        let method_arguments = match previous {
            Some(Instruction::SetCallWitness { type_args }) => type_args.as_slice(),
            _ => &[],
        };
        if !receiver.is_some_and(concrete)
            || !application.is_none_or(concrete)
            || !method_arguments.iter().all(concrete)
        {
            return None;
        }
        let candidates = module
            .object_method_candidates(object, method, args.count, application, method_arguments)
            .ok()?;
        if candidates.is_empty() {
            return None;
        }
        let mut resolved = smallvec::SmallVec::new();
        for (_owner, generic, arguments) in candidates {
            if let Some(id) = module.specialized_function_id(generic, &arguments) {
                if module.get_function(id).is_none() {
                    return None;
                }
                if !resolved.contains(&id) {
                    resolved.push(id);
                }
            } else {
                let can_defer_generic = !arguments.is_empty()
                    && module
                        .get_function(generic)
                        .is_some_and(|f| f.has_definition())
                    && !module.specializations.iter().any(|entry| {
                        entry.generic_fn == generic && entry.type_args == arguments
                    });
                if defer_concrete && can_defer_generic {
                    continue;
                }
                return None;
            }
        }
        return Some(resolved);
    }
    let previous = index.checked_sub(2).and_then(|i| instructions.get(i));
    let targets = bound_method_call(module, previous, witness, Some(call)).ok()?;
    let [(generic, arguments)] = targets.as_slice() else { return None };
    let Some(id) = module.specialized_function_id(*generic, arguments) else {
        // Discovery precedes specialization. A complete source selector
        // and concrete witness already establish which generic declaration
        // to visit. The CallM itself still requests its concrete body.
        // A missing or non-unique body for an existing receipt is not
        // evidence for narrowing a runtime dispatch.
        let can_defer_generic = !arguments.is_empty()
            && module.get_function(*generic)?.has_definition()
            && !module.specializations.iter().any(|entry| {
                entry.generic_fn == *generic && entry.type_args == *arguments
            });
        if defer_concrete && can_defer_generic {
            return Some(smallvec::SmallVec::new());
        }
        if matches!(witness, Instruction::SetCallWitness { .. })
            && !module.get_string(method)?.starts_with("dyn:")
            && can_defer_generic
        {
            return Some(smallvec::smallvec![*generic]);
        }
        return None;
    };
    let target = module.get_function(id)?;
    if target.params.len() == usize::from(args.count) {
        return Some(smallvec::smallvec![id]);
    }
    let name = module.get_string(target.name)?;
    if module.source_instance_method(name, args.count) == Some(id) {
        return Some(smallvec::smallvec![id]);
    }
    if defer_concrete
        && target.has_definition()
        && target.params.len() == usize::from(args.count) + 1
        && target
            .params
            .first()
            .and_then(|p| module.get_string(p.name))
            == Some("self")
    {
        return Some(smallvec::smallvec![id]);
    }
    None
}

/// Destruction can call generic user glue even though it has no CallG operand.
/// Deferred declarations are revisited after specialization; missing evidence
/// remains a runtime/native refusal, not an invented monomorphization edge.
pub(super) fn concrete_drop_calls(
    module: &VbcModule,
    instr: &Instruction,
) -> Vec<(FunctionId, Vec<TypeRef>)> {
    let Some(type_ref) = crate::drop_plan::destruction_operand(instr) else {
        return Vec::new();
    };
    if !concrete(type_ref) {
        return Vec::new();
    }
    crate::drop_plan::build(module, type_ref)
        .map(|plan| {
            plan.generic_calls()
                .into_iter()
                .map(|(id, args)| (id, args.into()))
                .collect()
        })
        .unwrap_or_default()
}

/// Initial sites and nested sites have the same fail-closed resource policy.
pub fn record_concrete_instantiation(
    graph: &mut InstantiationGraph,
    callee: FunctionId,
    args: Vec<TypeRef>,
    limit: usize,
) -> Result<(), MonoPhaseError> {
    super::checked_witness_count(args.len() as u64).map_err(super::SpecializationError::from)?;
    args.iter().try_for_each(super::substitution::validate_witness_shape)
        .map_err(super::SpecializationError::from)?;
    if !graph.contains(callee, &args) && graph.len() >= limit {
        return Err(MonoPhaseError::ResourceLimit {
            resource: "instantiation count",
            limit,
        });
    }
    graph.record(super::InstantiationRequest::new(callee, args, SourceLocation::default()));
    Ok(())
}

pub(crate) fn concrete_call(
    module: &VbcModule,
    instr: &Instruction,
    base: u32,
) -> Option<(FunctionId, Vec<TypeRef>)> {
    let (func_id, type_args, requires_full_roster) = match instr {
        Instruction::CallG { func_id, type_args, .. } => (func_id, type_args, false),
        Instruction::NewClosure { func_id, lexical_types, .. }
        | Instruction::Spawn { func_id, lexical_types, .. } => (func_id, lexical_types, true),
        _ => return None,
    };
    let callee = call_target(module, *func_id, base)?;
    let func = module.get_function(callee)?;
    // Creation operands are always compact declaration-ordered arguments,
    // unlike legacy CallG padding. Missing or surplus entries are not an edge.
    if requires_full_roster && (type_args.is_empty() || type_args.len() != func.type_params.len()) {
        return None;
    }
    if func.bytecode_length == 0
        && func
            .instructions
            .as_ref()
            .is_none_or(|body| body.is_empty())
    {
        return None;
    }
    if !func.is_generic
        && func.type_params.is_empty()
        && !func.params.iter().any(|p| p.type_ref.is_generic())
        && !func.return_type.is_generic()
        && !type_args
            .iter()
            .any(|t| matches!(t, TypeRef::ConstValue(_) | TypeRef::ConstSequence(_)))
    {
        return None;
    }
    canonical_type_args(func, type_args).map(|args| (callee, args))
}
