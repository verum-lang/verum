//! Resolve only declaration-carried associated assignments.
//!
//! Applied families require a declaration-local telescope. Until that evidence
//! is present, consumers retain the full projection instead of guessing from a
//! method name or replacing the projection with its receiver.
use crate::{VbcError, VbcResult, module::VbcModule, mono::TypeSubstitution,
    types::{ProtocolApplication, ProtocolId, StringId, TypeDescriptor, TypeId, TypeRef}};
use verum_ast::source_implementation::AssociatedImplementationSource;
use verum_common::{List, Text};

/// Declaration and name IDs belong to one table. Source production and the
/// serialized module use different name pools but interpret equations alike.
pub(crate) trait DeclarationLookup {
    fn descriptor(&self, id: TypeId) -> Option<&TypeDescriptor>;
    fn spelling(&self, id: StringId) -> Option<&str>;
}

impl DeclarationLookup for VbcModule {
    fn descriptor(&self, id: TypeId) -> Option<&TypeDescriptor> { self.get_type(id) }
    fn spelling(&self, id: StringId) -> Option<&str> { self.get_string(id) }
}

pub(crate) fn declared_members(protocol: &TypeDescriptor) -> Option<impl Iterator<Item = (&str, usize)>> {
    let source = protocol.source_declaration.as_ref()?;
    let body = match &source.body {
        verum_ast::TypeDeclBody::Protocol(body) | verum_ast::TypeDeclBody::Coinductive(body) => body,
        _ => return None,
    };
    Some(body.items.iter().filter_map(|item| match &item.kind {
        verum_ast::decl::ProtocolItemKind::Type { name, type_params, .. } => Some((name.as_str(), type_params.len())),
        _ => None,
    }))
}

/// A reference has its own complete storage representation. Operations that
/// inspect a semantic signature, including calls to user code, need its target.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum WitnessUse { Signature, Storage, CallableContract }

impl WitnessUse {
    pub(crate) fn child_scope(self, ty: &TypeRef) -> Option<Self> {
        match ty {
            TypeRef::Reference { .. } if self == Self::Storage => None,
            TypeRef::Function { .. } | TypeRef::Rank2Function { .. } | TypeRef::Dynamic(_)
                if self == Self::Storage => Some(Self::Signature),
            _ => Some(self),
        }
    }
}

/// Resolve a plain associated assignment from the receiver's exact descriptor.
/// Missing or ambiguous evidence remains unresolved. Invalid carriers fail.
pub fn resolve_projection(
    module: &VbcModule,
    base: &TypeRef,
    qualifier: Option<&ProtocolApplication>,
    assoc: &str,
    arguments: &[TypeRef],
) -> VbcResult<Option<TypeRef>> {
    let mut remaining = MAX_EXPANSION_NODES;
    projection_in(module, base, qualifier, assoc, arguments, 0, &mut remaining)
}

const MAX_EXPANSION_NODES: usize = 16_384;

fn spend(depth: usize, remaining: &mut usize) -> VbcResult<()> {
    if depth > crate::mono::MAX_TYPE_REF_DEPTH || *remaining == 0 {
        return Err(VbcError::AssociatedType("associated-type expansion exceeds the type nesting or work limit".into()));
    }
    *remaining -= 1;
    Ok(())
}

fn nominal_subject<'a, 'b>(
    declarations: &'a impl DeclarationLookup, subject: &'b TypeRef,
) -> VbcResult<Option<(&'a TypeDescriptor, &'b [TypeRef])>> {
    let (id, args) = match subject {
        TypeRef::Concrete(id) => (*id, &[][..]),
        TypeRef::Instantiated { base, args } => (*base, args.as_slice()),
        _ => return Ok(None),
    };
    let Some(owner) = declarations.descriptor(id) else { return Ok(None); };
    if owner.type_params.len() != args.len() {
        return Err(VbcError::AssociatedType("associated receiver argument count differs from its declaration".into()));
    }
    Ok(Some((owner, args)))
}

/// Resolve a written requirement against the actual argument and its retained
/// implementation head. A short spelling only identifies a declaration in
/// the same lexical module. Imported aliases need independent binding evidence.
fn required_protocol(
    declarations: &impl DeclarationLookup, argument: &TypeRef, lexical: &str, path: &str,
    depth: usize, remaining: &mut usize,
) -> VbcResult<Option<ProtocolId>> {
    spend(depth, remaining)?;
    let Some((owner, arguments)) = nominal_subject(declarations, argument)? else { return Ok(None); };
    let mut selected = None;
    for row in &owner.protocols {
        spend(depth, remaining)?;
        let Some(protocol) = declarations.descriptor(TypeId(row.protocol.0)) else { return Ok(None); };
        let Some(name) = declarations.spelling(protocol.name) else { return Ok(None); };
        let Some(origin) = protocol.origin_module.and_then(|id| declarations.spelling(id)) else { return Ok(None); };
        let canonical = crate::module::qualify_module_name(origin, name);
        let matches = if path.contains('.') { canonical == path }
            else { origin == lexical && canonical == crate::module::qualify_module_name(lexical, path) };
        if !matches { continue; }
        if !protocol.type_params.is_empty() || declared_members(protocol).is_none() { return Ok(None); }
        let Some(source) = &row.source_implementation else { return Ok(None); };
        if let Some((id, previous)) = selected {
            if id != row.protocol || previous != source { return Ok(None); }
            continue;
        }
        let Some(requirements) = source.uniform_requirements() else { return Ok(None); };
        if requirements.len() != arguments.len() || (requirements.iter().any(|list| !list.is_empty())
            && bound_evidence(declarations, source, requirements, arguments, depth + 1, remaining)?.is_none()) {
            return Ok(None);
        }
        selected = Some((row.protocol, source));
    }
    Ok(selected.map(|(id, _)| id))
}

fn bound_evidence(
    declarations: &impl DeclarationLookup, source: &AssociatedImplementationSource,
    requirements: &[List<Text>], arguments: &[TypeRef], depth: usize, remaining: &mut usize,
) -> VbcResult<Option<Vec<Vec<ProtocolId>>>> {
    if requirements.len() != arguments.len() { return Ok(None); }
    let mut evidence = Vec::with_capacity(arguments.len());
    for (bounds, argument) in requirements.iter().zip(arguments) {
        let mut protocols = Vec::with_capacity(bounds.len());
        for path in bounds {
            let Some(id) = required_protocol(declarations, argument, source.origin_module(), path, depth, remaining)?
                else { return Ok(None); };
            protocols.push(id);
        }
        evidence.push(protocols);
    }
    Ok(Some(evidence))
}

impl VbcModule {
    /// Check the requested Heap element against its allocating type, including
    /// all declared protocol requirements when the owner has been erased.
    pub fn heap_element_matches(&self, allocated: &TypeRef, requested: &TypeRef) -> VbcResult<bool> {
        match requested {
            TypeRef::Dynamic(object) if !matches!(allocated, TypeRef::Dynamic(_)) =>
                allocation_satisfies(self, allocated, object),
            _ => Ok(allocated == requested),
        }
    }
}

fn allocation_satisfies(
    module: &VbcModule, issued: &TypeRef, object: &crate::types::DynamicProtocolType,
) -> VbcResult<bool> {
    if object.bounds.is_empty() { return Ok(false); }
    let mut remaining = crate::types::MAX_TYPE_REF_NODES;
    for application in &object.bounds {
        // The retained uniform heads describe parameterless applications.
        // A parameterized implementation needs its instantiated argument row.
        if !application.args.is_empty() { return Ok(false); }
        let Some(protocol) = module.get_type(TypeId(application.protocol.0)) else { return Ok(false); };
        let Some(name) = module.get_string(protocol.name) else { return Ok(false); };
        let Some(origin) = protocol.origin_module.and_then(|id| module.get_string(id)) else { return Ok(false); };
        let qualified = crate::module::qualify_module_name(origin, name);
        if required_protocol(module, issued, origin, &qualified, 0, &mut remaining)? != Some(application.protocol) {
            return Ok(false);
        }
    }
    let mut opening = TypeSubstitution::empty();
    opening.bind(crate::types::TypeParamId(0), issued.clone());
    for binding in &object.bindings {
        if !object.bounds.contains(&binding.owner) { return Ok(false); }
        let Some(actual) = projection_in(module, issued, Some(&binding.owner), &binding.member,
            &[], 0, &mut remaining)? else { return Ok(false); };
        if instantiate_witness(module, &opening, &binding.value)? != actual { return Ok(false); }
    }
    Ok(true)
}

/// Select the owner of T.Member before substituting the concrete T. Two
/// unrelated inputs can have the same value type and implement homonymous members.
fn qualify_equation(
    declarations: &impl DeclarationLookup, owner: &TypeDescriptor, evidence: &[Vec<ProtocolId>],
    ty: &mut TypeRef, depth: usize, remaining: &mut usize,
) -> VbcResult<bool> {
    spend(depth, remaining)?;
    if matches!(ty, TypeRef::Rank2Function { .. } | TypeRef::Dynamic(_) | TypeRef::RecordFieldProjection { .. }) {
        // These forms introduce a separate declaration scope.
        return Ok(false);
    }
    if let TypeRef::AssociatedProjection { base, qualifier, assoc, args } = ty {
        let TypeRef::Generic(id) = base.as_ref() else { return Ok(false); };
        let Some(slot) = owner.type_params.iter().position(|formal| formal.id == *id) else { return Ok(false); };
        let mut selected = None;
        for &protocol in &evidence[slot] {
            if qualifier.as_ref().is_some_and(|q| q.protocol != protocol || !q.args.is_empty()) { continue; }
            let Some(mut members) = declarations.descriptor(TypeId(protocol.0)).and_then(declared_members)
                else { return Ok(false); };
            if members.any(|(name, arity)| name == assoc && arity == args.len()) {
                if selected.is_some_and(|prior| prior != protocol) { return Ok(false); }
                selected = Some(protocol);
            }
        }
        let Some(protocol) = selected else { return Ok(false); };
        *qualifier = Some(ProtocolApplication { protocol, args: Vec::new() });
    }
    let mut complete = true;
    ty.try_for_each_child_mut(|child| {
        if complete { complete = qualify_equation(declarations, owner, evidence, child, depth + 1, remaining)?; }
        Ok::<_, VbcError>(())
    })?;
    Ok(complete)
}

fn projection_in(
    declarations: &impl DeclarationLookup,
    base: &TypeRef,
    qualifier: Option<&ProtocolApplication>,
    assoc: &str,
    arguments: &[TypeRef],
    depth: usize, remaining: &mut usize,
) -> VbcResult<Option<TypeRef>> {
    if !arguments.is_empty() { return Ok(None); }
    let Some((owner, arguments)) = nominal_subject(declarations, base)? else { return Ok(None); };
    if qualifier.is_some_and(|application| !application.args.is_empty()) { return Ok(None); }
    let mut selected: Option<&crate::types::ProtocolImpl> = None;
    for row in &owner.protocols {
        if qualifier.is_some_and(|application| application.protocol != row.protocol) { continue; }
        let Some(protocol) = declarations.descriptor(TypeId(row.protocol.0)) else { return Ok(None); };
        let Some(mut members) = declared_members(protocol) else { return Ok(None); };
        let Some((_, arity)) = members.find(|(name, _)| *name == assoc) else { continue; };
        // An erased equation is still a declaration of this member. It cannot
        // make a competing protocol the unique owner of an unqualified name.
        if !protocol.type_params.is_empty() || arity != 0 { return Ok(None); }
        if let Some(previous) = selected {
            if row.protocol != previous.protocol || row.source_implementation != previous.source_implementation
                || row.associated_types != previous.associated_types
            { return Ok(None); }
        } else {
            selected = Some(row);
        }
    }
    let Some(row) = selected else { return Ok(None); };
    let mut equations = row.associated_types.iter().filter(|(name, _)| declarations.spelling(*name) == Some(assoc));
    let Some((_, body)) = equations.next() else { return Ok(None); };
    if equations.next().is_some() { return Ok(None); }
    let Some(source) = &row.source_implementation else { return Ok(None); };
    let substitution = TypeSubstitution::new(&owner.type_params, arguments);
    if source.has_unconditional_member(assoc) {
        return Ok(Some(substitution.apply(body)?));
    }
    let Some(required) = source.uniform_member_requirements(assoc) else { return Ok(None); };
    let Some(evidence) = bound_evidence(declarations, source, required, arguments, depth + 1, remaining)?
        else { return Ok(None); };
    // Check the stored term's depth and node budget before constructing a copy.
    let mut qualified = TypeSubstitution::empty().apply(body)?;
    if !qualify_equation(declarations, owner, &evidence, &mut qualified, depth + 1, remaining)? { return Ok(None); }
    Ok(Some(substitution.apply(&qualified)?))
}

/// Instantiate the declaration's binders before reducing their associated members.
/// VM frame arguments and native specializations share this exact boundary.
pub(crate) fn instantiate_witness(
    declarations: &impl DeclarationLookup,
    substitution: &TypeSubstitution,
    ty: &TypeRef,
) -> VbcResult<TypeRef> {
    let mut result = substitution.apply(ty)?;
    normalize_projections(declarations, &mut result)?;
    Ok(result)
}

pub(crate) fn instantiate_storage(
    declarations: &impl DeclarationLookup,
    substitution: &TypeSubstitution,
    ty: &TypeRef,
) -> VbcResult<TypeRef> {
    let mut result = substitution.apply(ty)?;
    normalize_for(declarations, &mut result, WitnessUse::Storage)?;
    Ok(result)
}

/// Normalize declaration-backed associated assignments throughout a witness.
/// An unresolved member stays explicit for the consumer that requires it.
/// Bound both depth and expansion work, including branching recursive families.
pub(crate) fn normalize_projections(declarations: &impl DeclarationLookup, ty: &mut TypeRef) -> VbcResult<()> {
    normalize_for(declarations, ty, WitnessUse::Signature)
}

pub(crate) fn normalize_for(declarations: &impl DeclarationLookup, ty: &mut TypeRef, scope: WitnessUse) -> VbcResult<()> {
    fn normalize(
        declarations: &impl DeclarationLookup,
        ty: &mut TypeRef,
        scope: WitnessUse,
        depth: usize,
        remaining: &mut usize,
    ) -> VbcResult<()> {
        spend(depth, remaining)?;
        if scope == WitnessUse::CallableContract
            && let Some(owner) = ty.base_type_id().and_then(|id| declarations.descriptor(id))
            && owner.kind == crate::types::TypeKind::Alias
            && owner.source_declaration.is_none()
            && !matches!(owner.resource_discipline,
                verum_common::ResourceDiscipline::Affine | verum_common::ResourceDiscipline::Linear)
        {
            // Aliases with extra source obligations keep their nominal witness.
            // A plain alias forwards only its own explicit target and arguments.
            let args = match ty {
                TypeRef::Concrete(_) => &[][..],
                TypeRef::Instantiated { args, .. } => args.as_slice(),
                _ => unreachable!("only concrete and instantiated types have alias declarations"),
            };
            let target = owner.alias_target.as_ref().filter(|_| args.len() == owner.type_params.len())
                .ok_or_else(|| VbcError::AssociatedType("callable alias lacks its declared target or arguments".into()))?;
            if matches!(target, TypeRef::Concrete(TypeId::UNIT | TypeId::PTR))
                && owner.alias_target_name.and_then(|name| declarations.spelling(name))
                    .and_then(TypeId::from_well_known_scalar_name) != target.base_type_id()
            {
                return Err(VbcError::AssociatedType("callable alias lacks scalar declaration evidence".into()));
            }
            *ty = TypeSubstitution::new(&owner.type_params, args).apply(target)?;
            return normalize(declarations, ty, scope, depth + 1, remaining);
        }
        let Some(child_scope) = scope.child_scope(ty) else { return Ok(()); };
        ty.try_for_each_child_mut(|child| normalize(declarations, child, child_scope, depth + 1, remaining))?;
        if let TypeRef::AssociatedProjection { base, qualifier, assoc, args } = ty
            && let Some(result) = projection_in(declarations, base, qualifier.as_ref(), assoc, args, depth, remaining)?
        {
            if result == *ty { return Err(VbcError::AssociatedType("cyclic associated-type binding".into())); }
            *ty = result;
            normalize(declarations, ty, child_scope, depth + 1, remaining)?;
        }
        Ok(())
    }
    let mut remaining = MAX_EXPANSION_NODES;
    normalize(declarations, ty, scope, 0, &mut remaining)
}
