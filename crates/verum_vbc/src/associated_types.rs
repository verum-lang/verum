//! Resolve only declaration-carried associated assignments.
//!
//! Applied families require a declaration-local telescope. Until that evidence
//! is present, consumers retain the full projection instead of guessing from a
//! method name or replacing the projection with its receiver.
use crate::{VbcError, VbcResult, module::VbcModule, mono::TypeSubstitution,
    types::{ProtocolApplication, ProtocolId, StringId, TypeDescriptor, TypeId, TypeRef}};
use std::borrow::Cow;
use verum_ast::{decl::ImplDecl, source_implementation::AssociatedImplementationSource};
use verum_common::{List, Text};

/// Declaration and name IDs belong to one table. Source production and the
/// serialized module use different name pools but interpret equations alike.
pub(crate) trait DeclarationLookup {
    fn descriptor(&self, id: TypeId) -> Option<&TypeDescriptor>;
    fn spelling(&self, id: StringId) -> Option<&str>;
    fn implementation<'a>(&'a self, _owner: TypeId, _row: usize, source: &'a AssociatedImplementationSource)
        -> Result<Cow<'a, ImplDecl>, Text>
    {
        source.declaration_ref().map(Cow::Borrowed)
    }
    /// A target in the implementation's own source scope. An ambiguous mount stays absent.
    fn closed_nominal(&self, owner: &str, path: &str) -> Option<TypeId>;
}

impl DeclarationLookup for VbcModule {
    fn descriptor(&self, id: TypeId) -> Option<&TypeDescriptor> { self.get_type(id) }
    fn spelling(&self, id: StringId) -> Option<&str> { self.get_string(id) }
    fn implementation<'a>(&'a self, owner: TypeId, row: usize, _source: &'a AssociatedImplementationSource)
        -> Result<Cow<'a, ImplDecl>, Text>
    {
        self.implementation_declaration(owner, row).map(Cow::Borrowed)
    }
    fn closed_nominal(&self, owner: &str, path: &str) -> Option<TypeId> {
        let declared = |qualified: &str| self.qualified_declaration_id(qualified);
        let local = crate::module::qualify_module_name(owner, path);
        if let Some(selected) = declared(&local) { return selected; }
        let mounts = self.declaration_type_bindings.get(&Text::from(owner));
        let binding = |name: &str| mounts?.get(&Text::from(name));
        let (head, tail) = path.split_once('.').unwrap_or((path, ""));
        if let Some(target) = binding(path) { return declared(target.as_deref()?).flatten(); }
        if let Some(target) = binding(head) { return declared(&format!("{}.{tail}", target.as_deref()?)).flatten(); }
        if path.contains('.') { declared(path).flatten() } else { TypeId::from_well_known_scalar_name(path) }
    }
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

/// Resolve the written requirement in its declaring module, then check the
/// actual argument's implementation of that exact protocol.
fn required_protocol(
    declarations: &impl DeclarationLookup, argument: &TypeRef, lexical: &str, path: &str,
    depth: usize, remaining: &mut usize,
) -> VbcResult<Option<ProtocolId>> {
    spend(depth, remaining)?;
    let Some((owner, arguments)) = nominal_subject(declarations, argument)? else { return Ok(None); };
    let Some(required) = declarations.closed_nominal(lexical, path) else { return Ok(None); };
    let mut selected = None;
    for row in &owner.protocols {
        spend(depth, remaining)?;
        if row.protocol.0 != required.0 { continue; }
        let Some(protocol) = declarations.descriptor(TypeId(row.protocol.0)) else { return Ok(None); };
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
            _ if allocated == requested => Ok(true),
            _ => crate::type_identity::same_heap_element(self, allocated, requested)
                .map_err(VbcError::HeapElementType),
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

/// A closed implementation can select one application of a nominal type, even
/// though its equation cannot be installed in the owner's universal binder table.
/// Both the receiver and the member are read in this implementation's lexical scope.
enum ClosedMember {
    DifferentHead,
    Inherited,
    Value(TypeRef),
}

fn closed_source_type(
    declarations: &impl DeclarationLookup, owner: &str, ty: &verum_ast::Type,
    receiver: Option<&TypeRef>, depth: usize, remaining: &mut usize,
) -> VbcResult<Option<TypeRef>> {
    use verum_ast::ty::{PathSegment, TypeKind};
    spend(depth, remaining)?;
    if let Some(name) = ty.kind.primitive_name() {
        let id = match &ty.kind {
            TypeKind::Unit => Some(TypeId::UNIT),
            TypeKind::Never => Some(TypeId::NEVER),
            _ => TypeId::from_well_known_scalar_name(name),
        };
        return Ok(id.map(TypeRef::Concrete));
    }
    let (path, args) = match &ty.kind {
        TypeKind::Path(path) => (path, &[][..]),
        TypeKind::Generic { base, args } => {
            let TypeKind::Path(path) = &base.kind else { return Ok(None); };
            (path, args.as_slice())
        }
        _ => return Ok(None),
    };
    let mut written = Text::new();
    for segment in &path.segments {
        spend(depth, remaining)?;
        let PathSegment::Name(name) = segment else { return Ok(None); };
        if !written.is_empty() { written.push('.'); }
        written.push_str(name.as_str());
    }
    if written == "Self" && args.is_empty() { return Ok(receiver.cloned()); }
    let Some(id) = declarations.closed_nominal(owner, &written) else { return Ok(None); };
    // Pointer-width signedness and source aliases need more evidence than the ABI ID.
    if id == TypeId::PTR { return Ok(None); }
    match declarations.descriptor(id) {
        Some(ty) if ty.kind == crate::types::TypeKind::Alias || ty.type_params.len() != args.len() => return Ok(None),
        Some(ty) if !args.is_empty() => {
            let Some(source) = &ty.source_declaration else { return Ok(None); };
            if !source.value_params.is_empty() || source.generics.len() != args.len()
                || !source.generics.iter().all(|p| matches!(p.kind, verum_ast::ty::GenericParamKind::Type { .. })) {
                return Ok(None);
            }
        }
        None if !args.is_empty() => return Ok(None),
        _ => {}
    }
    if args.is_empty() { return Ok(Some(TypeRef::Concrete(id))); }
    let mut values = List::new();
    for arg in args {
        let verum_ast::ty::GenericArg::Type(arg) = arg else { return Ok(None); };
        let Some(value) = closed_source_type(declarations, owner, arg, receiver, depth + 1, remaining)?
            else { return Ok(None); };
        values.push(value);
    }
    Ok(Some(TypeRef::instantiated(id, values)))
}

fn closed_member(
    declarations: &impl DeclarationLookup, owner: &str, implementation: &ImplDecl,
    row: &crate::types::ProtocolImpl, actual: &TypeRef, application: &[TypeRef],
    member: &str, depth: usize, remaining: &mut usize,
) -> VbcResult<Option<ClosedMember>> {
    use verum_ast::decl::{ImplItemKind, ImplKind};
    let ImplKind::Protocol { protocol, protocol_args, for_type } = &implementation.kind else { return Ok(None); };
    if !implementation.generics.is_empty() || implementation.specialize_attr.is_some()
        || implementation.generic_where_clause.iter().chain(&implementation.meta_where_clause)
            .any(|clause| !clause.predicates.is_empty()) { return Ok(None); }
    if declarations.closed_nominal(owner, &protocol.to_string().replace("::", ".")) != Some(TypeId(row.protocol.0)) { return Ok(None); }
    let Some(receiver) = closed_source_type(declarations, owner, for_type, None, depth + 1, remaining)? else { return Ok(None); };
    if &receiver != actual { return Ok(Some(ClosedMember::DifferentHead)); }
    if protocol_args.len() != application.len() { return Ok(None); }
    if !application.is_empty() {
        let Some(head) = &row.application else { return Ok(None); };
        if head.arguments.len() != application.len() { return Ok(None); }
        for ((written, emitted), requested) in protocol_args.iter().zip(&head.arguments).zip(application) {
            let Some(written) = written.type_for_declared_slot() else { return Ok(None); };
            let Some(declared) = closed_source_type(declarations, owner, &written, Some(actual), depth + 1, remaining)?
                else { return Ok(None); };
            if &declared != emitted { return Ok(None); }
            if &declared != requested { return Ok(Some(ClosedMember::DifferentHead)); }
        }
    }
    let mut rows = implementation.items.iter().filter_map(|item| match &item.kind {
        ImplItemKind::Type { name, type_params, ty } if name.as_str() == member => Some((type_params, ty)),
        _ => None,
    });
    let Some((parameters, ty)) = rows.next() else { return Ok(Some(ClosedMember::Inherited)); };
    if !parameters.is_empty() || rows.next().is_some() { return Ok(None); }
    Ok(closed_source_type(declarations, owner, ty, Some(actual), depth + 1, remaining)?.map(ClosedMember::Value))
}

/// A default is written in the protocol's module, even when the implementation
/// imports a different type with the same name. An unsupported member stays open.
fn declared_default(
    declarations: &impl DeclarationLookup, protocol: &TypeDescriptor, actual: &TypeRef,
    member: &str, depth: usize, remaining: &mut usize,
) -> VbcResult<Option<TypeRef>> {
    use verum_ast::decl::ProtocolItemKind;
    let Some(source) = &protocol.source_declaration else { return Ok(None); };
    if !source.generics.is_empty() || !source.value_params.is_empty() { return Ok(None); }
    let body = match &source.body {
        verum_ast::TypeDeclBody::Protocol(body) | verum_ast::TypeDeclBody::Coinductive(body) => body,
        _ => return Ok(None),
    };
    let mut matching = body.items.iter().filter_map(|item| match &item.kind {
        ProtocolItemKind::Type { name, type_params, where_clause, default_type, .. }
            if name.as_str() == member => Some((type_params, where_clause, default_type)),
        _ => None,
    });
    let Some((parameters, where_clause, Some(target))) = matching.next() else { return Ok(None); };
    if matching.next().is_some() || !parameters.is_empty() || where_clause.is_some() {
        return Ok(None);
    }
    let Some(origin) = protocol.origin_module.and_then(|id| declarations.spelling(id)) else { return Ok(None); };
    closed_source_type(declarations, origin, target, Some(actual), depth + 1, remaining)
}

/// The compact equation table can omit an unrepresentable explicit assignment.
/// Only an actual, applicable implementation with no such assignment inherits.
fn inherits_uniform_member(
    declarations: &impl DeclarationLookup, implementation: &ImplDecl, lexical: &str,
    protocol: ProtocolId, owner: TypeId, member: &str,
) -> bool {
    use verum_ast::decl::{ImplItemKind, ImplKind};
    use verum_ast::ty::TypeKind;
    let ImplKind::Protocol { protocol: written, for_type, .. } = &implementation.kind else { return false; };
    let head = match &for_type.kind {
        TypeKind::Generic { base, .. } => &base.kind,
        kind => kind,
    };
    let TypeKind::Path(receiver) = head else { return false; };
    declarations.closed_nominal(lexical, &written.to_string().replace("::", ".")) == Some(TypeId(protocol.0))
        && declarations.closed_nominal(lexical, &receiver.to_string().replace("::", ".")) == Some(owner)
        && !implementation.items.iter().any(|item| {
            matches!(&item.kind, ImplItemKind::Type { name, .. } if name.as_str() == member)
        })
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
    let application = qualifier.map_or(&[][..], |q| q.args.as_slice());
    let mut selected: Option<(usize, &crate::types::ProtocolImpl, Option<TypeRef>)> = None;
    for (index, row) in owner.protocols.iter().enumerate() {
        if qualifier.is_some_and(|application| application.protocol != row.protocol) { continue; }
        let Some(protocol) = declarations.descriptor(TypeId(row.protocol.0)) else { return Ok(None); };
        let Some(mut members) = declared_members(protocol) else { return Ok(None); };
        let Some((_, arity)) = members.find(|(name, _)| *name == assoc) else { continue; };
        // An erased equation is still a declaration of this member. It cannot
        // make a competing protocol the unique owner of an unqualified name.
        if protocol.type_params.len() != application.len() || arity != 0 { return Ok(None); }
        if !application.is_empty() {
            // Only explicit type slots of this protocol and a closed source
            // implementation can establish the applied head here.
            let Some(source) = &protocol.source_declaration else { return Ok(None); };
            if !source.value_params.is_empty() || source.generics.len() != application.len()
                || source.generic_where_clause.iter().chain(&source.meta_where_clause)
                    .any(|clause| !clause.predicates.is_empty())
                || !source.generics.iter().all(|p| matches!(&p.kind,
                    verum_ast::ty::GenericParamKind::Type { bounds, .. } if bounds.is_empty()))
                || row.source_implementation.as_ref().is_none_or(|s| s.uniform_requirements().is_some())
            { return Ok(None); }
        }
        let closed = if let Some(source) = &row.source_implementation && source.uniform_requirements().is_none() {
            let implementation = declarations.implementation(owner.id, index, source)
                .map_err(|why| VbcError::AssociatedType(why.to_string()))?;
            match closed_member(declarations, source.origin_module(), &implementation, row, base, application, assoc, depth + 1, remaining)? {
                Some(ClosedMember::DifferentHead) => continue,
                Some(ClosedMember::Inherited) => {
                    if !application.is_empty()
                        || row.associated_types.iter().any(|(name, _)| declarations.spelling(*name) == Some(assoc)) {
                        return Ok(None);
                    }
                    let Some(ty) = declared_default(declarations, protocol, base, assoc, depth + 1, remaining)?
                        else { return Ok(None); };
                    Some(ty)
                }
                Some(ClosedMember::Value(ty)) => Some(ty),
                None => return Ok(None),
            }
        } else { None };
        if let Some((_, previous, equation)) = &selected {
            if row.protocol != previous.protocol || row.source_implementation != previous.source_implementation
                || row.associated_types != previous.associated_types || equation != &closed
            { return Ok(None); }
        } else {
            selected = Some((index, row, closed));
        }
    }
    let Some((index, row, closed)) = selected else { return Ok(None); };
    if closed.is_some() { return Ok(closed); }
    let Some(source) = &row.source_implementation else { return Ok(None); };
    let mut equations = row.associated_types.iter().filter(|(name, _)| declarations.spelling(*name) == Some(assoc));
    let Some((_, body)) = equations.next() else {
        let Some(protocol) = declarations.descriptor(TypeId(row.protocol.0)) else { return Ok(None); };
        let Some(default) = declared_default(declarations, protocol, base, assoc, depth + 1, remaining)?
            else { return Ok(None); };
        let Some(required) = source.uniform_requirements() else { return Ok(None); };
        let implementation = declarations.implementation(owner.id, index, source)
            .map_err(|why| VbcError::AssociatedType(why.to_string()))?;
        if !inherits_uniform_member(declarations, &implementation, source.origin_module(), row.protocol, owner.id, assoc)
            || bound_evidence(declarations, source, required, arguments, depth + 1, remaining)?.is_none()
        {
            return Ok(None);
        }
        return Ok(Some(default));
    };
    if equations.next().is_some() { return Ok(None); }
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
