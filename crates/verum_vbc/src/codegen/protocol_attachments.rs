//! Implementation metadata follows the exact target declaration even when an
//! implementation precedes its layout. Pending facts never create descriptors.
use super::{CodegenError, CodegenErrorKind, CodegenResult, VbcCodegen};
use crate::types::{ProtocolImpl, TypeDescriptor, TypeId};
use verum_ast::decl::ImplKind;
use verum_common::{Maybe, well_known_types::WellKnownProtocol};

#[derive(Clone, PartialEq)]
pub(super) enum LifecycleMethod {
    Drop(crate::module::FunctionId),
    Clone(crate::module::FunctionId),
}

#[derive(Clone, PartialEq)]
pub(super) enum ImplementationAttachment {
    Protocol {
        implementation: ProtocolImpl,
        lifecycle: Maybe<LifecycleMethod>,
    },
    Inherent(verum_ast::source_implementation::AssociatedImplementationSource),
}
impl ImplementationAttachment {
    pub(super) fn attach(self, target: &mut TypeDescriptor) {
        match self {
            Self::Protocol { implementation, lifecycle } => {
                match lifecycle {
                    Some(LifecycleMethod::Drop(method)) => target.drop_fn = Some(method.0),
                    Some(LifecycleMethod::Clone(method)) => target.clone_fn = Some(method.0),
                    None => (),
                }
                target.register_implementation(implementation);
            }
            Self::Inherent(source) => {
                if !target.source_inherent_implementations.contains(&source) {
                    target.source_inherent_implementations.push(source);
                }
            }
        }
    }
}
/// A conditional default can be inapplicable to this implementation. Matching
/// absent slots carry no code; they do not prevent an explicit forward method
/// from being superseded by the same definition in the declaring unit.
pub(super) fn prune_superseded_provisional_protocol_rows(
    target: &mut TypeDescriptor,
    is_local: impl Fn(&u32) -> bool,
    proves_replacement: impl Fn(&ProtocolImpl, u32, u32) -> bool,
) {
    use verum_common::{List, Map};
    // A type-only import deliberately clears the entire slot vector. It
    // supplies a declaration, not a second definition of that application.
    let complete = |row: &ProtocolImpl| !row.methods.is_empty() && row.methods.iter().all(&is_local);
    if target.protocols.len() < 2 || target.protocols.iter().all(complete) {
        return;
    }
    let mut definitions: Map<_, List<_>> = Map::new();
    for row in &target.protocols {
        if let Some(source) = &row.source_implementation
            && row.methods.iter().any(&is_local)
            && row.methods.iter().all(|id| *id == u32::MAX || is_local(id))
        {
            definitions.entry((row.protocol, source)).or_default().push(row);
        }
    }
    let keep: List<_> = target.protocols.iter().map(|row| {
        if complete(row) { return true; }
        let matches = row.source_implementation.as_ref()
            .and_then(|source| definitions.get(&(row.protocol, source)));
        !matches.is_some_and(|candidates| candidates.iter().any(|definition| {
            row.application == definition.application
                && row.protocol_args_text == definition.protocol_args_text
                && row.associated_types == definition.associated_types
                && row.type_param_fn_bounds == definition.type_param_fn_bounds
                && (row.methods.len() == definition.methods.len()
                    || (row.methods.is_empty() && row.application.is_some() && complete(definition)))
                && row.methods != definition.methods
                && row.methods.iter().zip(&definition.methods).all(|(before, after)| {
                    before == after || (!is_local(before) && is_local(after)
                        && if *before == u32::MAX {
                            complete(definition)
                        } else {
                            proves_replacement(definition, *before, *after)
                        })
                })
        }))
    }).collect();
    let mut keep = keep.into_iter();
    target.protocols.retain(|_| keep.next().expect("one decision per protocol row"));
}

/// A second lazy import can register a type-only row beside its completed
/// definition. Filling slots in place can then make the two rows identical.
/// Restore the registration invariant before counting lifecycle owners.
/// Preserve declaration order and compare all evidence, including the
/// relocated application, associated types, bounds and every method slot.
fn coalesce_completed_imports(target: &mut TypeDescriptor) {
    fn compact(rows: &mut [ProtocolImpl]) -> usize {
        let mut kept = 0;
        for current in 0..rows.len() {
            let row = &rows[current];
            if row.source_implementation.is_some()
                && row.application.is_some()
                && !row.methods.is_empty()
                && !row.methods.contains(&u32::MAX)
                && rows[..kept]
                    .iter()
                    .any(|prior| prior.protocol == row.protocol && prior == row)
            {
                continue;
            }
            if kept != current {
                rows.swap(kept, current);
            }
            kept += 1;
        }
        kept
    }
    let kept = compact(target.protocols.as_mut_slice());
    target.protocols.truncate(kept);
    let kept = compact(target.blanket_implementations.as_mut_slice());
    target.blanket_implementations.truncate(kept);
}

pub(super) fn finish_protocol_slots(
    target: &mut TypeDescriptor,
    functions: &std::collections::HashMap<u32, u32>,
    external_band: &std::collections::HashMap<u32, u32>,
    named_external: impl Fn(u32) -> bool,
) {
    // Final relocation has no source definitions. Only a named, linkable
    // external (XMOD band or named stage stub) can be displaced here, and
    // only by a complete local row.
    prune_superseded_provisional_protocol_rows(
        target,
        |id| *id != u32::MAX && functions.contains_key(id),
        |definition, before, _| {
            !definition.methods.contains(&u32::MAX)
                && (external_band
                    .get(&before)
                    .is_some_and(|id| !crate::stub_ranges::is_remap_poison(*id))
                    || (crate::stub_ranges::is_stub_id(before) && named_external(before)))
        },
    );
    for row in target.protocols.iter_mut().chain(&mut target.blanket_implementations) {
        for slot in &mut row.methods {
            if *slot == u32::MAX {
                continue;
            }
            if crate::stub_ranges::is_stub_id(*slot) {
                if !named_external(*slot) {
                    *slot = u32::MAX;
                }
                continue;
            }
            if let Some(&id) = functions.get(slot) {
                *slot = id;
            } else if let Some(&band_id) = external_band
                .get(slot)
                .filter(|id| !crate::stub_ranges::is_remap_poison(**id))
            {
                *slot = band_id;
            } else {
                *slot = u32::MAX;
            }
        }
        if !row.methods.is_empty() && row.methods.iter().all(|&id| id == u32::MAX) {
            row.methods.clear();
        }
    }
}

impl VbcCodegen {
    /// A protocol's language role belongs to its defining declaration. Mount
    /// aliases and archive bundle parents cannot establish that identity.
    pub(super) fn declared_protocol_role(&self, id: TypeId) -> Maybe<WellKnownProtocol> {
        let declaration = self.type_by_id(id)?;
        if declaration.kind != crate::types::TypeKind::Protocol { return None; }
        let identity = self.type_declaration_identity(declaration)?;
        let (owner, name) = identity.rsplit_once('.')?;
        let role = WellKnownProtocol::from_name(name)?;
        (role.canonical_archive_modules().first().copied() == Some(owner)).then_some(role)
    }

    /// The source header already fixes every slot before the protocol's
    /// executable descriptor has been built. Implementation-only members
    /// follow that prefix in their own declaration order.
    pub(super) fn implementation_member_names<'a>(
        &self,
        protocol: Maybe<&TypeDescriptor>,
        implemented: impl IntoIterator<Item = &'a str>,
    ) -> CodegenResult<verum_common::List<verum_common::Text>> {
        use verum_ast::decl::{ProtocolItemKind, TypeDeclBody};
        use verum_common::{List, Text};

        let mut names: List<Text> = match protocol {
            Some(declaration) => match declaration.source_declaration.as_ref().map(|ty| &ty.body) {
                Some(TypeDeclBody::Protocol(body) | TypeDeclBody::Coinductive(body)) => {
                    body.items.iter().filter_map(|item| match &item.kind {
                        ProtocolItemKind::Function { decl, .. } => Some(decl.name.name.clone()),
                        _ => None,
                    }).collect()
                }
                _ => declaration.variants.iter().map(|member| {
                    self.ctx.strings.get(member.name.0 as usize)
                        .map(|name| Text::from(name.as_str()))
                        .ok_or_else(|| CodegenError::internal("protocol member has no name"))
                }).collect::<CodegenResult<_>>()?,
            },
            None => List::new(),
        };
        for member in implemented {
            if !names.iter().any(|name| name == member) {
                names.push(member.into());
            }
        }
        Ok(names)
    }

    /// Lifecycle members belong to their canonical source protocol, even
    /// through renamed mounts. Recording one does not grant permission to
    /// execute a forward descriptor or invoke user Clone at a value-copy site.
    pub(super) fn declared_lifecycle_method(
        &self, protocol: TypeId, names: &[impl AsRef<str>], methods: &[u32],
    ) -> CodegenResult<Maybe<LifecycleMethod>> {
        let (member, constructor): (&str, fn(crate::module::FunctionId) -> LifecycleMethod) =
            match self.declared_protocol_role(protocol) {
                Some(WellKnownProtocol::Drop) => ("drop", LifecycleMethod::Drop),
                Some(WellKnownProtocol::Clone) => ("clone", LifecycleMethod::Clone),
                _ => return Ok(None),
            };
        let slot = names.iter().position(|name| name.as_ref() == member)
            .ok_or_else(|| CodegenError::new(CodegenErrorKind::InvalidSourceSignature(
                format!("canonical lifecycle protocol has no declared {member} member"),
            )))?;
        let id = methods.get(slot).copied().filter(|id| *id != u32::MAX)
            .ok_or_else(|| CodegenError::new(CodegenErrorKind::InvalidSourceSignature(
                format!("canonical lifecycle implementation has no selected {member} body"),
            )))?;
        Ok(Some(constructor(crate::module::FunctionId(id))))
    }

    /// Wire argument spellings and callable bounds belong to the implementation
    /// declaration, including a blanket declaration instantiated for a receiver.
    pub(super) fn implementation_text_bindings(
        &mut self, declaration: &verum_ast::decl::ImplDecl,
    ) -> (Vec<crate::types::StringId>, Vec<(crate::types::StringId, crate::types::StringId)>) {
        use crate::types::StringId;
        use verum_ast::ty::{GenericArg, GenericParamKind, TypeBoundKind, TypeKind};
        let ImplKind::Protocol { protocol_args, .. } = &declaration.kind else {
            return (Vec::new(), Vec::new());
        };
        let arguments = protocol_args.iter().filter_map(|arg| {
            let GenericArg::Type(ty) = arg else { return None; };
            Some(StringId(self.ctx.intern_string_raw(&verum_ast::pretty::format_type(ty))))
        }).collect();
        let bounds = declaration.generics.iter().filter_map(|generic| {
            let GenericParamKind::Type { name, bounds, .. } = &generic.kind else { return None; };
            let bound = bounds.iter().find_map(|bound| match &bound.kind {
                TypeBoundKind::Callable(ty) if matches!(ty.kind.callable_form(), TypeKind::Function { .. } | TypeKind::Rank2Function { .. }) => Some(ty),
                _ => None,
            })?;
            Some((StringId(self.ctx.intern_string_raw(name.as_str())),
                StringId(self.ctx.intern_string_raw(&verum_ast::pretty::format_descriptor_type(bound)))))
        }).collect();
        (arguments, bounds)
    }

    pub(super) fn attach_declared_implementation(
        &mut self,
        implementation: &ImplKind,
        name: &str,
        fact: ImplementationAttachment,
    ) -> CodegenResult<()> {
        self.attach_implementation_to_target(self.implementation_nominal_id(implementation), name, fact)
    }

    /// A scalar alias can share its runtime ID with another spelling. Each
    /// source declaration still owns a distinct set of protocol implementations.
    pub(super) fn implementation_target_slot(&self, id: TypeId, name: &str) -> Option<usize> {
        let scalar = TypeId::from_well_known_scalar_name(name) == Some(id);
        self.types.iter().position(|ty| {
            ty.id == id
                && (!scalar
                    || ((ty.canonical_scalar_type_id(name) == Some(id)
                        || self.canonical_runtime_record_id(ty) == Some(id))
                        && self.ctx.strings.get(ty.name.0 as usize).map(String::as_str)
                            == Some(name)))
        })
    }

    pub(super) fn attach_implementation_to_target(
        &mut self, target: Maybe<TypeId>, name: &str, fact: ImplementationAttachment,
    ) -> CodegenResult<()> {
        if let Some(id) = target {
            let slot = self.implementation_target_slot(id, name);
            if let Some(slot) = slot {
                fact.attach(&mut self.types[slot]);
                return Ok(());
            }
            if self.source_generic_rosters.contains_key(&id) {
                // The source header declares this ID. Preserve the complete
                // record unchanged until its real descriptor is registered.
                let pending = self.pending_implementation_attachments.entry(id).or_default();
                if !pending.contains(&fact) {
                    pending.push(fact);
                }
                return Ok(());
            }
        }
        self.attach_impl_to_undeclared_target(name, fact)
    }

    /// Restore explicit methods only after this archive's relocation has
    /// selected their declarations. Dependency copies also carry provisional
    /// IDs, so neither the numeric slot nor a same-spelled method is evidence.
    pub(super) fn complete_imported_protocol_slots<'a>(
        &mut self,
        module: &'a crate::module::VbcModule,
        source: &TypeDescriptor,
        index: usize,
        relocate: impl Fn(u32) -> Maybe<(crate::module::FunctionId, &'a crate::module::FunctionDescriptor)>,
        remap_type: impl Fn(&crate::types::TypeRef) -> crate::types::TypeRef,
    ) -> CodegenResult<()> {
        let mut replayed = false;
        for (blanket, row) in source.protocols.iter().map(|row| (false, row))
            .chain(source.blanket_implementations.iter().map(|row| (true, row)))
        {
            let (Some(carrier), Some(application)) = (&row.source_implementation, &row.application)
                else { continue };
            if !row.methods.iter().any(|id| relocate(*id).is_some()) { continue; }
            let Some(declaration) = module.get_type(TypeId(row.protocol.0))
                .filter(|ty| ty.kind == crate::types::TypeKind::Protocol) else { continue };
            let Some(key) = super::bootstrap_types::identity(module, declaration) else { continue };
            let Some(&protocol) = self.type_name_to_id.get(&key) else { continue };
            let implementation = carrier.declaration_ref().map_err(|message|
                CodegenError::new(CodegenErrorKind::InvalidSourceSignature(message.to_string())))?;
            let mut relocated = application.clone();
            relocated.arguments = application.arguments.iter().map(&remap_type).collect();
            for member in &declaration.variants {
                let slot = member.tag as usize;
                let Some(&raw) = row.methods.get(slot).filter(|id| **id != u32::MAX) else { continue };
                let Some((id, function)) = relocate(raw) else { continue };
                if !function.has_definition() || !function.has_source_body
                    || function.source_receiver.is_none()
                    || function.source_definition.and_then(|d| d.implementation_scope) != Some(application.scope)
                    || !Self::implementation_declares_slot(
                        module, source, row, member, implementation, function,
                    )
                {
                    continue;
                }
                let target = &mut self.types[index];
                let rows = if blanket {
                    target.blanket_implementations.as_mut_slice()
                } else {
                    target.protocols.as_mut_slice()
                };
                let mut matched = false;
                for imported in rows.iter_mut().filter(|candidate|
                    candidate.protocol.0 == protocol.0
                        && candidate.application.as_ref() == Some(&relocated)
                        && candidate.source_implementation == row.source_implementation
                ) {
                    replayed |= matched;
                    matched = true;
                    if imported.methods.is_empty() {
                        imported.methods.resize(row.methods.len(), u32::MAX);
                    }
                    let Some(destination) = imported.methods.get_mut(slot)
                        .filter(|previous| **previous == u32::MAX || **previous == id.0)
                    else {
                        return Err(CodegenError::new(CodegenErrorKind::InvalidSourceSignature(
                            format!("conflicting imported implementations for {key} slot {slot}"),
                        )));
                    };
                    *destination = id.0;
                }
            }
        }
        if replayed {
            coalesce_completed_imports(&mut self.types[index]);
        }
        Ok(())
    }

    /// Archive body transport changes the selected function ID. Carry the
    /// corresponding lifecycle slot only when the existing importer proves
    /// its source member, target and complete callable signature. Numeric ID
    /// remapping alone cannot establish a protocol slot's ownership.
    pub(super) fn complete_imported_lifecycle_slots(
        &mut self, module: &crate::module::VbcModule, source: &TypeDescriptor,
        target: usize, drop_fn: Maybe<u32>, clone_fn: Maybe<u32>,
    ) -> CodegenResult<()> {
        let mut replayed = false;
        for row in &source.protocols {
            let Some(declaration) = module.get_type(TypeId(row.protocol.0)) else { continue; };
            let Some(key) = super::bootstrap_types::identity(module, declaration) else { continue; };
            let Some(&protocol) = self.type_name_to_id.get(&key) else { continue; };
            let (member, source_id, target_id) = match self.declared_protocol_role(protocol) {
                Some(WellKnownProtocol::Drop) => ("drop", source.drop_fn, drop_fn),
                Some(WellKnownProtocol::Clone) => ("clone", source.clone_fn, clone_fn),
                _ => continue,
            };
            let (Some(source_id), Some(target_id)) = (source_id, target_id) else { continue; };
            let Some(member) = declaration.variants.iter()
                .find(|variant| module.strings.get(variant.name) == Some(member)) else { continue; };
            let slot = member.tag as usize;
            if row.methods.get(slot) != Some(&source_id) { continue; }
            let slots = self.import_protocol_slots(module, source, row)?;
            if slots.get(slot) != Some(&target_id) {
                // Implicit bodies can be retained without a user-visible
                // function binding. Require the exact retained declaration,
                // receiver, source signature and selected archive ID.
                if source.clone_fn != Some(source_id)
                    || !module.strings.get(source.name).is_some_and(|name|
                        source.canonical_scalar_type_id(name) == Some(self.types[target].id))
                {
                    continue;
                }
                let Some(function) = module.get_function(crate::module::FunctionId(source_id))
                    .filter(|f| f.id.0 == source_id) else { continue; };
                let Some(origin) = row.source_implementation.as_ref() else { continue; };
                let implementation = origin.declaration_ref().map_err(|message| CodegenError::new(
                    CodegenErrorKind::InvalidSourceSignature(message.into_string()),
                ))?;
                let Some(name) = module.strings.get(function.name) else { continue; };
                let key = crate::module::qualify_module_name(origin.origin_module(), name);
                if self.ctx.functions.contains_key(&key)
                    || self.lookup_archive_function_name(&key).map(|id| id.0) != Some(target_id)
                    || !Self::implementation_declares_slot(
                        module, source, row, member, implementation, function,
                    )
                {
                    continue;
                }
            }
            let mut matched = false;
            for imported in &mut self.types[target].protocols {
                if imported.protocol.0 != protocol.0
                    || imported.source_implementation != row.source_implementation
                {
                    continue;
                }
                replayed |= matched;
                matched = true;
                if imported.methods.get(slot) == Some(&source_id) || imported.methods.is_empty() {
                    if imported.methods.is_empty() {
                        imported.methods.resize(row.methods.len(), u32::MAX);
                    }
                    imported.methods[slot] = target_id;
                }
            }
        }
        if replayed {
            coalesce_completed_imports(&mut self.types[target]);
        }
        Ok(())
    }

    /// An implementation-only alias can share a scalar's Clone body only
    /// when the canonical protocol slot selects a matching definition.
    /// Missing evidence or a second claimant leaves strict ABI equality in force.
    pub(super) fn scalar_alias_clone_bodies(&self) -> verum_common::Map<TypeId, Maybe<u32>> {
        let mut selected = verum_common::Map::new();
        for ty in &self.types {
            if ty.kind != crate::types::TypeKind::Primitive || ty.source_declaration.is_some() {
                continue;
            }
            let Some(name) = self.ctx.strings.get(ty.name.0 as usize) else { continue; };
            // Signed and unsigned pointer-sized integers share storage
            // while their declared numeric identities are distinct.
            if ty.canonical_scalar_type_id(name).is_none()
                || ty.id.declared_scalar_identity(name) != ty.id
            {
                continue;
            }
            let mut claims = ty.protocols.iter().filter(|row| {
                self.declared_protocol_role(TypeId(row.protocol.0)) == Some(WellKnownProtocol::Clone)
            });
            let Some(row) = claims.next() else { continue; };
            let body = ty.clone_fn.filter(|&id| {
                if claims.next().is_some() { return false; }
                let protocol = TypeId(row.protocol.0);
                let Some(declaration) = self.type_by_id(protocol) else { return false; };
                let Ok(names) = self.implementation_member_names(Some(declaration), std::iter::empty()) else {
                    return false;
                };
                if !matches!(self.declared_lifecycle_method(protocol, &names, &row.methods),
                    Ok(Some(LifecycleMethod::Clone(method))) if method.0 == id)
                {
                    return false;
                }
                let Some(source) = &row.source_implementation else { return false; };
                let Ok(implementation) = source.declaration_ref() else { return false; };
                let Some(body) = self.functions.iter().find(|f| f.descriptor.id.0 == id) else {
                    return false;
                };
                let function = &body.descriptor;
                let Some(signature) = function.source_signature.as_deref() else { return false; };
                let ImplKind::Protocol { for_type, .. } = &implementation.kind else { return false; };
                !body.instructions.is_empty()
                    && function.has_source_body
                    && function.parent_type == Some(ty.id)
                    && function.origin_module.and_then(|owner| self.ctx.strings.get(owner.0 as usize))
                        .is_some_and(|owner| owner == source.origin_module())
                    && signature.name.name == "clone"
                    && verum_ast::pretty::format_descriptor_type(for_type).as_str() == name.as_str()
                    && implementation.items.iter().any(|item| matches!(&item.kind,
                        verum_ast::decl::ImplItemKind::Function(declared) if declared == signature))
            });
            selected.entry(ty.id).and_modify(|previous| *previous = None).or_insert(body);
        }
        selected
    }

    /// Rebuilding a source descriptor must retain its selected lifecycle
    /// implementation, not invent a fresh default slot. The exact protocol
    /// row and its declaring target establish this fact; a same-spelled type
    /// or a bare function ID does not. Conflicting incoming slots remain
    /// unchanged so the ordinary descriptor equality gate rejects them.
    pub(super) fn complete_declared_lifecycle(
        &mut self, target: &mut TypeDescriptor,
    ) -> CodegenResult<()> {
        let Some(owner) = self.type_declaration_identity(target) else { return Ok(()); };
        let Some(previous) = self.type_by_id(target.id).filter(|previous|
            self.type_declaration_identity(previous).as_ref() == Some(&owner)
        ) else { return Ok(()); };
        if previous.drop_fn.is_none() && previous.clone_fn.is_none() { return Ok(()); }
        let mut selected = verum_common::List::new();
        for row in &previous.protocols {
            let Some(source) = row.source_implementation.as_ref() else { continue; };
            let protocol = TypeId(row.protocol.0);
            let Some(declaration) = self.type_by_id(protocol) else { continue; };
            let names = self.implementation_member_names(Some(declaration), std::iter::empty())?;
            let Some(method) = self.declared_lifecycle_method(protocol, &names, &row.methods)?
                else { continue; };
            let retained = match method {
                LifecycleMethod::Drop(id) => previous.drop_fn == Some(id.0),
                LifecycleMethod::Clone(id) => previous.clone_fn == Some(id.0),
            };
            if retained { selected.push((source.clone(), protocol, method)); }
        }
        for (source, protocol, method) in selected {
            let declaration = source.declaration_ref().map_err(|message| CodegenError::new(
                CodegenErrorKind::InvalidSourceSignature(message.into_string()),
            ))?;
            let same_target = self.with_protocol_source_scope(
                Some(source.origin_module().into()), Default::default(), None,
                |codegen| {
                    let ImplKind::Protocol { protocol: written, .. } = &declaration.kind else {
                        return Ok(false);
                    };
                    Ok(codegen.implementation_nominal_id(&declaration.kind) == Some(target.id)
                        && codegen.nominal_type_id(&Self::format_type_path(written)) == Some(protocol))
                },
            )?;
            if same_target {
                match method {
                    LifecycleMethod::Drop(id) => { target.drop_fn.get_or_insert(id.0); }
                    LifecycleMethod::Clone(id) => { target.clone_fn.get_or_insert(id.0); }
                }
            }
        }
        Ok(())
    }

    pub(super) fn take_pending_implementation_attachments(&mut self, target: &mut TypeDescriptor) {
        if let Some(facts) = self.pending_implementation_attachments.remove(&target.id) {
            for fact in facts {
                fact.attach(target);
            }
        }
    }

    pub(super) fn check_pending_implementation_attachments(&self) -> CodegenResult<()> {
        let Some(id) = self
            .pending_implementation_attachments
            .keys()
            .min_by_key(|id| id.0)
        else {
            return Ok(());
        };
        Err(CodegenError::new(CodegenErrorKind::InvalidSourceSignature(
            format!(
                "protocol implementation target {} was declared but has no completed descriptor",
                id.0,
            ),
        )))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::{ProtocolId, StringId, TypeRef};
    use verum_ast::{ItemKind, source_implementation::AssociatedImplementationSource};
    use verum_fast_parser::Parser;

    #[test]
    fn a_local_definition_only_completes_its_own_provisional_slots() {
        let ast = Parser::new("implement Protocol for Receiver { type Item = Int; }")
            .parse_module().unwrap();
        let ItemKind::Impl(declaration) = &ast.items[0].kind else { panic!("implementation") };
        let source = |owner: &str| AssociatedImplementationSource::new(owner.into(), declaration).unwrap();
        let row = |owner: &str, methods: &[u32], item| ProtocolImpl {
            protocol: ProtocolId(91),
            source_implementation: Some(source(owner)),
            methods: methods.to_vec(),
            associated_types: vec![(StringId(9), TypeRef::Concrete(item))],
            application: None,
            protocol_args_text: vec![],
            type_param_fn_bounds: vec![],
        };
        let local = std::collections::HashMap::from([(20, 0), (21, 1), (22, 2)]);
        let ext_slot = crate::module::XMOD_CALL_ID_BAND_BASE;
        let external = std::collections::HashMap::from([
            (100, ext_slot),
            (101, crate::stub_ranges::REMAP_POISON_ID),
        ]);
        let mut receiver = TypeDescriptor::default();
        receiver.protocols.extend([
            row("source", &[20, 100], TypeId::INT),
            row("source", &[20, 21], TypeId::INT),
            row("source", &[22, 100], TypeId::INT),
            row("source", &[20, 100], TypeId::BOOL),
            row("other", &[20, 101], TypeId::INT),
            row("unlinked", &[101, 999], TypeId::INT),
        ]);
        finish_protocol_slots(&mut receiver, &local, &external, |_| false);
        let result: Vec<_> = receiver.protocols.iter().map(|p| p.methods.as_slice()).collect();
        assert_eq!(
            result,
            [&[0, 1][..], &[2, ext_slot], &[0, ext_slot], &[0, u32::MAX], &[]]
        );
    }
}
