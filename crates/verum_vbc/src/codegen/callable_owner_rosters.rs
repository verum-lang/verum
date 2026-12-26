//! Recover imported receiver-owned roles only from exact semantic receiver
//! applications and their retained implementation declarations. Method-local slots remain
//! separate, including same-spelled shadowing parameters.
use super::impl_generic_rosters::{DeclaredGenericParameter, GenericRoster};
use super::{CodegenError, CodegenErrorKind, CodegenResult, VbcCodegen};
use crate::{
    module::{FunctionDescriptor, VbcModule},
    types::{TypeParamId, TypeRef},
};
use verum_ast::ty::GenericParamKind;
use verum_ast::{decl::ImplDecl, source_implementation::AssociatedImplementationSource};
use verum_common::{List, Map, Set, Shared, Text};

/// A bounded working set for one immutable import. Only the checked source
/// declaration is shared. Owner, method, dispatch and remap checks still run
/// for every descriptor, including repeated imports of edited wire images.
#[derive(Default)]
pub(super) struct ImportedImplementations<'a> {
    parent: Option<&'a crate::types::TypeDescriptor>,
    entries: List<(&'a AssociatedImplementationSource, Shared<ImplDecl>)>,
}

impl<'a> ImportedImplementations<'a> {
    fn select_parent(&mut self, parent: &'a crate::types::TypeDescriptor) {
        if !self.parent.is_some_and(|previous| std::ptr::eq(previous, parent)) {
            self.entries.clear();
            self.parent = Some(parent);
        }
    }

    fn get(&mut self, source: &'a AssociatedImplementationSource) -> Result<Shared<ImplDecl>, Text> {
        // The borrowed key cannot change during this pass. Equal copies must
        // match the complete payload and its origin, never a slot or a hash.
        if let Some((_, declaration)) = self.entries.iter()
            .find(|(key, _)| std::ptr::eq(*key, source) || *key == source)
        {
            return Ok(declaration.clone());
        }
        let declaration = Shared::new(source.declaration()?);
        // Each header is size-limited by the source decoder. Keep the first
        // eight for this receiver so a long protocol list cannot evict its
        // inherent declarations on every scan. Overflow still validates.
        if self.entries.len() < 8 {
            self.entries.push((source, declaration.clone()));
        }
        Ok(declaration)
    }
}

impl VbcCodegen {
    pub(super) fn complete_imported_callable_owners<'a>(
        &mut self,
        module: &'a VbcModule,
        descriptor: &FunctionDescriptor,
        remap: &std::collections::HashMap<u32, u32>,
        roster: &mut GenericRoster,
        declarations: &mut ImportedImplementations<'a>,
    ) -> CodegenResult<()> {
        if descriptor.source_signature.is_none() {
            let slots = descriptor
                .explicit_type_param_ids
                .iter()
                .copied()
                .flatten()
                .collect();
            let mut declared = Map::new();
            if let Some(parameters) =
                super::formal_parameters::remapped_parameters(descriptor, remap)
            {
                for parameter in parameters.iter().flatten() {
                    self.collect_receiver_value_roles(
                        parameter,
                        &slots,
                        &mut declared,
                        0,
                        &mut 4096,
                    )?;
                }
            }
            if declared
                .values()
                .any(|parameter| parameter.value_parameter().is_some())
            {
                return Err(CodegenError::new(CodegenErrorKind::InvalidSourceSignature(
                    "imported value-generic callable lacks its source-owned parameter roles".into(),
                )));
            }
        }
        let local: Set<_> = roster
            .iter()
            .filter_map(|parameter| parameter.witness_slot)
            .collect();
        let owner: Set<_> = descriptor
            .type_params
            .iter()
            .map(|parameter| parameter.id)
            .filter(|id| !local.contains(id))
            .collect();
        if owner.is_empty() {
            return Ok(());
        }
        let selected_source = descriptor.source_signature.as_deref().ok_or_else(|| {
            CodegenError::new(CodegenErrorKind::InvalidSourceSignature(
                "owner slots lack the selected source signature".into(),
            ))
        })?;
        let mut roles = Map::new();
        let open_receiver = descriptor.parent_type.is_none()
            && matches!(descriptor.source_receiver, Some(TypeRef::Generic(_)));
        if open_receiver || (descriptor.parent_type.is_some() && !selected_source.is_method())
        {
            roles = self.imported_implementation_owner_roles(module, descriptor, remap, &owner, None, declarations)?;
        } else if descriptor.parent_type.is_some() {
            let receiver = super::formal_parameters::remapped_parameters(descriptor, remap)
                .and_then(|parameters| parameters.first().cloned().flatten());
            if let Some(receiver) = receiver {
                let parent = descriptor.parent_type.and_then(|id| remap.get(&id.0))
                    .copied().map(crate::types::TypeId).ok_or_else(|| CodegenError::new(
                        CodegenErrorKind::InvalidSourceSignature("receiver has no remapped declaring nominal".into())))?;
                let mut nominal = &receiver;
                while let TypeRef::Reference { inner, .. } = nominal { nominal = inner; }
                if let Some(receiver_kind) = nominal.structural_receiver_kind() {
                    // Structural receivers have no nominal application. The
                    // catalogue only identifies the method family; the retained
                    // implementation owns the element/extent binder roles.
                    let kind = self.type_by_id(parent).and_then(|catalogue| catalogue.structural_method_kind());
                    if kind != Some(receiver_kind) {
                        return Err(CodegenError::new(CodegenErrorKind::InvalidSourceSignature(
                            "structural receiver conflicts with its declaring method catalogue".into())));
                    }
                    roles = self.imported_implementation_owner_roles(
                        module, descriptor, remap, &owner, Some(&receiver), declarations)?;
                } else {
                    let selected = match nominal {
                        TypeRef::Instantiated { base, .. } => Some(*base),
                        TypeRef::Concrete(id) if self.declaration_generic_roster(*id)
                            .is_some_and(|parameters| parameters.is_empty()) => Some(*id),
                        _ => None,
                    };
                    if selected != Some(parent) {
                        return Err(CodegenError::new(CodegenErrorKind::InvalidSourceSignature(
                            "semantic receiver lacks its declaration-owned nominal application".into())));
                    }
                    self.collect_receiver_value_roles(&receiver, &owner, &mut roles, 0, &mut 4096)?;
                }
            } else {
                let parent = descriptor
                    .parent_type
                    .and_then(|id| remap.get(&id.0))
                    .map(|id| crate::types::TypeId(*id));
                let known_value = parent
                    .and_then(|id| self.declaration_generic_roster(id))
                    .is_some_and(|header| {
                        header
                            .iter()
                            .any(|parameter| parameter.value_parameter().is_some())
                    });
                return Err(CodegenError::new(CodegenErrorKind::InvalidSourceSignature(
                    if known_value { "imported value-generic method lacks its declaration-owned semantic receiver" }
                    else { "imported method lacks its declaration-owned semantic receiver" }.into())));
            }
            // An implementation can also bind parameters used only by its
            // bounds (for example B in F: fn(I.Item) -> B). They belong to
            // the exact implementation even though Self<I, F> omits them.
            if roles.len() != owner.len() {
                let declared = self.imported_implementation_owner_roles(module, descriptor, remap, &owner, None, declarations)?;
                for (id, receiver_role) in &roles {
                    let corresponding = declared.get(id).ok_or_else(|| CodegenError::new(
                        CodegenErrorKind::InvalidSourceSignature("receiver slot is absent from its selected implementation".into())))?;
                    if receiver_role.value_parameter().is_some() != corresponding.value_parameter().is_some()
                        || receiver_role.value_carrier != corresponding.value_carrier
                    { return Err(CodegenError::new(CodegenErrorKind::InvalidSourceSignature(
                        "receiver role conflicts with its selected implementation".into()))); }
                }
                roles = declared;
            }
        }
        for parameter in &descriptor.type_params {
            if !owner.contains(&parameter.id) {
                continue;
            }
            let name = module.strings.get(parameter.name).ok_or_else(|| {
                CodegenError::new(CodegenErrorKind::InvalidSourceSignature(
                    "imported generic slot has no owned name".into(),
                ))
            })?;
            let mut declared = roles.remove(&parameter.id).ok_or_else(|| {
                CodegenError::new(CodegenErrorKind::InvalidSourceSignature(
                    format!("owner slot {} lacks its declaration-owned receiver role", parameter.id.0),
                ))
            })?;
            declared.name = name.to_owned();
            roster.push(declared);
        }
        Ok(())
    }

    /// An implementation over an unrestricted type parameter is retained
    /// by its protocol. There is deliberately no nominal type for that T.
    fn open_method_declaration<'a>(
        module: &'a VbcModule, method: &FunctionDescriptor,
        declarations: &mut ImportedImplementations<'a>,
        invalid: &impl Fn(&str) -> CodegenError,
    ) -> CodegenResult<Shared<ImplDecl>> {
        let mut selected = None;
        for protocol in &module.types {
            if protocol.kind != crate::types::TypeKind::Protocol { continue; }
            for row in &protocol.blanket_implementations {
                if row.protocol.0 != protocol.id.0 || !row.methods.contains(&method.id.0) {
                    continue;
                }
                let Some(carrier) = row.source_implementation.as_ref()
                    .filter(|carrier| carrier.unconstrained_receiver().is_some()) else { continue };
                let declaration = declarations.get(carrier)
                    .map_err(|_| invalid("malformed open implementation authority"))?;
                if !protocol.variants.iter().any(|member| Self::implementation_declares_slot(
                    module, protocol, row, member, &declaration, method,
                )) { continue; }
                if selected.as_ref().is_some_and(|previous| previous != &declaration) {
                    return Err(invalid("conflicting open implementation declarations"));
                }
                selected = Some(declaration);
            }
        }
        selected.ok_or_else(|| invalid("open receiver requires an exact retained protocol implementation"))
    }

    /// The exact selected implementation owns static and receiver-independent
    /// parameters. An ordinary argument supplies no receiver evidence.
    fn imported_implementation_owner_roles<'a>(
        &mut self, module: &'a VbcModule, descriptor: &FunctionDescriptor,
        remap: &std::collections::HashMap<u32, u32>, owned: &Set<TypeParamId>,
        structural_parameter: Option<&TypeRef>,
        declarations: &mut ImportedImplementations<'a>,
    ) -> CodegenResult<Map<TypeParamId, DeclaredGenericParameter>> {
        let owner = crate::callable_identity::declaring_module(module, descriptor)
            .map_err(|message| CodegenError::new(CodegenErrorKind::InvalidSourceSignature(message.into())))?;
        let invalid = |message: &str| {
            CodegenError::new(CodegenErrorKind::InvalidSourceSignature(message.into()))
        };
        let source = descriptor.source_signature.as_deref()
            .ok_or_else(|| invalid("missing selected source signature"))?;
        let implementation = self.selected_method_declaration(
            module, descriptor, remap, owner, source, declarations, &invalid,
        )?;
        let parameters = self.implementation_source_parameters(&implementation)?;
        let declared = Self::generic_roster(&parameters)
            .ok_or_else(|| invalid("unsupported implementation parameter roles"))?;
        let names = declared.iter().map(|parameter| parameter.name.clone()).collect::<Vec<_>>();
        let (dense, shadow) = self.declared_impl_generic_param_maps(source, &implementation.kind, &names);
        let expected = dense.iter().chain(&shadow).map(|(name, id)| (name.as_str(), *id))
            .collect::<std::collections::BTreeSet<_>>();
        let actual = descriptor.type_params.iter().map(|slot| {
            module.strings.get(slot.name).map(|name| (name, slot.id.0))
                .ok_or_else(|| invalid("generic slot lacks its declared name"))
        }).collect::<CodegenResult<std::collections::BTreeSet<_>>>()?;
        if expected != actual || actual.len() != descriptor.type_params.len() {
            return Err(invalid("generic slots differ from the selected implementation and method"));
        }
        if let Some(parameter) = structural_parameter {
            let receiver = self.resolve_impl_receiver(&implementation, &dense, &names)?;
            if !receiver.semantic
                || super::formal_parameters::remapped_receiver(descriptor, remap).as_ref()
                    != Some(&receiver.ty)
            {
                return Err(invalid("structural receiver differs from its selected implementation"));
            }
            let ids = Self::ordered_generic_param_ids(&dense, &shadow);
            let mut parameter_scope = dense.clone();
            parameter_scope.extend(shadow.iter().map(|(name, id)| (name.clone(), *id)));
            let previous_receiver = self.current_impl_receiver.replace(receiver);
            let parameters = self.source_semantic_parameters(source, &parameter_scope, &dense, &ids);
            self.current_impl_receiver = previous_receiver;
            if parameters.first().and_then(Option::as_ref) != Some(parameter) {
                return Err(invalid("structural receiver parameter differs from its selected source signature"));
            }
        }
        let scope = self.declared_impl_generic_scope(&implementation.kind, &names);
        let mut roles = Map::new();
        for mut parameter in declared {
            let id = scope.get(&parameter.name).copied().map(TypeParamId)
                .ok_or_else(|| invalid("implementation parameter has no declared witness slot"))?;
            if !owned.contains(&id) { return Err(invalid("implementation slot was erased or claimed by a method-local binder")); }
            parameter.witness_slot = Some(id);
            parameter.explicit_slot = None;
            if let Some(source) = parameter.value_parameter() {
                let ty = match &source.kind { GenericParamKind::Meta { ty, .. } | GenericParamKind::Const { ty, .. } => ty, _ => unreachable!() };
                let domain = self.resolve_signature_type_ref(ty, &scope)?;
                parameter.value_carrier = self.runtime_value_carrier(&domain);
            }
            roles.insert(id, parameter);
        }
        if roles.len() != owned.len() { return Err(invalid("owner slots do not match the selected implementation")); }
        Ok(roles)
    }

    fn selected_method_declaration<'a>(
        &self, module: &'a VbcModule, descriptor: &FunctionDescriptor,
        remap: &std::collections::HashMap<u32, u32>, owner: &str, source: &verum_ast::FunctionDecl,
        declarations: &mut ImportedImplementations<'a>,
        invalid: &impl Fn(&str) -> CodegenError,
    ) -> CodegenResult<Shared<ImplDecl>> {
        let Some(parent_id) = descriptor.parent_type else {
            return Self::open_method_declaration(module, descriptor, declarations, invalid);
        };
        let parent = module.types.iter().find(|ty| ty.id == parent_id)
            .ok_or_else(|| invalid("missing declaring nominal descriptor"))?;
        declarations.select_parent(parent);
        let mut matches = List::new();
        // The declaration interface and the completed module may both carry
        // this implementation with different local dispatch slots. Generic
        // parameters belong to its exact source declaration.
        let mut seen = std::collections::HashSet::new();
        let mut seen_triggers = std::collections::HashSet::new();
        for carrier in &parent.source_inherent_implementations {
            if carrier.origin_module() != owner || !seen.insert(carrier) { continue; }
            let declaration = declarations.get(carrier).map_err(|_| invalid("malformed implementation authority"))?;
            if declaration.items.iter().any(|item| matches!(&item.kind,
                verum_ast::decl::ImplItemKind::Function(method) if method == source))
            { matches.push(declaration); }
        }
        for implementation in &parent.protocols {
            let Some(carrier) = implementation.source_implementation.as_ref() else { continue; };
            let declaration = declarations.get(carrier).map_err(|_| invalid("malformed implementation authority"))?;
            if Self::is_blanket_impl_declaration(&declaration) {
                let Some(protocol) = module.get_type(crate::types::TypeId(implementation.protocol.0)) else {
                    continue;
                };
                let binds_method = protocol.variants.iter().any(|member| {
                    module.strings.get(member.name) == Some(source.name.name.as_str())
                        && implementation.methods.get(member.tag as usize) == Some(&descriptor.id.0)
                });
                if binds_method
                    && declaration.items.iter().any(|item| matches!(&item.kind,
                        verum_ast::decl::ImplItemKind::Function(method) if method == source))
                {
                    self.collect_blanket_trigger_implementations(
                        parent,
                        owner,
                        descriptor,
                        implementation,
                        carrier,
                        &declaration,
                        &mut seen_triggers,
                        &mut matches,
                        declarations,
                        invalid,
                    )?;
                }
                continue;
            }
            if carrier.origin_module() != owner || !seen.insert(carrier) { continue; }
            if declaration.items.iter().any(|item| matches!(&item.kind,
                verum_ast::decl::ImplItemKind::Function(method) if method == source))
            { matches.push(declaration); }
        }
        if matches.is_empty() {
            // Inherited protocol default methods (e.g. `Eq.ne` on `[T; N]` or
            // `FutureExt.and_then` via blanket `implement<F: Future> FutureExt for F`)
            // are not written inside `declaration.items`, but slot binding records
            // this exact `descriptor.id` on the owning `ProtocolImpl`.
            let mut seen_defaults = std::collections::HashSet::new();
            for implementation in &parent.protocols {
                let Some(carrier) = implementation.source_implementation.as_ref() else {
                    continue;
                };
                let Some(protocol) = module.get_type(crate::types::TypeId(implementation.protocol.0))
                else {
                    continue;
                };
                let binds_default = protocol.variants.iter().any(|member| {
                    module.strings.get(member.name) == Some(source.name.name.as_str())
                        && implementation.methods.get(member.tag as usize) == Some(&descriptor.id.0)
                });
                if !binds_default {
                    continue;
                }
                let declaration = declarations.get(carrier)
                    .map_err(|_| invalid("malformed implementation authority"))?;
                if declaration.items.iter().any(|item| matches!(
                    &item.kind,
                    verum_ast::decl::ImplItemKind::Function(method)
                        if method.name.name == source.name.name
                )) {
                    continue;
                }
                if Self::is_blanket_impl_declaration(&declaration) {
                    self.collect_blanket_trigger_implementations(
                        parent,
                        owner,
                        descriptor,
                        implementation,
                        carrier,
                        &declaration,
                        &mut seen_triggers,
                        &mut matches,
                        declarations,
                        invalid,
                    )?;
                    continue;
                }
                if carrier.origin_module() != owner || !seen_defaults.insert(carrier) {
                    continue;
                }
                matches.push(declaration);
            }
        }
        if matches.len() != 1 { return Err(invalid("selected method requires one exact retained implementation")); }
        let implementation = matches.pop().unwrap();
        let target = remap.get(&parent_id.0).copied().map(crate::types::TypeId)
            .ok_or_else(|| invalid("declaring nominal was not remapped"))?;
        if self.implementation_nominal_id(&implementation.kind) != Some(target) {
            return Err(invalid("retained implementation has a different nominal target"));
        }
        Ok(implementation)
    }

    fn collect_receiver_value_roles(
        &mut self,
        receiver: &TypeRef,
        owned: &Set<TypeParamId>,
        roles: &mut Map<TypeParamId, DeclaredGenericParameter>,
        depth: usize,
        budget: &mut usize,
    ) -> CodegenResult<()> {
        let invalid = |message: &str| {
            CodegenError::new(CodegenErrorKind::InvalidSourceSignature(message.into()))
        };
        if depth > 64 || *budget == 0 {
            return Err(invalid(
                "receiver generic declaration exceeds structural limit",
            ));
        }
        *budget -= 1;
        match receiver {
            TypeRef::Reference { inner, .. }
            | TypeRef::Slice(inner)
            | TypeRef::Array { element: inner, .. } => {
                self.collect_receiver_value_roles(inner, owned, roles, depth + 1, budget)?
            }
            TypeRef::Instantiated { base, args } => {
                let header = self
                    .declaration_generic_roster(*base)
                    .ok_or_else(|| invalid("receiver has no declaration-owned generic roles"))?
                    .into_owned();
                if header.len() != args.len() {
                    return Err(invalid(
                        "receiver argument count does not match its declared generic roles",
                    ));
                }
                let descriptor = self
                    .type_by_id(*base)
                    .ok_or_else(|| invalid("receiver generic roles have no nominal descriptor"))?;
                let owner = descriptor
                    .origin_module
                    .and_then(|id| self.ctx.strings.get(id.0 as usize))
                    .cloned();
                let scope = descriptor
                    .type_params
                    .iter()
                    .filter_map(|parameter| {
                        self.ctx
                            .strings
                            .get(parameter.name.0 as usize)
                            .map(|name| (name.clone(), parameter.id.0))
                    })
                    .collect();
                for (parameter, argument) in header.into_iter().zip(args) {
                    if let Some(source) = parameter.value_parameter() {
                        let TypeRef::Generic(id) = argument else {
                            if !matches!(argument, TypeRef::ConstValue(_) | TypeRef::ConstSequence(_)) {
                                return Err(invalid(
                                    "receiver value slot has no represented witness",
                                ));
                            }
                            continue;
                        };
                        if !owned.contains(id) {
                            continue;
                        }
                        let ty = match &source.kind {
                            GenericParamKind::Meta { ty, .. }
                            | GenericParamKind::Const { ty, .. } => ty,
                            _ => continue,
                        };
                        let owner = owner.as_ref().ok_or_else(|| {
                            invalid("receiver value domain has no declared lexical owner")
                        })?;
                        let previous = self.ctx.lexical_source_module.replace(owner.as_str().into());
                        let carrier = self
                            .resolve_signature_type_ref(ty, &scope)
                            .ok()
                            .and_then(|domain| self.runtime_value_carrier(&domain));
                        self.ctx.lexical_source_module = previous;
                        let mut parameter = parameter.clone();
                        parameter.witness_slot = Some(*id);
                        parameter.explicit_slot = None;
                        parameter.value_carrier = carrier;
                        if let Some(prior) = roles.get(id) {
                            if prior.value_parameter().is_none()
                                || prior.value_carrier != parameter.value_carrier
                            {
                                return Err(invalid(
                                    "receiver gives a generic slot conflicting value carriers",
                                ));
                            }
                        } else {
                            roles.insert(*id, parameter);
                        }
                    } else if let TypeRef::Generic(id) = argument {
                        if owned.contains(id) {
                            let mut parameter = parameter.clone();
                            parameter.witness_slot = Some(*id);
                            parameter.explicit_slot = None;
                            if roles
                                .get(id)
                                .is_some_and(|prior| prior.value_parameter().is_some())
                            {
                                return Err(invalid(
                                    "receiver gives a generic slot conflicting type and value roles",
                                ));
                            }
                            roles.insert(*id, parameter);
                        }
                    } else {
                        self.collect_receiver_value_roles(
                            argument,
                            owned,
                            roles,
                            depth + 1,
                            budget,
                        )?;
                    }
                }
            }
            TypeRef::Tuple(elements) => {
                for element in elements {
                    self.collect_receiver_value_roles(element, owned, roles, depth + 1, budget)?;
                }
            }
            TypeRef::Function { params, return_type, .. } => {
                for component in params.iter().chain(std::iter::once(return_type.as_ref())) {
                    self.collect_receiver_value_roles(component, owned, roles, depth + 1, budget)?;
                }
            }
            _ => (),
        }
        Ok(())
    }

    /// A materialized blanket records the protocol application in the
    /// receiver's generic scope. The blanket header itself names its abstract
    /// receiver. Require the same trigger and method slot as the imported
    /// callable roster before using that application for Self projections.
    pub(super) fn imported_blanket_default_application(
        &self,
        parent: &crate::types::TypeDescriptor,
        owner: &str,
        descriptor: &FunctionDescriptor,
        row: &crate::types::ProtocolImpl,
        declaration: &ImplDecl,
    ) -> Option<TypeRef> {
        use crate::types::TypeId;
        let method = descriptor.source_signature.as_deref()?;
        if declaration.items.iter().any(|item| matches!(
            &item.kind,
            verum_ast::decl::ImplItemKind::Function(implementation)
                if implementation.name.name == method.name.name
        )) {
            return None;
        }
        let protocol = TypeId(row.protocol.0);
        let application = row.application.as_ref()?;
        let source = self.type_by_id(protocol)?;
        if source.type_params.len() != application.arguments.len()
            || !source.variants.iter().any(|member| {
                row.methods.get(member.tag as usize) == Some(&descriptor.id.0)
                    && self.ctx.strings.get(member.name.0 as usize).map(String::as_str)
                        == Some(method.name.as_str())
            })
        {
            return None;
        }
        let mut triggers = List::new();
        self.collect_blanket_trigger_implementations(
            parent,
            owner,
            descriptor,
            row,
            row.source_implementation.as_ref()?,
            declaration,
            &mut Default::default(),
            &mut triggers,
            &mut ImportedImplementations::default(),
            &|message| CodegenError::internal(message.to_owned()),
        ).ok()?;
        if triggers.len() != 1
            || self.implementation_nominal_id(&triggers[0].kind) != Some(parent.id)
        {
            return None;
        }
        Some(if application.arguments.is_empty() {
            TypeRef::Concrete(protocol)
        } else {
            TypeRef::instantiated(protocol, application.arguments.iter().cloned())
        })
    }

    pub(super) fn is_blanket_impl_declaration(declaration: &verum_ast::decl::ImplDecl) -> bool {
        let verum_ast::decl::ImplKind::Protocol { for_type, .. } = &declaration.kind else {
            return false;
        };
        let Some(param_name) = Self::for_type_generic_param_name(for_type) else {
            return false;
        };
        declaration.generics.iter().any(|param| {
            matches!(&param.kind, GenericParamKind::Type { name, .. } if name.name.as_str() == param_name)
        })
    }

    fn blanket_declaration_scope(
        &self,
        carrier: &verum_ast::source_implementation::AssociatedImplementationSource,
        declaration: &verum_ast::decl::ImplDecl,
    ) -> Option<[u8; 32]> {
        let blanket_owner = carrier.origin_module();
        if let Some(blanket) = self.blanket_impls.iter().find(|blanket| {
            blanket.source_module.as_deref() == Some(blanket_owner)
                && *blanket.declaration == *declaration
        }) {
            return blanket.definition.implementation_scope;
        }
        let synthetic = verum_ast::Item {
            kind: verum_ast::ItemKind::Impl(declaration.clone()),
            attributes: Default::default(),
            span: declaration.span,
        };
        let mut hasher = blake3::Hasher::new();
        verum_ast::source_definition::encode_implementation_scope(
            &synthetic,
            blanket_owner,
            verum_ast::source_definition::Limits::default(),
            &mut |bytes| {
                hasher.update(bytes);
            },
        )
        .ok()?;
        Some(*hasher.finalize().as_bytes())
    }

    #[allow(clippy::too_many_arguments)]
    fn collect_blanket_trigger_implementations<'a>(
        &self,
        parent: &'a crate::types::TypeDescriptor,
        owner: &str,
        descriptor: &FunctionDescriptor,
        blanket_row: &crate::types::ProtocolImpl,
        blanket_carrier: &verum_ast::source_implementation::AssociatedImplementationSource,
        blanket_decl: &verum_ast::decl::ImplDecl,
        seen_triggers: &mut std::collections::HashSet<&'a verum_ast::source_implementation::AssociatedImplementationSource>,
        matches: &mut List<Shared<ImplDecl>>,
        declarations: &mut ImportedImplementations<'a>,
        invalid: &impl Fn(&str) -> CodegenError,
    ) -> CodegenResult<()> {
        let Some(materialized_scope) = blanket_row.application.as_ref().map(|app| app.scope) else {
            return Ok(());
        };
        if descriptor
            .source_definition
            .and_then(|definition| definition.implementation_scope)
            != Some(materialized_scope)
        {
            return Ok(());
        }
        let Some(blanket_scope) = self.blanket_declaration_scope(blanket_carrier, blanket_decl) else {
            return Ok(());
        };
        for candidate in &parent.protocols {
            let Some(trigger_carrier) = candidate.source_implementation.as_ref() else {
                continue;
            };
            if trigger_carrier.origin_module() != owner {
                continue;
            }
            let Some(trigger_scope) = candidate.application.as_ref().map(|app| app.scope) else {
                continue;
            };
            if super::blanket_impls::qualify_blanket_scope(trigger_scope, blanket_scope)
                != materialized_scope
            {
                continue;
            }
            if !seen_triggers.insert(trigger_carrier) {
                continue;
            }
            let trigger_decl = declarations.get(trigger_carrier)
                .map_err(|_| invalid("malformed implementation authority"))?;
            matches.push(trigger_decl);
        }
        Ok(())
    }
}
