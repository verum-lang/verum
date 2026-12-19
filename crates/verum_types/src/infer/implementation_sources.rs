//! Source-owned implementation admission shared by protocol and inherent methods.
use super::TypeChecker;
use crate::{Result, TypeError, ty::Type};
use crate::core_metadata::TypeDescriptor;
use verum_ast::source_implementation::AssociatedImplementationSource;
use verum_common::{List, Text};

#[derive(Clone, Debug)]
pub(super) struct ImportedStructuralMethod {
    provider: Text,
    span: verum_ast::Span,
    receiver: Type,
    permission: verum_ast::method_dispatch::ReceiverKind,
    scopes: verum_common::Set<Text>,
}

/// A source search discriminator. Only the protocol checker can prove that
/// the complete receiver, generic arguments and conditions match.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum StructuralProtocolHead {
    Unit,
    Tuple(usize),
    Function(usize),
    Reference(verum_ast::expr::ReferenceKind, bool),
    Array,
    Slice,
}

/// A named mount brings the selected protocol's own implementation headers
/// into scope. A proof query only needs candidates for its receiver shape.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum ProtocolOwnerSelection {
    ImportedProtocol,
    Obligation(Option<StructuralProtocolHead>),
}

impl StructuralProtocolHead {
    pub(super) fn of(receiver: &Type) -> Option<Self> {
        match receiver {
            Type::Unit => Some(Self::Unit),
            Type::Tuple(parts) => Some(Self::Tuple(parts.len())),
            Type::Function { params, .. } => Some(Self::Function(params.len())),
            Type::Array { .. } => Some(Self::Array),
            Type::Slice { .. } => Some(Self::Slice),
            _ => receiver.reference_parts().map(|(_, mutable, tier)| Self::Reference(tier, mutable)),
        }
    }

    fn of_source(target: &verum_ast::Type) -> Option<Self> {
        use verum_ast::{TypeKind, expr::ReferenceKind};
        match &target.kind {
            TypeKind::Unit => Some(Self::Unit),
            TypeKind::Tuple(parts) => Some(Self::Tuple(parts.len())),
            TypeKind::Function { params, .. } => Some(Self::Function(params.len())),
            TypeKind::Array { .. } => Some(Self::Array),
            TypeKind::Slice(_) => Some(Self::Slice),
            TypeKind::Reference { mutable, .. } => Some(Self::Reference(ReferenceKind::Managed, *mutable)),
            TypeKind::CheckedReference { mutable, .. } => Some(Self::Reference(ReferenceKind::Checked, *mutable)),
            TypeKind::UnsafeReference { mutable, .. } => Some(Self::Reference(ReferenceKind::Unsafe, *mutable)),
            _ => None,
        }
    }

    pub(super) fn matches_source(self, target: &verum_ast::Type) -> bool {
        Self::of_source(target) == Some(self)
    }
}

impl TypeChecker {
    /// Named exports are already bound through ExportTable. Follow only the
    /// remaining implementation surface of glob re-exports, once per owner,
    /// without re-registering every named declaration at each facade hop.
    pub(super) fn import_non_nominal_reexports(
        &mut self,
        owner: &str,
        registry: &verum_modules::ModuleRegistry,
    ) -> Result<()> {
        let mut pending = List::from_single(Text::from(owner));
        let mut visited = verum_common::Set::new();
        while let Some(owner) = pending.pop() {
            if !visited.insert(owner.clone()) { continue; }
            let source = registry.get_by_path(&owner);
            let inline = source.is_none().then(|| self.inline_modules.get(&owner).and_then(|module| module.items.clone())).flatten();
            let Some(items) = source.as_ref().map(|module| &module.ast.items).or(inline.as_ref()) else { continue; };
            self.import_structural_methods(&owner, items)?;
            self.import_primitive_impl_blocks(&owner, items)?;
            let mut mounts = List::new();
            super::collect_inline_mount_reexports_recursive(items, &owner, &mut mounts);
            pending.extend(mounts.into_iter().filter_map(|(path, item)| item.is_none().then_some(path)));
        }
        Ok(())
    }

    pub(super) fn global_opaque_owner(descriptor: &TypeDescriptor) -> bool {
        descriptor.module_path.is_empty() && descriptor.origin_module_path.is_none()
            && descriptor.source_declaration.is_none()
            && matches!(descriptor.kind, crate::core_metadata::TypeDescriptorKind::Opaque)
    }

    pub(super) fn metadata_implementation_target(descriptor: &TypeDescriptor) -> Type {
        // Only the global opaque catalogue represents a structural receiver.
        // Its element, extent and product components are bound by the header.
        if Self::global_opaque_owner(descriptor) {
            if let Some(arity) = verum_ast::source_implementation::product_method_arity(&descriptor.name) {
                return Type::Tuple(std::iter::repeat_n(Type::Unknown, arity).collect());
            }
            if let Some(arity) = verum_ast::source_implementation::function_method_arity(&descriptor.name) {
                return Type::function(std::iter::repeat_n(Type::Unknown, arity).collect(), Type::Unknown);
            }
            match descriptor.name.as_str() {
                "Slice" => return Type::Slice { element: Box::new(Type::Unknown) },
                "Array" => return Type::Array { element: Box::new(Type::Unknown), size: None },
                _ => {}
            }
        }
        let represented = super::helpers::parse_descriptor_type_string(&descriptor.name);
        if !matches!(represented, Type::Unknown)
            && represented.primitive_name().is_some_and(|name|
                Type::canonical_primitive(descriptor.name.as_str()) == name)
        { represented } else {
            Type::Named { path: Self::text_to_path(&Self::metadata_declaring_key(descriptor)), args: List::new() }
        }
    }

    pub(super) fn with_metadata_implementation_source<T>(
        &mut self,
        source: &AssociatedImplementationSource,
        operation: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        self.with_implementation_owner(source.origin_module(), operation)
    }

    fn with_implementation_owner<T>(
        &mut self,
        owner: &str,
        operation: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        let previous_owner = std::mem::replace(&mut self.current_module_path, owner.into());
        let previous_signature_scope = std::mem::replace(&mut self.resolving_source_signature, true);
        let previous_parameters = std::mem::take(&mut self.decl_param_frames);
        // The importing function's generic variables are not declarations in
        // the implementation's lexical environment.
        let is_parameter = |ty: &Type| matches!(ty, Type::Var(_) | Type::TypeConstructor { .. } | Type::Meta { .. });
        let previous_bindings: List<_> = self.ctx.type_defs.iter()
            .filter(|(_, ty)| is_parameter(ty)).map(|(name, ty)| (name.clone(), ty.clone())).collect();
        for (name, _) in &previous_bindings { self.ctx.type_defs.remove(name); }
        self.ctx.enter_scope();
        let result = operation(self);
        self.ctx.exit_scope();
        self.ctx.type_defs.retain(|_, ty| !is_parameter(ty));
        for (name, ty) in previous_bindings { self.ctx.type_defs.insert(name, ty); }
        self.decl_param_frames = previous_parameters;
        self.resolving_source_signature = previous_signature_scope;
        self.current_module_path = previous_owner;
        result
    }

    /// Use only a checked transparent alias to find the declaration shape.
    /// The original named receiver is still needed for its own implementations.
    pub(super) fn structural_protocol_head(
        &self,
        receiver: &Type,
        span: verum_ast::Span,
    ) -> Result<Option<StructuralProtocolHead>> {
        if !matches!(receiver, Type::Named { .. } | Type::Generic { .. }) {
            return Ok(StructuralProtocolHead::of(receiver));
        }
        let staged = self.staged_proof_receiver(receiver, span)?;
        let registry = self.protocol_checker.read();
        Ok(registry.resolve_alias_head(staged.as_ref().unwrap_or(receiver))
            .as_deref().and_then(StructuralProtocolHead::of))
    }

    /// A protocol can own implementations for receivers with no declaring
    /// module of their own. Admit relevant headers in the protocol's scope.
    pub(super) fn load_protocol_owner_candidates(
        &mut self, protocol: &Text, selection: ProtocolOwnerSelection,
    ) -> Result<()> {
        use verum_ast::{ItemKind, decl::ImplKind};
        let Some((owner, name)) = protocol.rsplit_once('.') else { return Ok(()) };
        if !matches!(selection, ProtocolOwnerSelection::Obligation(Some(_))) && self.blanket_impls_registered_modules.contains(owner) { return Ok(()); }
        let Some(module) = self.module_registry.read().get_by_path(owner) else { return Ok(()) };
        let key = (protocol.clone(), selection);
        if !self.source_type_registration.loading_owner_candidates.insert(key.clone()) { return Ok(()); }
        let result = self.with_implementation_owner(owner, |checker| {
            for item in &module.ast.items {
                let ItemKind::Impl(declaration) = &item.kind else { continue };
                let ImplKind::Protocol { protocol: path, for_type, .. } = &declaration.kind else { continue };
                if !checker.cfg_evaluator.should_include_item(item) {
                    continue;
                }
                match selection {
                    ProtocolOwnerSelection::ImportedProtocol => {
                        if !checker.source_path_declares(path, owner, name) { continue; }
                    }
                    ProtocolOwnerSelection::Obligation(structural) => {
                        if !checker.is_blanket_impl_for_type(for_type, &declaration.generics)
                            && !structural.is_some_and(|head| head.matches_source(for_type)) {
                            continue;
                        }
                        let selected = checker.resolve_protocol_reference(path)?;
                        if checker.path_to_string(&selected) != *protocol { continue; }
                    }
                }
                checker.register_blanket_impl_from_ast(declaration)?;
            }
            Ok(())
        });
        self.source_type_registration.loading_owner_candidates.remove(&key);
        result
    }

    /// Unlike a nominal type, a structural receiver has no declaration to
    /// mount. A glob imports the signatures of its public inherent members.
    pub(super) fn import_structural_methods(
        &mut self,
        module_path: &str,
        items: &[verum_ast::Item],
    ) -> Result<()> {
        use verum_ast::{
            ItemKind, TypeKind,
            decl::{ImplItemKind, ImplKind, Visibility},
        };
        let owner: Text = module_path.into();
        for item in items {
            let ItemKind::Impl(declaration) = &item.kind else {
                continue;
            };
            let ImplKind::Inherent(target) = &declaration.kind else {
                continue;
            };
            let family: Text = match target.kind {
                TypeKind::Array { .. } => "Array".into(),
                TypeKind::Slice(_) => "Slice".into(),
                TypeKind::Function { ref params, .. } =>
                    verum_ast::source_implementation::function_method_catalogue(params.len()),
                _ => continue,
            };
            if !self.cfg_evaluator.should_include_item(item) {
                continue;
            }
            let members: Vec<_> = declaration.items.iter().filter(|member|
                self.cfg_evaluator.should_include(&member.attributes)
                    && matches!(&member.kind, ImplItemKind::Function(f) if f.visibility == Visibility::Public && f.params.iter().any(|p| p.is_self()))
            ).collect();
            if members.is_empty() {
                continue;
            }
            let mut implementation = verum_ast::source_signature::source_associated_implementation_items(
                declaration,
                &members,
            )
            .map_err(TypeError::Other)?;
            // The validated header describes the imported domain. Live source
            // also supplies each admitted member's executable declaration.
            implementation.items = members.iter().map(|member| (**member).clone()).collect();
            self.with_implementation_owner(owner.as_str(), |checker| {
                checker.register_impl_block(&implementation)
            })?;
            let methods = self.inherent_methods.read();
            for member in members {
                let ImplItemKind::Function(f) = &member.kind else {
                    unreachable!()
                };
                let scheme = methods
                    .get(&family)
                    .and_then(|methods| methods.get(&f.name.name));
                let Some(receiver) = scheme.and_then(|scheme| scheme.impl_self_type.as_ref())
                else {
                    return Err(TypeError::Other(
                        format!(
                            "missing structural implementation of {owner}.{}",
                            f.name.name
                        )
                        .into(),
                    ));
                };
                let declarations = self
                    .source_type_registration
                    .structural_methods
                    .entry(f.name.name.clone())
                    .or_default();
                if let Some(known) = declarations
                    .iter_mut()
                    .find(|entry| entry.provider == owner && entry.span == f.span)
                {
                    known.scopes.insert(self.current_module_path.clone());
                } else {
                    declarations.push(ImportedStructuralMethod {
                        provider: owner.clone(),
                        span: f.span,
                        receiver: receiver.clone(),
                        permission: verum_ast::method_dispatch::ReceiverKind::from_declaration(f),
                        scopes: [self.current_module_path.clone()].into_iter().collect(),
                    });
                }
            }
        }
        Ok(())
    }

    pub(super) fn check_structural_method_import(
        &self,
        receiver: &Type,
        member: &Text,
        span: verum_ast::Span,
    ) -> Result<()> {
        let Some(declarations) = self.source_type_registration.structural_methods.get(member)
        else {
            return Ok(());
        };
        let mut receiver = receiver;
        while let Type::Reference { inner, .. }
        | Type::CheckedReference { inner, .. }
        | Type::UnsafeReference { inner, .. } = receiver
        {
            receiver = inner;
        }
        if !matches!(receiver, Type::Slice { .. } | Type::Array { .. }) {
            return Ok(());
        }
        let mut visible: Vec<_> = declarations
            .iter()
            .filter(|entry| {
                entry.scopes.contains(&self.current_module_path)
                    || entry.provider == self.current_module_path
            })
            .filter(|entry| {
                matches!(
                    (&entry.receiver, receiver),
                    (Type::Slice { .. }, Type::Slice { .. } | Type::Array { .. })
                        | (Type::Array { .. }, Type::Array { .. })
                )
            })
            .collect();
        // Array members take precedence over the implicit borrowed slice view.
        if matches!(receiver, Type::Array { .. })
            && visible
                .iter()
                .any(|entry| matches!(entry.receiver, Type::Array { .. }))
        {
            visible.retain(|entry| matches!(entry.receiver, Type::Array { .. }));
        }
        if visible.len() > 1 {
            let mut candidates: List<Text> =
                visible.iter().map(|entry| entry.provider.clone()).collect();
            candidates.sort();
            return Err(TypeError::AmbiguousName {
                name: member.clone(),
                sources: candidates.join(", ").into(),
                span,
            });
        }
        if let Some(entry) = visible.first() {
            let pattern = &entry.receiver;
            let actual =
                crate::protocol::inherent_receiver_view(pattern, receiver, Some(entry.permission));
            if self
                .protocol_checker
                .read()
                .try_match_type(pattern, actual.as_ref())
                .is_some()
            {
                return Ok(());
            }
        }
        Err(TypeError::MethodNotFound {
            method: member.clone(),
            ty: receiver.to_string().into(),
            span,
            did_you_mean: None,
            field_fn: None,
        })
    }

    pub(super) fn register_metadata_inherent_sources(
        &mut self,
        type_name: &Text,
        descriptor: &TypeDescriptor,
    ) -> Result<()> {
        let metadata = self.core_metadata.clone().ok_or_else(|| TypeError::Other("implementation admission requires an installed metadata snapshot".into()))?;
        let owner = Self::metadata_declaring_key(descriptor);
        let Some(sources) = metadata.get_inherent_implementations(owner.as_str()) else { return Ok(()); };
        let target = Self::metadata_implementation_target(descriptor);
        for (position, source) in sources.iter().enumerate() {
            let key = (owner.clone(), position);
            if self.metadata_inherent_receipts.contains(&key) || !self.metadata_inherent_loading.insert(key.clone()) { continue; }
            let result = (|| {
            let declaration = source.declaration().map_err(TypeError::Other)?;
            for item in &declaration.items {
                let verum_ast::decl::ImplItemKind::Function(function) = &item.kind else { continue; };
                let qualified: Text = format!("{}.{}", owner, function.name.name).into();
                let unqualified: Text = format!("{}.{}", descriptor.name, function.name.name).into();
                let owned = |method: &crate::core_metadata::FunctionDescriptor|
                    Self::metadata_function_owner(method, &metadata)
                        .is_some_and(|target| Self::metadata_declaring_key(target) == owner);
                let primary = metadata.get_function(qualified.as_str()).or_else(|| metadata.get_function(unqualified.as_str()))
                    .filter(|method| owned(method))
                    .ok_or_else(|| TypeError::Other(format!("inherent declaration has no owned method descriptor: {qualified}").into()))?;
                if let Some(signature) = &primary.source_signature && signature != function {
                    // The single lookup slot can represent a sibling. Replay
                    // the current header only with its own retained declaration.
                    let matches = metadata.module_functions(source.origin_module()).is_some_and(|fns| {
                        fns.values().any(|method|
                            method.source_signature.as_ref() == Some(function) && owned(method)
                                && method.origin_module_path.as_ref().unwrap_or(&method.module_path).as_str() == source.origin_module())
                    });
                    if !matches {
                        return Err(TypeError::Other(format!("inherent method declaration disagrees with its signature: {qualified}").into()));
                    }
                }
            }
            self.with_metadata_implementation_source(source, |checker|
                checker.register_owned_inherent_impl_block(&declaration, &target))
            })();
            self.metadata_inherent_loading.remove(&key);
            result?;
            self.metadata_inherent_receipts.insert(key);
        }
        // A mount alias selects this exact declaration. Reuse its completed
        // schemes, preserving parameter identities and receiver constraints.
        if *type_name != owner {
            let mut methods = self.inherent_methods.write();
            if let Some(declared) = methods.get(&owner).cloned() {
                methods.entry(type_name.clone()).or_default().extend(declared);
            }
        }
        Ok(())
    }
}
