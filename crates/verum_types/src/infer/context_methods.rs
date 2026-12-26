//! Context calls use the same declaration schemes and obligations as functions.
use super::{InferResult, TypeChecker};
use crate::context::TypeScheme;
use crate::{Result, Type, TypeError};
use verum_ast::ty::GenericArg;
use verum_ast::{Expr, ExprKind, Ident, Span};
use verum_common::{List, Map, Text};

#[derive(Clone)]
pub(super) struct ContextMethodSignatures {
    source: Text,
    methods: Map<Text, TypeScheme>,
    /// Context protocols dispatch through the checked protocol declaration.
    /// The availability view below is not another signature authority.
    protocol: Option<Text>,
}

impl TypeChecker {
    /// Contexts use declaration identities in callable contracts. The consumer's
    /// local names remain available for expressions and for diagnostics.
    pub(super) fn declared_context_identity(&self, name: &Text) -> Result<Text> {
        Ok(self.source_context_identity(name)?
            .unwrap_or_else(|| self.context_checker.context_identity(name).into()))
    }

    /// A preloaded declaration supplies the library contract, not permission
    /// to use its bare name in a source file. Compare the declaring module and
    /// original name, including when an import selected a different spelling.
    pub(super) fn archive_context_origin(&self, binding: &Text) -> Option<(&str, &str)> {
        let owner = &self.context_method_signatures.get(binding)?.source;
        let leaf = &self.context_declarations.get(binding)?.name.name;
        (self.core_metadata.as_ref()?.context_declaring_modules().get(leaf)? == owner)
            .then_some((owner.as_str(), leaf.as_str()))
    }

    pub(super) fn check_archive_context_scope(&self, name: &Text, span: Span) -> Result<()> {
        if self.archive_context_origin(name).is_none()
            || self.context_resolver.is_lenient_contexts()
            || self.context_resolver.is_group(name)
        {
            return Ok(());
        }
        // Replaying an imported signature must keep the producer's own
        // bindings. Only source consumers have a lexical mount requirement.
        let has_source = self.source_type_registration.local_declarations.iter()
            .any(|(path, _)| path == &self.current_module_path)
            || self.context_source_module(&self.module_registry.read()).is_some();
        // A real source type or type parameter can be a value-typed
        // dependency. A homonymous local value cannot authorize a contract.
        if has_source && self.source_context_identity(name)?.is_none()
            && !self.ctx.env.is_type_parameter_mirror(name)
            && self.declaring_source_type_declaration(name).is_none()
        {
            return Err(TypeError::UndefinedContext { name: name.clone(), span });
        }
        Ok(())
    }

    // A projected SDK module supplies exports, but has no source mount tree.
    // Its callable signatures still belong to the archived declaration scope.
    // A real source file, even an empty one, keeps its own lexical scope.
    fn context_source_module(
        &self,
        registry: &verum_modules::ModuleRegistry,
    ) -> Option<verum_common::Shared<verum_modules::ModuleInfo>> {
        self.get_module_with_path_aliases(&self.current_module_path, registry)
            .filter(|module| !module.file_id.is_dummy() || !module.ast.items.is_empty())
    }

    fn source_context_identity(&self, name: &Text) -> Result<Option<Text>> {
        use super::source_declarations::{MountTargetKind, source_mount_targets};
        use verum_ast::ItemKind;
        use verum_modules::{ExportKind, ModulePath};
        let owner = &self.current_module_path;
        let registry = self.module_registry.read();
        let module = self.context_source_module(&registry);
        let owner_path = ModulePath::from_str(owner);
        let mut explicit = verum_common::Set::<Text>::new();
        let mut glob = verum_common::Set::<Text>::new();
        // Standalone declaration preparation can run before a registry
        // entry exists. Its headers and bodies must agree on the owner of
        // a lexical context, including one declared after the implementation.
        // A pending editor buffer owns its import list, including a removed
        // mount which may still be present in the registered module.
        let ast = self.source_type_registration.local_declarations.iter().rev()
            .find(|(path, _)| path == owner)
            .map(|(_, source)| &**source)
            .or_else(|| module.as_ref().map(|info| &info.ast));
        let Some(ast) = ast else {
            drop(registry);
            return Ok(self.metadata_context_identity(name));
        };
        for item in &ast.items {
            if !self.cfg_evaluator.should_include_item(item) { continue; }
            match &item.kind {
                ItemKind::Context(declaration) if declaration.name.name == *name => {
                    return Ok(Some(verum_common::qualified_name::qualify_module_name(owner, name)));
                }
                ItemKind::Type(declaration) if declaration.name.name == *name
                    && matches!(&declaration.body, verum_ast::TypeDeclBody::Protocol(protocol) if protocol.is_context) => {
                    return Ok(Some(verum_common::qualified_name::qualify_module_name(owner, name)));
                }
                ItemKind::Mount(mount) => {
                    source_mount_targets(mount, &owner_path, name, |target, kind| {
                        let (surface, exported_name) = match kind {
                            MountTargetKind::Glob => (target, name.clone()),
                            MountTargetKind::Named => {
                                let (Some(parent), Some(leaf)) = (target.parent(), target.name()) else { return };
                                (parent, leaf.clone())
                            }
                        };
                        let Some(source) = self.get_module_with_path_aliases(&surface.to_string(), &registry) else { return };
                        let Some(export) = source.exports.get(&exported_name) else { return };
                        if export.kind != ExportKind::Context { return; }
                        let Some(definition) = registry.get(export.source_module) else { return };
                        let leaf = export.original_name.as_ref().unwrap_or(&export.name);
                        let key = verum_common::qualified_name::qualify_module_name(&definition.path.to_string(), leaf);
                        let slot = match kind { MountTargetKind::Named => &mut explicit, MountTargetKind::Glob => &mut glob };
                        slot.insert(key);
                    });
                }
                _ => {}
            }
        }
        let selected = if explicit.is_empty() { glob } else { explicit };
        if selected.len() > 1 {
            let mut candidates: List<_> = selected.into_iter().collect();
            candidates.sort();
            return Err(TypeError::AmbiguousName { name: name.clone(), sources: candidates.join(", ").into(), span: ast.span });
        }
        Ok(selected.into_iter().next())
    }

    fn metadata_accessible_context(&self, qualified: &Text) -> bool {
        let Some(metadata) = self.core_metadata.as_ref() else { return false };
        let Some((decl_owner, leaf)) = qualified.rsplit_once('.') else { return false };
        let decl_owner_text = Text::from(decl_owner);
        let leaf_text = Text::from(leaf);
        if let Some(desc) = metadata.get_type(qualified.as_str())
            && Self::metadata_declaring_key(desc) == *qualified
        {
            let is_context_protocol = matches!(
                desc.source_declaration.as_ref().map(|d| &d.body),
                Some(verum_ast::TypeDeclBody::Protocol(body)) if body.is_context
            );
            let is_context_decl = metadata.declared_context_owners().contains(qualified);
            if is_context_protocol || is_context_decl {
                return self
                    .check_archived_type_visibility(desc, &decl_owner_text, &leaf_text, Span::dummy())
                    .is_ok();
            }
        }
        if metadata
            .context_declaring_modules()
            .get(&leaf_text)
            .is_some_and(|owner| owner.as_str() == decl_owner)
            && let Some(decl) = metadata.context_decl_nodes().get(&leaf_text)
        {
            return self
                .check_declared_member_visibility(
                    &decl_owner_text,
                    &leaf_text,
                    &Some(decl.visibility.clone()),
                    Span::dummy(),
                    || Some(decl.span),
                )
                .is_ok();
        }
        false
    }

    fn metadata_canonical_context(&self, target: &Text) -> Option<Text> {
        let canonical = if let Some((t_owner, t_leaf)) = target.rsplit_once('.') {
            let (true_name, true_owner) = self
                .reexport_source_module_for(t_owner, t_leaf)
                .unwrap_or_else(|| (t_leaf.into(), t_owner.into()));
            verum_common::qualified_name::qualify_module_name(&true_owner, &true_name)
        } else {
            target.clone()
        };
        self.metadata_accessible_context(&canonical).then_some(canonical)
    }

    fn metadata_context_identity(&self, name: &Text) -> Option<Text> {
        let metadata = self.core_metadata.as_ref()?;
        let owner = &self.current_module_path;
        let local = verum_common::qualified_name::qualify_module_name(owner, name);
        if self.metadata_accessible_context(&local) {
            return Some(local);
        }
        if let Some(binding) = metadata
            .get_declaration_context_bindings(owner.as_str())
            .and_then(|bindings| bindings.get(name))
        {
            return binding
                .as_ref()
                .and_then(|target| self.metadata_canonical_context(target));
        }
        if let Some(binding) = metadata
            .get_declaration_type_bindings(owner.as_str())
            .and_then(|bindings| bindings.get(name))
        {
            return binding
                .as_ref()
                .and_then(|target| self.metadata_canonical_context(target));
        }
        None
    }

    pub(super) fn resolve_declared_callable_contexts(
        &mut self,
        contexts: &[verum_ast::context::ContextRequirement],
        span: Span,
    ) -> Result<crate::di::requirement::ContextRequirement> {
        use crate::di::requirement::ContextRequirement;
        self.ensure_using_types_registered(contexts)?;
        let mut written = contexts.to_vec();
        for requirement in &mut written {
            if let Some(name) = requirement.path.as_ident() {
                if let Some(identity) = self.source_context_identity(&name.name)? {
                    // Only canonical identities persist across source scopes. A
                    // consumer must never acquire an unmounted name merely because
                    // an imported function mentions it in its own declaration.
                    self.context_resolver.register_protocol_as_context(identity.clone());
                    requirement.path = verum_ast::ty::Path::single(Ident::new(identity, name.span));
                }
            } else {
                let path_str = self.path_to_string(&requirement.path);
                let has_source = {
                    let registry = self.module_registry.read();
                    self.context_source_module(&registry).is_some()
                };
                if !has_source
                    && let Some(identity) = self.metadata_canonical_context(&path_str)
                {
                    self.context_resolver.register_protocol_as_context(identity.clone());
                    requirement.path = verum_ast::ty::Path::single(Ident::new(identity, requirement.span));
                }
            }
        }
        let requirement = self.context_resolver.resolve_requirement(&written, span)?;
        let mut resolved = ContextRequirement::empty();
        for context in requirement.iter() {
            let mut context = context.clone();
            // The resolver can also expand a context group.
            if !context.name.as_str().contains('.') {
                context.name = self.declared_context_identity(&context.name)?;
            }
            resolved.add_context(context);
        }
        Ok(resolved)
    }

    pub(super) fn register_context_method_source(&mut self, name: Text) {
        self.register_context_method_source_in(name, self.current_module_path.clone());
    }

    pub(super) fn register_context_method_source_in(&mut self, name: Text, source: Text) {
        self.context_method_signatures.insert(
            name,
            ContextMethodSignatures {
                source,
                methods: Map::new(),
                protocol: None,
            },
        );
    }

    pub(super) fn publish_context_protocol_binding(
        &mut self,
        declaration: &verum_ast::TypeDecl,
        identity: &Text,
        binding: Text,
    ) {
        let verum_ast::TypeDeclBody::Protocol(body) = &declaration.body else {
            return;
        };
        if !body.is_context {
            return;
        }
        // This projection supplies lexical availability and method names only.
        // Associated members, supers, kinds and all method constraints remain
        // in the checked protocol selected by its canonical identity.
        let availability = verum_ast::ContextDecl {
            visibility: declaration.visibility.clone(),
            is_async: false,
            name: declaration.name.clone(),
            generics: declaration.generics.clone(),
            methods: body
                .items
                .iter()
                .filter_map(|item| match &item.kind {
                    verum_ast::decl::ProtocolItemKind::Function { decl, .. } => Some(decl.clone()),
                    _ => None,
                })
                .collect(),
            associated_types: List::new(),
            associated_consts: List::new(),
            sub_contexts: List::new(),
            span: declaration.span,
        };
        self.context_checker
            .register_context_binding(binding.clone(), identity.clone(), availability.clone());
        self.context_declarations
            .insert(binding.clone(), availability);
        self.context_resolver
            .register_protocol_as_context(binding.clone());
        self.context_resolver.register_context_type(
            binding.clone(),
            Type::Named {
                path: Self::text_to_path(identity),
                args: List::new(),
            },
        );
        self.context_method_signatures.insert(
            binding,
            ContextMethodSignatures {
                source: identity
                    .rsplit_once('.')
                    .map_or("", |(owner, _)| owner)
                    .into(),
                methods: Map::new(),
                protocol: Some(identity.clone()),
            },
        );
    }

    pub(super) fn context_protocol_binding(&self, name: &str) -> Option<&Text> {
        let identity = self
            .context_method_signatures
            .get(&Text::from(name))?
            .protocol
            .as_ref()?;
        // A later concrete type of the same spelling must still shadow the
        // context. An imported protocol's qualified head is its own identity.
        match self.ctx.lookup_type(name) {
            Some(Type::Named { path, .. }) => {
                let selected = self.path_to_string(path);
                (selected == *identity || selected.as_str() == name).then_some(identity)
            }
            None if name == identity.as_str()
                && self
                    .protocol_checker
                    .read()
                    .get_protocol_definition(identity)
                    .is_some_and(|p| p.is_injectable()) =>
            {
                Some(identity)
            }
            None => None,
            _ => None,
        }
    }

    pub(super) fn try_context_method_call(
        &mut self,
        receiver: &Expr,
        method: &Ident,
        type_args: &List<GenericArg>,
        args: &[Expr],
        span: Span,
    ) -> Result<Option<InferResult>> {
        let Some(ty) = self.try_context_method_value(receiver, method, type_args, span)? else {
            return Ok(None);
        };
        let Type::Function {
            params,
            return_type,
            contexts,
            ..
        } = ty
        else {
            return Err(TypeError::Other(
                "context method has no callable signature".into(),
            ));
        };
        if params.len() != args.len() {
            return Err(self.arity_error(method.name.clone(), params.len(), args.len(), span));
        }
        if let Some(contexts) = contexts {
            self.check_callable_contexts(&contexts, span)?;
        }
        for (argument, parameter) in args.iter().zip(&params) {
            let expected = self.unifier.apply(parameter);
            self.check_expr(argument, &expected)?;
        }
        let result = self.resolve_call_output(
            &return_type,
            &Map::new(),
            &[],
            &crate::ty::Substitution::new(),
            span,
        )?;
        Ok(Some(InferResult::new(result)))
    }

    pub(super) fn try_context_method_value(
        &mut self,
        receiver: &Expr,
        method: &Ident,
        type_args: &List<GenericArg>,
        span: Span,
    ) -> Result<Option<Type>> {
        let ExprKind::Path(path) = &receiver.kind else {
            return Ok(None);
        };
        let receiver_key = self.path_to_string(path);
        let requirement = self
            .current_source_contexts
            .iter()
            .find(|requirement| {
                !requirement.is_negative
                    && (requirement
                        .alias
                        .as_ref()
                        .or(requirement.name.as_ref())
                        .is_some_and(|alias| alias.name == receiver_key)
                        || self.path_to_string(&requirement.path) == receiver_key)
            })
            .cloned();
        let context_name = requirement
            .as_ref()
            .map(|r| self.path_to_string(&r.path))
            .unwrap_or_else(|| receiver_key.clone());
        if self.user_type_shadows_context(&context_name) {
            return Ok(None);
        }
        let Some(declaration) = self.context_declarations.get(&context_name).cloned() else {
            return Ok(None);
        };
        if !self.context_checker.is_available(&context_name)
            && !self.context_resolver.is_lenient_contexts()
        {
            self.check_archive_context_scope(&context_name, receiver.span)?;
            return Err(TypeError::MissingContext {
                context: context_name,
                span,
            });
        }
        if let Some(identity) = self.context_protocol_binding(&context_name).cloned() {
            let owner_arguments = requirement
                .as_ref()
                .map(|r| {
                    r.args
                        .iter()
                        .cloned()
                        .map(GenericArg::Type)
                        .collect::<List<_>>()
                })
                .unwrap_or_default();
            let path = Self::text_to_path(&identity);
            let arguments = self.protocol_application_arguments(&path, &owner_arguments, None)?;
            let receiver = Type::Named {
                path,
                args: arguments.clone(),
            };
            let selected = self
                .applied_protocol_method_in_hierarchy(
                    &identity,
                    &arguments,
                    &receiver,
                    &method.name,
                    span,
                )?
                .ok_or_else(|| TypeError::UndefinedContextMethod {
                    context: context_name.clone(),
                    method: method.name.clone(),
                    span,
                })?;
            if selected.scope.as_ref().is_some_and(|scope| scope.requires_unsafe) {
                self.require_unsafe_callable(&selected.name, span)?;
            }
            return self
                .instantiate_applied_protocol_method(&selected, &receiver, type_args, span)
                .map(Some);
        }
        self.context_checker
            .check_context_call(&context_name, &method.name, span)?;
        // Resolve the owner's arguments in the caller's scope, before entering
        // the declaration's binders. Method arguments occupy separate slots.
        let owner_arguments: List<GenericArg> = requirement
            .as_ref()
            .map(|r| r.args.iter().cloned().map(GenericArg::Type).collect())
            .unwrap_or_default();
        let owner_count = declaration
            .generics
            .iter()
            .filter(|parameter| !parameter.is_implicit)
            .count();
        if owner_arguments.len() != owner_count {
            return Err(TypeError::OtherWithCodeSpanned {
                code: "E408".into(),
                msg: format!(
                    "context '{context_name}' requires {} type arguments, got {}",
                    owner_count,
                    owner_arguments.len()
                )
                .into(),
                span,
            });
        }

        let function = declaration.methods.iter().find(|f| f.name.name == method.name)
            .ok_or_else(|| TypeError::UndefinedContextMethod {
                context: context_name.clone(), method: method.name.clone(), span,
            })?;
        if function.is_unsafe {
            self.require_unsafe_callable(&function.name.name, span)?;
        }
        let scheme = self.context_method_scheme(&context_name, &declaration, function)?;
        let instance = self.instantiate_value_instance(&scheme, span)?;
        if let Some(slots) = &instance.explicit_method_vars {
            let owner_slots = slots.iter().take(owner_count).cloned().collect();
            self.bind_explicit_method_arguments(
                Some(&owner_slots),
                &owner_arguments,
                method,
                span,
            )?;
            let method_slots = slots.iter().skip(owner_count).cloned().collect();
            self.bind_explicit_method_arguments(Some(&method_slots), type_args, method, span)?;
        }
        Ok(Some(self.unifier.apply(&instance.ty)))
    }

    pub(super) fn context_method_scheme(
        &mut self,
        context_name: &Text,
        declaration: &verum_ast::ContextDecl,
        function: &verum_ast::FunctionDecl,
    ) -> Result<TypeScheme> {
        let cached = self
            .context_method_signatures
            .get(context_name)
            .and_then(|signatures| signatures.methods.get(&function.name.name))
            .cloned();
        if let Some(scheme) = cached {
            return Ok(scheme);
        }
        let mut function = function.clone();
        function.params.retain(|parameter| !parameter.is_self());
        let source = self
            .context_method_signatures
            .get(context_name)
            .map(|s| s.source.clone())
            .unwrap_or_else(|| self.current_module_path.clone());
        let mut generics = declaration.generics.clone();
        generics.extend(function.generics.iter().cloned());
        function.generics = generics;
        // The provider's receiver is implicit; an unannotated requirement
        // returns Unit, unlike a function body whose result can be inferred.
        if function.return_type.is_none() {
            function.return_type = Some(verum_ast::Type::unit(function.span));
        }
        let owner = std::mem::replace(&mut self.current_module_path, source);
        let resolving = std::mem::replace(&mut self.resolving_source_signature, true);
        let self_type = self.current_self_type.take();
        self.push_decl_param_frame(indexmap::IndexMap::new());
        let qualified_method = format!("{}.{}", declaration.name.name, function.name.name).into();
        let result = self.source_function_scheme_named(&function, &qualified_method);
        self.pop_decl_param_frame();
        self.current_self_type = self_type;
        self.resolving_source_signature = resolving;
        self.current_module_path = owner;
        let scheme = result?;
        if let Some(signatures) = self.context_method_signatures.get_mut(context_name) {
            signatures
                .methods
                .insert(function.name.name.clone(), scheme.clone());
        }
        Ok(scheme)
    }
}
