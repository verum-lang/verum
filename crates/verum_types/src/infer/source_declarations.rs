//! Declaration-owned source signatures and inferred receiver method closure.

use super::TypeChecker;
use crate::{Result, Type, TypeError};
use verum_ast::{Span, decl::ImplItemKind};
use verum_common::{List, Set, Shared, Text};
use verum_modules::{ModuleInfo, ModulePath, visibility::VisibilityChecker};

#[derive(Clone, Debug)]
pub(super) enum SourceModule {
    Registered(Shared<verum_modules::ModuleInfo>),
    Lexical(Shared<verum_ast::Module>),
}

impl SourceModule {
    pub(super) fn module(&self) -> &verum_ast::Module {
        match self {
            Self::Registered(module) => &module.ast,
            Self::Lexical(module) => module,
        }
    }
}

/// Prelude selection is a syntax fact of an immutable source snapshot.
/// Registry reads and the visibility of its exports are checked at each lookup.
#[derive(Debug, Default)]
pub(super) struct SourcePrelude {
    last: std::cell::RefCell<Option<(SourceModule, Option<&'static str>)>>,
}

impl SourcePrelude {
    fn path(&self, module: &verum_ast::Module, retain: impl FnOnce() -> SourceModule) -> Option<&'static str> {
        let mut last = self.last.borrow_mut();
        if let Some((previous, path)) = last.as_ref()
            && std::ptr::eq(previous.module(), module)
        {
            return *path;
        }
        let path = verum_ast::prelude::implicit_prelude_path(module);
        *last = Some((retain(), path));
        path
    }
}

/// An immutable declaration location, not a memoized lookup result. Registered
/// modules and active lexical scopes already own their syntax: retain that exact
/// snapshot until registration finishes instead of copying its complete body.
#[derive(Clone, Debug)]
pub(super) enum SourceTypeDeclaration {
    Registered { module: Shared<ModuleInfo>, item: usize },
    Lexical { module: Shared<verum_ast::Module>, item: usize },
    Owned(Shared<verum_ast::TypeDecl>),
}

impl SourceTypeDeclaration {
    /// Fast pointer-identity check before falling back to structural AST equality.
    /// Sound because `Registered` and `Lexical` retain their immutable owner.
    #[inline]
    pub(super) fn matches(&self, declaration: &verum_ast::TypeDecl) -> bool {
        std::ptr::eq(&**self, declaration) || &**self == declaration
    }
}

pub(super) trait SourceTypeDeclarationRef {
    fn as_type_decl(&self) -> &verum_ast::TypeDecl;
    fn to_source_declaration(&self) -> SourceTypeDeclaration;
}

impl SourceTypeDeclarationRef for SourceTypeDeclaration {
    #[inline]
    fn as_type_decl(&self) -> &verum_ast::TypeDecl {
        self
    }

    #[inline]
    fn to_source_declaration(&self) -> SourceTypeDeclaration {
        self.clone()
    }
}

impl SourceTypeDeclarationRef for verum_ast::TypeDecl {
    #[inline]
    fn as_type_decl(&self) -> &verum_ast::TypeDecl {
        self
    }

    #[inline]
    fn to_source_declaration(&self) -> SourceTypeDeclaration {
        SourceTypeDeclaration::Owned(Shared::new(self.clone()))
    }
}

impl std::ops::Deref for SourceTypeDeclaration {
    type Target = verum_ast::TypeDecl;

    fn deref(&self) -> &Self::Target {
        let (items, index) = match self {
            Self::Registered { module, item } => (&module.ast.items, *item),
            Self::Lexical { module, item } => (&module.items, *item),
            Self::Owned(declaration) => return declaration,
        };
        let verum_ast::ItemKind::Type(declaration) = &items[index].kind else {
            unreachable!("declaration locations select a type in an immutable snapshot")
        };
        declaration
    }
}

/// A named source mount owns its local binding even when its target cannot be
/// resolved. Renaming replaces the original spelling; a glob does not itself
/// declare every possible name.
fn source_mount_binds_name(tree: &verum_ast::decl::MountTree, name: &str) -> bool {
    use verum_ast::decl::MountTreeKind;
    use verum_ast::ty::PathSegment;

    if let Some(alias) = &tree.alias {
        return alias.name.as_str() == name;
    }
    match &tree.kind {
        MountTreeKind::Path(path) => matches!(
            path.segments.last(),
            Some(PathSegment::Name(identifier)) if identifier.name.as_str() == name
        ),
        MountTreeKind::Nested { trees, .. } => {
            trees.iter().any(|tree| source_mount_binds_name(tree, name))
        }
        MountTreeKind::Glob(_) | MountTreeKind::File { .. } => false,
    }
}

#[derive(Clone, Copy)]
pub(super) enum MountTargetKind {
    Named,
    Glob,
}

/// Visit explicitly named targets and the glob surfaces that could export a spelling.
pub(super) fn source_mount_targets(
    mount: &verum_ast::MountDecl,
    owner: &ModulePath,
    name: &str,
    visit: impl FnMut(ModulePath, MountTargetKind),
) {
    source_mount_targets_with_owner(mount, || owner, name, visit)
}

/// A lexical lookup may examine many mounts without ever resolving a path.
pub(super) fn source_mount_targets_with_owner<'a>(
    mount: &verum_ast::MountDecl,
    owner: impl Fn() -> &'a ModulePath,
    name: &str,
    mut visit: impl FnMut(ModulePath, MountTargetKind),
) {
    use verum_ast::{decl::MountTreeKind, ty::PathSegment};
    use verum_modules::{
        imports::path_to_module_path_resolved,
        mount_paths::{mount_paths, MountPathKind},
    };
    let root_alias = match &mount.tree.kind {
        MountTreeKind::Path(_) => mount.alias.as_ref(),
        _ => None,
    };
    let leaves = mount_paths(&mount.tree).filter_leaves(|leaf, kind, alias| {
        if kind == MountPathKind::Glob {
            return true;
        }
        // A grouped self leaf selects a module, never an individual type or callable.
        matches!(leaf.segments.last(), Some(PathSegment::Name(original))
            if alias.or(root_alias).unwrap_or(original).name == name)
    });
    for leaf in leaves {
        let kind = match leaf.kind {
            MountPathKind::Named => MountTargetKind::Named,
            MountPathKind::Glob => MountTargetKind::Glob,
        };
        visit(path_to_module_path_resolved(&leaf.path, owner()), kind);
    }
}

impl TypeChecker {
    /// A direct sum import normally publishes a structural Type::Variant.
    /// Retain its declaring key before the lexical type loses that identity.
    pub(super) fn note_mounted_type(
        &mut self,
        local: &str,
        key: &Text,
        source: &SourceTypeDeclaration,
    ) {
        let scope = (self.current_module_path.clone(), Text::from(local));
        self.source_type_registration.mounted_types.entry(scope)
            .and_modify(|binding| {
                if let Some((previous, decl)) = binding
                    && (previous != key || !decl.matches(source))
                {
                    *binding = None;
                }
            })
            .or_insert_with(|| Some((key.clone(), source.clone())));
    }

    /// Snapshot only completed declarations actually visible at this entry.
    /// Registration also visits dependency declarations in their own scopes,
    /// so the entry AST, not the checker's accumulated names, owns shadowing.
    pub fn mounted_proof_types(
        &self,
        entry: &verum_ast::Module,
    ) -> verum_common::Map<Text, (Shared<ModuleInfo>, usize)> {
        use verum_ast::{ItemKind, TypeDeclBody, Visibility};
        let mut bindings = verum_common::Map::new();
        if !entry.items.iter().any(|item| {
            matches!(item.kind, ItemKind::Theorem(_) | ItemKind::Lemma(_) | ItemKind::Corollary(_))
                && self.cfg_evaluator.should_include_item(item)
        }) {
            return bindings;
        }
        for ((owner, local), binding) in &self.source_type_registration.mounted_types {
            if owner != &self.current_module_path
                || !self.explicit_imports.contains(local.as_str())
                || self.single_import_source(local).is_none()
                || self.local_source_type_declaration_index(entry, local.as_str()).is_some()
            {
                continue;
            }
            let Some((key, SourceTypeDeclaration::Registered { module, item })) = binding else {
                continue;
            };
            let ItemKind::Type(decl) = &module.ast.items[*item].kind else { continue };
            if module.file_id == entry.file_id
                || !self.source_type_registration.completed_source(key)
                    .is_some_and(|accepted| accepted.matches(decl))
                || !matches!(decl.body, TypeDeclBody::Record(_) | TypeDeclBody::Variant(_))
            {
                continue;
            }
            if matches!(decl.body, TypeDeclBody::Variant(_))
                && (decl.visibility != Visibility::Public
                    // A single name in a sum-shaped AST can elaborate to an alias.
                    || !matches!(self.resolved_type(key.as_str()), Some(Type::Variant(_)))
                    || module.ast.items.iter().enumerate().any(|(index, other)| {
                        index != *item && self.cfg_evaluator.should_include_item(other)
                            && matches!(&other.kind, ItemKind::Type(td) if td.name.name == decl.name.name)
                    }))
            {
                continue;
            }
            bindings.insert(local.clone(), (module.clone(), *item));
        }
        bindings
    }

    /// Bind refinement names in the file that declared the type, using the
    /// same declaration inventory and import resolver as module loading. This
    /// establishes name availability only; it does not prove the predicate.
    pub(super) fn refinement_source_bindings(&self, owner: &Text) -> Option<Set<Text>> {
        use verum_modules::{ImportResolver, exports::{extract_exports_with_policy, ExportVisibilityPolicy}};
        let mut registry = self.module_registry.read().clone();
        // Inline bodies have the same lexical authority as file modules. Give
        // the existing resolver a snapshot entry instead of borrowing the
        // parent's imports or the consumer's flat bindings.
        if let Some(inline) = self.inline_modules.get(owner)
            && let Some(items) = &inline.items
        {
            let id = registry.allocate_id();
            let ast = verum_ast::Module::new(items.clone(), inline.span.file_id, inline.span);
            registry.register(ModuleInfo::new(
                id, ModulePath::from_str(owner), ast, inline.span.file_id, Text::new(),
            ));
        }
        let module = self.get_module_with_path_aliases(owner.as_str(), &registry)?;
        if module.ast.items.is_empty() {
            return None;
        }
        // WholeSurface is local to this lexical inventory: private declarations
        // are visible to their own predicates, but are not exported to callers.
        let Ok(local) = extract_exports_with_policy(
            &module.ast, module.id, &module.path, ExportVisibilityPolicy::WholeSurface,
        ) else { return Some(Set::new()); };
        let mut names: Set<Text> = local.all_exports()
            .filter(|(_, item)| !item.is_reexport())
            .map(|(name, _)| name.clone()).collect();
        let has_mounts = module
            .ast
            .items
            .iter()
            .any(|item| matches!(item.kind, verum_ast::ItemKind::Mount(_)));
        if has_mounts {
            let mut resolver = ImportResolver::new();
            for item in &module.ast.items {
                if let verum_ast::ItemKind::Mount(mount) = &item.kind
                    && let Ok(import) = resolver.resolve_import_in_registry(mount, module.id, &registry)
                {
                    names.extend(import.items.iter().map(|item| item.name.clone()));
                }
            }
        }
        Some(names)
    }

    /// Local declaration authority is independent of whether an importer may
    /// name the type. A public function may return a privately declared type.
    pub(super) fn local_source_type_declaration<'a>(
        &self,
        ast: &'a verum_ast::Module,
        name: &str,
    ) -> Option<&'a verum_ast::TypeDecl> {
        let index = self.local_source_type_declaration_index(ast, name)?;
        let verum_ast::ItemKind::Type(declaration) = &ast.items[index].kind else {
            unreachable!("type declaration index")
        };
        Some(declaration)
    }

    pub(super) fn local_source_type_declaration_index(
        &self, ast: &verum_ast::Module, name: &str,
    ) -> Option<usize> {
        self.source_type_item_index(&ast.items, name, true)
    }

    pub(super) fn source_type_item_index(
        &self, items: &[verum_ast::Item], name: &str, allow_private: bool,
    ) -> Option<usize> {
        items.iter().position(|item| {
            matches!(&item.kind, verum_ast::ItemKind::Type(declaration)
                if declaration.name.name.as_str() == name
                    && (allow_private || declaration.visibility == verum_ast::Visibility::Public))
                && self.cfg_evaluator.should_include_item(item)
        })
    }

    pub(super) fn source_type_item_index_in_module(
        &self, module: &ModuleInfo, name: &str, allow_private: bool,
    ) -> Option<usize> {
        if let Some(index) = module.item_index() {
            for &idx in index.type_item_indices(name) {
                let item = &module.ast.items[idx];
                if matches!(&item.kind, verum_ast::ItemKind::Type(declaration)
                    if declaration.name.name.as_str() == name
                        && (allow_private || declaration.visibility == verum_ast::Visibility::Public))
                    && self.cfg_evaluator.should_include_item(item)
                {
                    return Some(idx);
                }
            }
            return None;
        }
        self.source_type_item_index(&module.ast.items, name, allow_private)
    }

    fn module_binds_type_name(&self, module: &ModuleInfo, name: &str) -> bool {
        if let Some(index) = module.item_index() {
            return index.named_mount_indices(name).iter().any(|&idx| {
                let item = &module.ast.items[idx];
                matches!(&item.kind, verum_ast::ItemKind::Mount(mount)
                    if self.cfg_evaluator.should_include_item(item)
                        && (mount.alias.as_ref().is_some_and(|alias| alias.name.as_str() == name)
                            || source_mount_binds_name(&mount.tree, name)))
            });
        }
        self.source_items_bind_type_name(&module.ast.items, name)
    }

    /// Inspect the defining syntax in the active declaration frame, inline module,
    /// or registered file. A newer buffer owns even an empty set of imports.
    pub(super) fn with_declaring_source_items<R>(
        &self,
        owner: &str,
        inspect: impl FnOnce(&[verum_ast::Item]) -> R,
    ) -> Option<R> {
        if let Some((_, module)) = self.source_type_registration.local_declarations.iter().rev()
            .find(|(path, _)| path.as_str() == owner)
        {
            return Some(inspect(&module.items));
        }
        if let Some(items) = self.inline_modules.get(&Text::from(owner))
            .and_then(|module| module.items.as_ref())
        {
            return Some(inspect(items));
        }
        let file = self.registered_module_with_path_aliases(owner)?;
        Some(inspect(&file.ast.items))
    }

    /// A signature from a different source module resolves nominal declarations
    /// and private mounts through its defining file, in the caller's registry.
    pub fn with_source_signature_scope<T>(
        &mut self,
        owner: &str,
        operation: impl FnOnce(&mut Self) -> T,
    ) -> T {
        // A single nullary variant can also spell an alias. Its defining
        // module supplies the type names visible for that decision.
        let aliases = self.with_declaring_source_items(owner, Self::compute_alias_scope);
        let previous_owner = std::mem::replace(&mut self.current_module_path, owner.into());
        let previous_scope = std::mem::replace(&mut self.resolving_source_signature, true);
        let previous_aliases = std::mem::replace(&mut self.alias_scope, aliases);
        let result = operation(self);
        self.alias_scope = previous_aliases;
        self.resolving_source_signature = previous_scope;
        self.current_module_path = previous_owner;
        result
    }

    /// A declaration's integer arguments and array lengths use constants from
    /// its source file. Inline declarations retain the file's lexical parents.
    pub(super) fn checked_integer_in_scope(&self, expr: &verum_ast::Expr) -> crate::const_eval::Result<i64> {
        let owner = self.current_module_path.as_str();
        if !self.resolving_source_signature {
            return self.const_eval.eval_array_count_in_source(
                expr, owner, true, &self.ctx.env.unavailable_constant_names(),
            );
        }
        crate::const_eval::ConstEvaluator::eval_array_count_in_declaration(expr, owner, || {
            let from_items = |items: &[verum_ast::Item], file_owner: &str| {
                let mut constants = crate::const_eval::ConstEvaluator::new();
                constants.declare_count_file_selected(items, file_owner, &self.cfg_evaluator);
                constants
            };
            let mut path = Some(owner);
            while let Some(candidate) = path {
                if let Some((_, file)) = self.source_type_registration.local_declarations.iter().rev()
                    .find(|(name, file)| name.as_str() == candidate && file.file_id == expr.span.file_id)
                {
                    return Some(from_items(&file.items, candidate));
                }
                let registered = self.registered_module_with_path_aliases(candidate);
                if let Some(file) = registered
                    && file.ast.file_id == expr.span.file_id && !file.ast.items.is_empty()
                {
                    return Some(from_items(&file.ast.items, candidate));
                }
                path = candidate.rsplit_once('.').map(|(parent, _)| parent);
            }
            // Standalone inline modules can be prepared without a registry.
            let inline = self.inline_modules.get(&self.current_module_path)
                .filter(|module| module.span.file_id == expr.span.file_id)
                .and_then(|module| module.items.as_deref())
                .map(|items| from_items(items, owner));
            if inline.is_some() {
                return inline;
            }
            // An archived declaration's source is not shipped; its module
            // constants were checked by the producer in the same owner chain.
            let metadata = self.core_metadata.as_ref()?;
            let mut constants = crate::const_eval::ConstEvaluator::new();
            let mut any = false;
            let mut ancestor = Some(owner);
            while let Some(candidate) = ancestor {
                let prefix = format!("{candidate}.");
                for (key, value) in metadata.count_constants().range(Text::from(prefix.as_str())..) {
                    let Some(name) = key.as_str().strip_prefix(prefix.as_str()) else { break };
                    if name.contains('.') { continue; }
                    constants.declare_count_value(candidate, name, *value);
                    any = true;
                }
                ancestor = candidate.rsplit_once('.').map(|(parent, _)| parent);
            }
            any.then_some(constants)
        })
    }

    /// Elaborate source-library declarations under their owning module. Only
    /// names visible from this consumer may also enter its lexical type scope.
    pub fn prepare_source_library_types(
        &mut self,
        modules: &[(Text, std::sync::Arc<verum_ast::Module>)],
    ) {
        let consumer = self.current_module_path.clone();
        let previous_aliases = self.alias_scope.take();
        let mut declarations = List::new();
        for (owner, module) in modules {
            self.set_current_module_path(owner.clone());
            let mut items = List::new();
            for item in &module.items {
                let verum_ast::ItemKind::Type(declaration) = &item.kind else {
                    continue;
                };
                if !self.cfg_evaluator.should_include_item(item) {
                    continue;
                }
                let visible = declaration.visibility.resolve_declared_scope(owner).is_ok_and(|scope| {
                    scope.visible_from(owner.as_str().split('.'), consumer.as_str().split('.'))
                });
                if visible {
                    self.register_type_name_only(declaration);
                }
                items.push((declaration, visible));
            }
            declarations.push((owner, module, items));
        }
        let mut resolving = List::new();
        for (owner, module, items) in declarations {
            self.set_current_module_path(owner.clone());
            self.set_alias_scope_from_items(&module.items);
            for (declaration, visible) in items {
                let result = if visible {
                    self.resolve_type_definition(declaration, &mut resolving)
                } else {
                    self.load_source_type_declaration_with_parameter_key(declaration, owner, declaration.span)
                        .map(|_| ())
                };
                if let Err(error) = result {
                    tracing::debug!("Source type preparation for {}.{}: {error}", owner, declaration.name.name);
                }
            }
        }
        self.alias_scope = previous_aliases;
        self.set_current_module_path(consumer);
    }

    /// An imported signature belongs to the declaring file, including its
    /// private mounts. Re-export targets still need their own public authority.
    pub(super) fn resolve_declaring_source_type(&mut self, name: &str, span: Span) -> Result<Type> {
        self.resolve_declaring_source_type_with_parameter_key(name, span)
            .map(|(ty, _)| ty)
    }

    pub(super) fn resolve_declaring_source_type_with_parameter_key(
        &mut self,
        name: &str,
        span: Span,
    ) -> Result<(Type, Option<Text>)> {
        if let Some((declaration, owner)) = self.declaring_source_type_declaration(name) {
            return self
                .load_source_type_declaration_with_parameter_key(&declaration, &owner, span)
                .map(|(ty, key)| (ty, Some(key)));
        }

        if let Some(ty @ (Type::Var(_) | Type::TypeConstructor { .. })) = self.ctx.lookup_type(name) {
            return Ok((ty.clone(), None));
        }
        // A lexical declaration in the signature's own file takes precedence.
        // A flat archive index is not the declaration's import environment.
        let local_owner = self.core_metadata.as_ref().and_then(|metadata| {
            let key: Text = format!("{}.{name}", self.current_module_path).into();
            Self::metadata_type_with_declaring_key(metadata, &key)
                .map(|_| self.current_module_path.clone())
        });
        if let Some(owner) = local_owner
            && let Some((ty, key)) = self.ensure_mounted_type_loaded_with_parameter_key(name, owner.as_str())
        {
            return Ok((ty, Some(key)));
        }
        let (head, tail) = name.split_once('.').unwrap_or((name, ""));
        if !tail.is_empty() && self.with_declaring_source_items(&self.current_module_path, |items| {
            items.iter().any(|item| matches!(&item.kind,
                verum_ast::ItemKind::Module(module) if module.name.as_str() == head
                    && self.cfg_evaluator.should_include_item(item)))
        }) == Some(true) {
            let qualified = verum_common::qualified_name::qualify_module_name(&self.current_module_path, name);
            return self.resolve_qualified_source_type_with_parameter_key(&qualified, span)?
                .map(|(ty, key)| (ty, Some(key)))
                .ok_or(TypeError::TypeNotFound { name: qualified, span });
        }
        if let Some(path) = self.source_namespace_type_path(name, span)? {
            // A namespace selected by this file owns the whole suffix. A
            // missing member must not bind a homonym in the caller.
            return self.resolve_qualified_source_type_with_parameter_key(&path, span)?
                .map(|(ty, key)| (ty, Some(key)))
                .ok_or(TypeError::TypeNotFound { name: path, span });
        }
        if let Some((ty, key)) = self.source_mounted_archive_type(head, tail, span)? {
            return Ok((ty, Some(key)));
        }
        let binding = self.core_metadata.as_ref().and_then(|metadata|
            metadata.get_declaration_type_bindings(self.current_module_path.as_str())
                .and_then(|bindings| bindings.get(&Text::from(head))).cloned());
        if let Some(binding) = binding {
            // Retain an ambiguous or unresolved lexical binding as a refusal.
            // It must not fall through to a different declaration of `name`.
            if let Some(path) = binding {
                let path = if tail.is_empty() { path } else { format!("{path}.{tail}").into() };
                if let Some((ty, key)) = self.load_declaring_archive_type(&path, span)? {
                    return Ok((ty, Some(key)));
                }
            }
        } else {
            if name.contains('.')
                && let Some((ty, key)) = self.resolve_qualified_source_type_with_parameter_key(&Text::from(name), span)?
            {
                return Ok((ty, Some(key)));
            }
            if let Some((ty, key)) = self.load_declaring_archive_type(name, span)? {
                return Ok((ty, Some(key)));
            }
            // Ambient language declarations are the last scope. An explicit
            // source mount or retained binding owns its name even on refusal.
            if let Some(ty) = self.ctx.builtin_type_definition(name) {
                return Ok((ty.clone(), None));
            }
        }
        Err(TypeError::TypeNotFound {
            name: name.into(),
            span,
        })
    }

    pub(super) fn check_archived_type_visibility(
        &self,
        descriptor: &crate::core_metadata::TypeDescriptor,
        owner: &Text,
        name: &Text,
        span: Span,
    ) -> Result<()> {
        self.check_declared_member_visibility(owner, name, &Some(descriptor.declared_visibility()), span, || {
            self.registered_type_declaration(owner, name).map(|(_, declaration)| declaration.name.span)
        })
    }

    /// A retained namespace binding selects a declaration; it does not widen
    /// that declaration's visibility. Its own source may still name private types.
    pub(super) fn load_declaring_archive_type(
        &mut self, path: &str, span: Span,
    ) -> Result<Option<(Type, Text)>> {
        let Some((owner, name)) = path.rsplit_once('.') else { return Ok(None) };
        let (declared_name, declared_owner) = self.reexport_source_module_for(owner, name)
            .unwrap_or_else(|| (name.into(), owner.into()));
        let key: Text = format!("{declared_owner}.{declared_name}").into();
        if let Some(descriptor) = self.core_metadata.as_ref()
            .and_then(|metadata| Self::metadata_type_with_declaring_key(metadata, &key))
        {
            self.check_archived_type_visibility(descriptor, &declared_owner, &declared_name, span)?;
        }
        Ok(self.ensure_mounted_type_loaded_with_parameter_key(name, owner))
    }

    /// A source module may privately mount an archive-only declaration in a public signature.
    fn visit_declaring_type_mounts(
        &self,
        name: &str,
        mut visit: impl FnMut(ModulePath, MountTargetKind, bool),
    ) {
        let owner = ModulePath::from_str(self.current_module_path.as_str());
        self.with_declaring_source_items(&self.current_module_path, |items| {
            for item in items {
                if let verum_ast::ItemKind::Mount(mount) = &item.kind
                    && self.cfg_evaluator.should_include_item(item)
                {
                    source_mount_targets(mount, &owner, name, |path, kind| {
                        visit(path, kind, mount.span.is_empty());
                    });
                }
            }
        });
    }

    /// A named mount identifies a declaration even when the archive has not
    /// loaded a type template for that name. Keep aliases and re-exports tied
    /// to the item selected by the mount in this source file.
    pub(super) fn archive_type_key_in_scope(&self, name: &str) -> Option<Text> {
        let mut targets = Set::new();
        self.visit_declaring_type_mounts(name, |path, kind, _| {
            if matches!(kind, MountTargetKind::Named) { targets.insert(path); }
        });
        let mut targets = targets.into_iter();
        let Some(target) = targets.next() else {
            return self.lookup_type_mount_scoped_with_key(name, "").map(|(_, key)| key);
        };
        if targets.next().is_some() { return None; }
        let path = target.to_string();
        let (module, leaf) = path.rsplit_once('.')?;
        let (declared, owner) = self.reexport_source_module_for(module, leaf)
            .unwrap_or_else(|| (leaf.into(), module.into()));
        Some(format!("{owner}.{declared}").into())
    }

    /// Resolve a module mount in the declaring file. The graph builder and
    /// the type loader must agree about the same source owner, even when no
    /// archive exists or the importer uses a different namespace alias.
    pub(super) fn source_namespace_type_path(
        &self,
        name: &str,
        span: Span,
    ) -> Result<Option<Text>> {
        let Some((head, tail)) = name.split_once('.') else { return Ok(None); };
        let mut targets = Set::new();
        self.visit_declaring_type_mounts(head, |path, kind, _| {
            if matches!(kind, MountTargetKind::Named) {
                targets.insert(path);
            }
        });
        let mut targets = targets.into_iter();
        let Some(path) = targets.next() else { return Ok(None); };
        if targets.next().is_some() {
            return Err(TypeError::TypeNotFound { name: name.into(), span });
        }
        let registry = self.module_registry.read();
        let Some(module) = self.get_module_with_path_aliases(&path.to_string(), &registry) else {
            return Ok(None);
        };
        if module.ast.items.is_empty() {
            return Ok(None);
        }
        Ok(Some(format!("{}.{tail}", module.path).into()))
    }

    fn source_mounted_archive_type(
        &mut self,
        head: &str,
        tail: &str,
        span: Span,
    ) -> Result<Option<(Type, Text)>> {
        let Some(metadata) = self.core_metadata.as_ref() else {
            return Ok(None);
        };
        let mut targets = Set::new();
        let mut explicit_globs = Vec::new();
        let mut implicit_globs = Vec::new();
        self.visit_declaring_type_mounts(head, |path, kind, implicit| match kind {
            MountTargetKind::Named => {
                targets.insert(path);
            }
            MountTargetKind::Glob if tail.is_empty() => {
                let module = path.to_string();
                let (leaf, declared_owner) = self
                    .reexport_source_module_for(&module, head)
                    .unwrap_or_else(|| (head.into(), module.into()));
                let key: Text = format!("{declared_owner}.{leaf}").into();
                if Self::metadata_type_with_declaring_key(metadata, &key)
                    .is_some_and(|descriptor| self.check_archived_type_visibility(descriptor, &declared_owner, &leaf, span).is_ok())
                {
                    // The language injector prepends a synthetic prelude mount.
                    // User-written mounts have priority, independent of source order.
                    let globs = if implicit {
                        &mut implicit_globs
                    } else {
                        &mut explicit_globs
                    };
                    globs.push((leaf, declared_owner, path));
                }
            }
            MountTargetKind::Glob => {}
        });
        let mut paths = targets.into_iter();
        let Some(path) = paths.next() else {
            let globs = if explicit_globs.is_empty() {
                implicit_globs
            } else {
                explicit_globs
            };
            let Some((leaf, declared_owner, _)) = globs.first() else {
                return Ok(None);
            };
            if globs.iter().any(|(name, owner, _)| name != leaf || owner != declared_owner) {
                return Err(TypeError::TypeNotFound { name: head.into(), span });
            }
            // A live declaration or an explicit re-export controls its own spelling,
            // including visibility. Stale archive metadata cannot override that route.
            for (_, _, surface) in &globs {
                let qualified: Text = format!("{surface}.{head}").into();
                let source_claims_name = {
                    let registry = self.module_registry.read();
                    self.get_module_with_path_aliases(&surface.to_string(), &registry)
                        .is_some_and(|module| module.ast.items.iter().any(|item| match &item.kind {
                            verum_ast::ItemKind::Type(decl) => decl.name.name == head,
                            verum_ast::ItemKind::Mount(mount) => source_mount_binds_name(&mount.tree, head),
                            _ => false,
                        }))
                };
                if source_claims_name
                    && let Some(resolved) = self.resolve_qualified_source_type_with_parameter_key(&qualified, span)?
                {
                    return Ok(Some(resolved));
                }
            }
            let key: Text = format!("{declared_owner}.{leaf}").into();
            if let Some(resolved) = self.resolve_qualified_source_type_with_parameter_key(&key, span)? {
                return Ok(Some(resolved));
            }
            return self.load_mounted_type_checked(leaf, declared_owner, true, span)?
                .map(Some)
                .ok_or(TypeError::TypeNotFound { name: head.into(), span });
        };
        if paths.next().is_some() {
            return Err(TypeError::TypeNotFound {
                name: head.into(),
                span,
            });
        }
        let path: Text = if tail.is_empty() {
            path.to_string()
        } else {
            format!("{path}.{tail}")
        }
        .into();
        let Some((module, leaf)) = path.rsplit_once('.') else {
            return Err(TypeError::TypeNotFound { name: path, span });
        };
        let (declared, owner) = self
            .reexport_source_module_for(module, leaf)
            .unwrap_or_else(|| (leaf.into(), module.into()));
        let key: Text = format!("{owner}.{declared}").into();
        let descriptor = Self::metadata_type_with_declaring_key(metadata, &key)
            .ok_or_else(|| TypeError::TypeNotFound { name: path.clone(), span })?;
        self.check_archived_type_visibility(descriptor, &owner, &declared, span)?;
        if let Some(resolved) =
            self.resolve_qualified_source_type_with_parameter_key(&path, span)?
        {
            return Ok(Some(resolved));
        }
        self.load_mounted_type_checked(leaf, module, true, span)?
            .map(Some)
            .ok_or(TypeError::TypeNotFound { name: path, span })
    }

    /// Resolve a lexical source name through its declaration and explicit
    /// mounts, retaining renamed declarations without inspecting the type body.
    pub(super) fn declaring_source_type_declaration(
        &self,
        name: &str,
    ) -> Option<(SourceTypeDeclaration, Text)> {
        let registry = self.module_registry.read();
        let can_cache = !registry.has_observations()
            && !self.inline_modules.contains_key(&self.current_module_path);
        let registry_gen = if can_cache {
            let generation = registry.generation();
            let mut cache = self.source_type_registration.declaring_type_cache.borrow_mut();
            if !cache.matches_state(generation, &self.source_type_registration.local_declarations) {
                cache.reset(generation, &self.source_type_registration.local_declarations);
            } else if let Some(cached) = cache.get(&self.current_module_path, name) {
                return cached.clone();
            }
            Some(generation)
        } else {
            None
        };
        let (result, cacheable) = self.declaring_source_type_declaration_uncached(name, &registry);
        if let Some(generation) = registry_gen
            && cacheable
        {
            let mut cache = self.source_type_registration.declaring_type_cache.borrow_mut();
            if cache.matches_state(generation, &self.source_type_registration.local_declarations) {
                cache.insert(self.current_module_path.clone(), Text::from(name), result.clone());
            }
        }
        result
    }

    fn declaring_source_type_declaration_uncached(
        &self,
        name: &str,
        registry: &verum_modules::ModuleRegistry,
    ) -> (Option<(SourceTypeDeclaration, Text)>, bool) {
        if let Some((owner, module)) = self.source_type_registration.local_declarations.iter().rev()
            .find(|(owner, _)| owner == &self.current_module_path)
        {
            if let Some(item) = self.local_source_type_declaration_index(module, name) {
                return (Some((SourceTypeDeclaration::Lexical { module: module.clone(), item }, owner.clone())), true);
            }
            if let Some(selected) = self.find_type_declaration_with_source_module_inner(
                &module.items, name, owner, registry, &mut Set::new(), true, true,
            ) {
                return (Some(selected), true);
            }
            // The current buffer owns even an empty import set. A stale file
            // with this module name cannot reintroduce a removed mount.
            if self.source_items_bind_type_name(&module.items, name) { return (None, true); }
            let consumer = ModulePath::from_str(owner);
            let mut child = module;
            let mut child_owner = owner;
            for (outer, parent) in self.source_type_registration.local_declarations.iter().rev()
                .skip_while(|(key, _)| key != owner).skip(1)
            {
                let Some((parent_path, leaf)) = child_owner.rsplit_once('.') else { break; };
                if outer.as_str() != parent_path || parent.file_id != child.file_id
                    || !parent.items.iter().any(|entry| entry.span == child.span
                        && self.cfg_evaluator.should_include_item(entry)
                        && matches!(&entry.kind, verum_ast::ItemKind::Module(decl)
                            if decl.name.as_str() == leaf && decl.items.is_some()))
                {
                    break;
                }
                if let Some((declaration, found)) = self.find_type_declaration_with_source_module_inner(
                    &parent.items, name, outer, registry, &mut Set::new(), true, true,
                ) {
                    let allowed = declaration.visibility.resolve_declared_scope(found.as_str())
                        .is_ok_and(|scope| VisibilityChecker::new().is_visible(
                            scope, &ModulePath::from_str(found.as_str()), &consumer));
                    return (allowed.then_some((declaration, found)), true);
                }
                if self.source_items_bind_type_name(&parent.items, name) { return (None, true); }
                child = parent;
                child_owner = outer;
            }
            let Some(prelude) = self.source_type_registration.prelude.path(module, || SourceModule::Lexical(module.clone())) else {
                return (None, true);
            };
            let Some(prelude) = self.get_module_with_path_aliases(prelude, registry) else {
                return (None, true);
            };
            return (self.find_type_declaration_with_source_module_inner(
                &prelude.ast.items, name, &Text::from(prelude.path.to_string()),
                registry, &mut Set::new(), true, false,
            ), true);
        }
        let mut owner = self.current_module_path.clone();
        let consumer = ModulePath::from_str(&owner);
        let mut module = self.get_module_with_path_aliases(&owner, registry);
        // A direct checker may register only the containing file. Traverse the
        // actual inline bodies until reaching its registered lexical owner.
        while module.is_none() {
            let Some(inline) = self.inline_modules.get(&owner) else { break; };
            let Some(items) = inline.items.as_deref() else { return (None, false); };
            if let Some(selected) = self.find_type_declaration_with_source_module_inner(
                items, name, &owner, registry, &mut Set::new(), true, true,
            ) {
                return (Some(selected), false);
            }
            if self.source_items_bind_type_name(items, name) { return (None, false); }
            let Some((parent, leaf)) = owner.rsplit_once('.') else { return (None, false); };
            let declaring_parent = self.with_declaring_source_items(parent, |items| {
                items.iter().any(|item| {
                    matches!(&item.kind, verum_ast::ItemKind::Module(declaration)
                        if declaration.name.name == leaf && declaration.span == inline.span
                            && declaration.items.is_some())
                        && self.cfg_evaluator.should_include_item(item)
                })
            }).unwrap_or(false);
            if !declaring_parent { break; }
            owner = parent.into();
            module = self.get_module_with_path_aliases(&owner, registry);
        }
        let Some(mut scope) = module else {
            // With no registered enclosing file, only the original declaration
            // transaction may supply a nominal name.
            let key = self.declared_type_key(name);
            return (self.source_type_registration.declaration(&key)
                .map(|declaration| (SourceTypeDeclaration::Owned(Shared::new(declaration.clone())), self.current_module_path.clone())), false);
        };
        loop {
            if let Some((declaration, owner)) = self.find_type_declaration_with_source_module_inner(
                &scope.ast.items, name, &Text::from(scope.path.to_string()), registry, &mut Set::new(), true, true,
            ) {
                if scope.path == consumer || declaration.visibility.resolve_declared_scope(owner.as_str())
                    .is_ok_and(|visibility| VisibilityChecker::new().is_visible(
                        visibility, &ModulePath::from_str(owner.as_str()), &consumer,
                    ))
                {
                    return (Some((declaration, owner)), true);
                }
                return (None, true);
            }
            if self.module_binds_type_name(&scope, name) { return (None, true); }
            let Some(parent) = registry.inline_parent(&scope) else { break; };
            scope = parent;
        }
        let Some(prelude) = self.source_type_registration.prelude.path(&scope.ast, || SourceModule::Registered(scope.clone())) else {
            return (None, true);
        };
        let Some(prelude) = self.get_module_with_path_aliases(prelude, registry) else {
            return (None, true);
        };
        (self.find_type_declaration_with_source_module_inner(
            &prelude.ast.items, name, &Text::from(prelude.path.to_string()),
            registry, &mut Set::new(), true, false,
        ), true)
    }

    /// An unresolved explicit mount still shadows any enclosing declaration or prelude.
    fn source_items_bind_type_name(&self, items: &[verum_ast::Item], name: &str) -> bool {
        items.iter().any(|item| {
            matches!(&item.kind, verum_ast::ItemKind::Mount(mount)
                if self.cfg_evaluator.should_include_item(item)
                    && (mount.alias.as_ref().is_some_and(|alias| alias.name.as_str() == name)
                        || source_mount_binds_name(&mount.tree, name)))
        })
    }

    /// A qualified source name selects its declaration before any template
    /// cache or leaf fallback. Loading an unmounted declaration must retain
    /// the same parameter/default/refinement authority as an explicit mount.
    pub(super) fn resolve_qualified_source_type_with_parameter_key(
        &mut self,
        qualified: &Text,
        span: Span,
    ) -> Result<Option<(Type, Text)>> {
        let Some((_, type_name)) = qualified.rsplit_once('.') else { return Ok(None) };
        let Some((module_owner, source_declaration)) = self.qualified_source_declaration(qualified, span)? else {
            return Ok(None)
        };
        if let Some((declaration, owner)) = source_declaration {
            return self.load_source_type_declaration_with_parameter_key(&declaration, &owner, span)
                .map(Some);
        }

        // A source miss is not proof that the module has no archived type.
        // Require the descriptor's declaring identity, not an index spelling
        // or same-leaf entry, before loading its exact parameter registration.
        let key: Text = format!("{module_owner}.{type_name}").into();
        let descriptor = self.core_metadata.as_ref().and_then(|metadata| Self::metadata_type_with_declaring_key(metadata, &key))
            .ok_or_else(|| TypeError::TypeNotFound { name: qualified.clone(), span })?;
        self.check_archived_type_visibility(descriptor, &module_owner, &type_name.into(), span)?;
        self.ensure_mounted_type_loaded_with_parameter_key(type_name, module_owner.as_str())
            .map(Some)
            .ok_or_else(|| TypeError::TypeNotFound { name: qualified.clone(), span })
    }

    pub(super) fn qualified_source_declaration(
        &self, qualified: &Text, span: Span,
    ) -> Result<Option<(Text, Option<(SourceTypeDeclaration, Text)>)>> {
        let Some((module_name, type_name)) = qualified.rsplit_once('.') else { return Ok(None) };
        {
            let registry = self.module_registry.read();
            let Some(module) = self.get_module_with_path_aliases(module_name, &registry) else {
                let owner: Text = module_name.into();
                // A standalone checker can receive a complete buffer or individual
                // declarations. An active buffer supersedes earlier registrations.
                let declaration = if let Some((_, file)) = self.source_type_registration
                    .local_declarations.iter().rev().find(|(path, _)| path == &owner)
                {
                    self.local_source_type_declaration_index(file, type_name)
                        .map(|item| SourceTypeDeclaration::Lexical { module: file.clone(), item })
                } else {
                    let source = if owner == self.current_module_path {
                        self.source_type_registration.declaration(qualified)
                    } else {
                        self.source_type_registration.completed_declaration(qualified)
                    };
                    source.map(|source| SourceTypeDeclaration::Owned(Shared::new(source.clone())))
                };
                let Some(declaration) = declaration else { return Ok(None); };
                self.check_qualified_declaration_visibility(&declaration, &owner, span)?;
                return Ok(Some((owner.clone(), Some((declaration, owner)))));
            };
            // Archive-backed modules can be empty, or contain source consumers
            // of declarations supplied only by metadata. Source declarations
            // and re-exports remain authoritative when they exist.
            if module.ast.items.is_empty() {
                return Ok(None);
            }
            let owner: Text = module.path.to_string().into();
            let declaration = if let Some(item) = self.source_type_item_index_in_module(&module, type_name, true) {
                let declaration = SourceTypeDeclaration::Registered { module: module.clone(), item };
                self.check_qualified_declaration_visibility(&declaration, &owner, span)?;
                Some((declaration, owner.clone()))
            } else {
                // Reuse the exact re-export walker, with no parent-module
                // fallback. Only the declaring file may follow private mounts.
                self.find_type_declaration_with_source_module_inner(
                    &module.ast.items, type_name, &owner, &registry, &mut Set::new(),
                    true, owner == self.current_module_path,
                )
            };
            if declaration.is_none() && module.ast.items.iter().any(|item| {
                matches!(&item.kind, verum_ast::ItemKind::Mount(mount)
                    if self.cfg_evaluator.should_include_item(item)
                        && source_mount_binds_name(&mount.tree, type_name))
            }) {
                // Private, missing and cyclic source routes do not authorize
                // substituting an unrelated archived declaration of this name.
                return Err(TypeError::TypeNotFound { name: qualified.clone(), span });
            }
            Ok(Some((owner, declaration)))
        }
    }

    fn check_qualified_declaration_visibility(
        &self, declaration: &verum_ast::TypeDecl, owner: &Text, span: Span,
    ) -> Result<()> {
        let denied = |visibility| TypeError::VisibilityError {
            declaration_span: Some(declaration.name.span), name: declaration.name.name.clone(),
            visibility, module_path: owner.clone(), span,
        };
        let visibility = declaration.visibility.resolve_declared_scope(owner.as_str()).map_err(denied)?;
        if VisibilityChecker::new().is_visible(
            visibility.clone(), &ModulePath::from_str(owner),
            &ModulePath::from_str(&self.current_module_path),
        ) { Ok(()) } else { Err(denied(visibility.source_spelling().into())) }
    }

    pub(super) fn load_source_type_declaration_with_parameter_key(
        &mut self,
        declaration: &(impl SourceTypeDeclarationRef + ?Sized),
        owner: &Text,
        span: Span,
    ) -> Result<(Type, Text)> {
        let decl_ref = declaration.as_type_decl();
        let key = Self::source_type_declaration_key(owner, &decl_ref.name.name);
        if let Some(forward) = self.source_type_registration.forward_payloads.get(&key)
            && forward.matches(decl_ref)
            && !self.source_type_registration.staged_heads.contains_key(&key)
            && !self.source_type_registration.is_completed(&key)
        {
            return Ok((Type::Named { path: Self::text_to_path(&key), args: Default::default() }, key));
        }
        // A nominal entry may only be a placeholder left by failed source
        // elaboration. Completed loads, and recursive loads in this active
        // transaction, are the only authority for a cache hit.
        if let Some(matches) = self.source_type_registration.declaration_matches(&key, decl_ref)
        {
            if !matches {
                let message: Text = format!("conflicting source declarations while loading {key}").into();
                if self.source_type_registration.depth != 0 {
                    self.source_type_registration.failure = Some(message.clone());
                }
                return Err(TypeError::SourceRegistration { message, span });
            }
            let is_pending = self.source_type_registration.pending.contains_key(&key);
            if !is_pending {
                self.require_source_dependencies(&key, span)?;
            }
            let result = self
                .ctx
                .lookup_type(key.as_str())
                .cloned()
                .or_else(|| {
                    // A pending nominal declaration may still be elaborating its
                    // header bounds (e.g. `type ListSerializer<S: Serializer>`)
                    // when that protocol's method signatures reference this same
                    // nominal type (`Result<ListSerializer<Self>, Self.Error>`).
                    // Transparent aliases still never receive a forward nominal head.
                    (is_pending
                        && !matches!(decl_ref.body, verum_ast::TypeDeclBody::Alias(_))
                        && self.variant_decl_alias_target(decl_ref).is_none())
                    .then(|| Type::Named {
                        path: Self::text_to_path(&key),
                        args: Default::default(),
                    })
                })
                .map(|ty| (ty, key.clone()))
                .ok_or_else(|| TypeError::TypeNotFound { name: key, span });
            if self.source_type_registration.depth != 0 && let Err(error) = &result {
                self.source_type_registration.failure = Some(error.to_string().into());
            }
            return result;
        }
        self.with_source_type_registration(declaration, key.clone(), |checker| {
            checker.register_source_payloads(decl_ref, owner, &key, span)
        })
    }

    pub(super) fn register_source_declaration_in_scope(
        &mut self, declaration: &verum_ast::TypeDecl, owner: &Text, key: &Text, span: Span,
    ) -> Result<(Type, Text)> {
        // A return type load is not a mount of its local spelling. Retain
        // declaration metadata, restoring the consumer binding on both exits.
        let local_name = declaration.name.name.clone();
        let previous_type = self.ctx.type_defs.get(&local_name).cloned();
        let previous_alias = self.ctx.type_aliases.get(&local_name).cloned();
        let previous_unifier_alias = self.unifier.alias_binding(local_name.as_str());
        self.ctx.enter_scope();
        // A dependency supplies its representation. A private sum's short case
        // spellings belong only to a lexical preparation of the declaring module.
        let registration = self.with_source_signature_scope(owner, |checker| {
            checker.register_source_declaration(declaration, declaration.visibility.is_public())
        });
        self.ctx.exit_scope();
        match previous_type {
            Some(ty) => { self.ctx.type_defs.insert(local_name.clone(), ty); }
            None => { self.ctx.type_defs.remove(&local_name); }
        }
        match previous_alias {
            Some(ty) => { self.ctx.type_aliases.insert(local_name.clone(), ty); }
            None => { self.ctx.type_aliases.remove(&local_name); }
        }
        self.unifier.restore_alias_binding(local_name, previous_unifier_alias);
        registration.and_then(|()| {
            self.ctx.lookup_type(key.as_str()).cloned()
                .map(|ty| (ty, key.clone()))
                .ok_or_else(|| TypeError::TypeNotFound { name: key.clone(), span })
        })
    }

    /// Resolve only a nominal key whose exact source module declares the type.
    /// An umbrella spelling, unknown owner, or same-leaf sibling is not proof.
    pub(super) fn source_receiver_declaration(
        &self,
        receiver: &Type,
    ) -> Option<(Shared<ModuleInfo>, SourceTypeDeclaration)> {
        let key = self.get_type_name(receiver)?;
        let (owner, name) = key.rsplit_once('.')?;
        self.registered_type_declaration(owner, name)
    }

    pub(super) fn registered_type_declaration(
        &self, owner: &str, name: &str,
    ) -> Option<(Shared<ModuleInfo>, SourceTypeDeclaration)> {
        let registry = self.module_registry.read();
        let module = self.get_module_with_path_aliases(owner, &registry)?;
        if module.path.to_string() != owner {
            return None;
        }
        let item = self.source_type_item_index_in_module(&module, name, true)?;
        let declaration = SourceTypeDeclaration::Registered { module: module.clone(), item };
        Some((module, declaration))
    }

    /// Load the required protocol from the receiver's declaration sources
    /// before asking the immutable proof engine for evidence. An
    /// in-progress module import is not evidence, and unrelated implementations
    /// must not be checked first merely because they appear earlier in source.
    pub(super) fn load_source_bound_implementations(
        &mut self,
        receiver: &Type,
        bound: &crate::protocol::ProtocolBound,
        assumptions: &[crate::protocol::WhereClause],
        callables: &verum_common::Map<crate::ty::TypeVar, Type>,
        span: Span,
    ) -> Result<()> {
        use verum_common::well_known_types::{WellKnownType, type_names};

        let protocol = self.path_to_string(&bound.protocol);
        let mut owners = Vec::new();
        let mut external_nominal = None;
        let (key_name, names) = if let Some((module, declaration)) =
            self.source_receiver_declaration(receiver)
        {
            let name = declaration.name.name.clone();
            let owner = module.path.to_string();
            let key = Self::source_type_declaration_key(&owner, &name);
            if let Some((protocol_owner, _)) = protocol.rsplit_once('.')
                && protocol_owner != owner
                && let Some(provider) = self.module_registry.read().get_by_path(protocol_owner)
            {
                external_nominal = Some((provider, owner, name.clone()));
            }
            owners.push(module);
            (key, vec![name])
        } else if let Some(name) = self.protocol_checker.read().builtin_source_receiver_name(receiver)
        {
            // A language scalar has no nominal TypeDecl to mount. Only source
            // declarations can supply implementations, including those in the
            // protocol owner, the scalar library and the value's own module.
            let scalar_module = WellKnownType::Int.canonical_archive_modules().first().copied();
            let protocol_module = protocol.rsplit_once('.').map(|(owner, _)| owner);
            let value_module = WellKnownType::from_name(&name)
                .and_then(|kind| kind.canonical_archive_modules().first().copied());
            let registry = self.module_registry.read();
            for owner in [protocol_module, scalar_module, value_module].into_iter().flatten() {
                if let Some(module) = registry.get_by_path(owner)
                    && module.path.to_string() == owner
                    && !owners.iter().any(|prior| prior.id == module.id)
                {
                    owners.push(module);
                }
            }
            let spellings = type_names::primitive_identity_spellings(&name);
            let names = if spellings.is_empty() {
                vec![name.clone()]
            } else {
                spellings.iter().map(|spelling| Text::from(*spelling)).collect()
            };
            (name, names)
        } else {
            return Ok(());
        };
        if owners.is_empty() {
            return Ok(());
        }
        let key = (key_name, protocol.clone());
        if !self.source_type_registration.active_impl_bounds.insert(key.clone()) {
            // An active declaration is not evidence. A previously published
            // implementation or an explicit caller assumption may still prove
            // this exact instantiated goal independently of that declaration.
            return self.protocol_checker.read()
                .check_universal_bounds_in(receiver, std::slice::from_ref(bound),
                    self.source_type_registration.proof_environment(assumptions, callables))
                .map_err(|error| TypeError::OtherWithCodeSpanned {
                    code: "E405".into(),
                    msg: format!("recursive source implementation obligation has no independent evidence: {error}").into(),
                    span,
                });
        }
        // The selected declaration owns its binders. The suspended caller's
        // same-named parameters and projection assumptions cannot capture them.
        let frames = std::mem::take(&mut self.decl_param_frames);
        let assumptions = std::mem::take(
            &mut self.source_type_registration.projection_assumptions,
        );
        let callables = std::mem::take(&mut self.source_type_registration.callable_assumptions);
        let equalities = std::mem::take(&mut self.source_type_registration.type_equalities);
        let result = owners.iter().try_for_each(|module| {
            let owner = module.path.to_string();
            names.iter().try_for_each(|name| {
                self.import_impl_blocks_for_type_in_module_selected(
                    &module.ast, name.as_str(), owner.as_str(), Some(&protocol),
                )
            })
        });
        let result = result.and_then(|()| {
            if let Some((provider, owner, name)) = external_nominal {
                self.import_protocol_owner_nominal_impls(&provider, &protocol, &owner, &name)?;
            }
            Ok(())
        });
        self.decl_param_frames = frames;
        self.source_type_registration.projection_assumptions = assumptions;
        self.source_type_registration.callable_assumptions = callables;
        self.source_type_registration.type_equalities = equalities;
        self.source_type_registration.active_impl_bounds.remove(&key);
        result
    }

    pub(super) fn load_source_receiver_methods(&mut self, receiver: &Type) -> Result<()> {
        let Some((module, declaration)) = self.source_receiver_declaration(receiver) else {
            return Ok(());
        };
        let name = declaration.name.name.clone();
        let owner = module.path.to_string();
        let key: Text = format!("{owner}.{name}").into();
        if !self.loaded_source_receiver_methods.insert(key.clone()) {
            return Ok(());
        }
        let result = self.import_impl_blocks_for_type_in_module(
            &module.ast,
            name.as_str(),
            owner.as_str(),
        );
        if result.is_err() {
            self.loaded_source_receiver_methods.remove(&key);
        }
        result
    }

    pub(super) fn load_source_index_methods(&mut self, receiver: &Type, key: &Type) -> Result<()> {
        if !matches!(self.unwrap_reference_type(receiver), Type::Var(_))
            && self.protocol_checker.read().resolve_index_application(receiver, Some(key)).is_none()
        {
            self.load_source_receiver_methods(receiver)?;
        }
        Ok(())
    }

    /// A source roster without core may declare the operator in its own
    /// lexical scope. An unrelated registered protocol with the same leaf
    /// supplies no such binding.
    pub(super) fn source_operator_name(
        &self,
        role: verum_common::well_known_types::WellKnownProtocol,
    ) -> Option<Text> {
        let owner = role.canonical_archive_modules().first()?;
        Some(self.source_operator_in(owner, role.as_str()))
    }

    pub(super) fn source_operator_in(&self, owner: &str, name: &str) -> Text {
        let canonical = verum_common::qualified_name::qualify_module_name(owner, name);
        if self.protocol_checker.read().has_protocol(&canonical)
            || self.module_registry.read().get_by_path(owner)
                .is_some_and(|module| self.local_source_type_declaration(&module.ast, name).is_some())
        {
            return canonical;
        }
        if let Some((declaration, owner)) = self.declaring_source_type_declaration(name)
            && matches!(declaration.body, verum_ast::TypeDeclBody::Protocol(_))
        {
            return Self::source_type_declaration_key(owner.as_str(), declaration.name.name.as_str());
        }
        canonical
    }

    pub(super) fn load_source_operator_implementation(
        &mut self,
        receiver: &Type,
        role: verum_common::well_known_types::WellKnownProtocol,
        span: Span,
    ) -> Result<()> {
        use crate::protocol::ProtocolBound;
        if let Some(name) = self.source_operator_name(role) {
            let bound = ProtocolBound::simple(Self::text_to_path(&name));
            self.load_source_bound_implementations(receiver, &bound, &[], &Default::default(), span)?;
        }
        Ok(())
    }

    pub(super) fn resolve_source_future(
        &mut self,
        receiver: &Type,
        span: Span,
    ) -> Result<Option<crate::protocol::FutureResolution>> {
        use verum_common::well_known_types::WellKnownProtocol;
        if let Type::Future { output } = receiver {
            return Ok(Some(crate::protocol::FutureResolution { output: output.as_ref().clone() }));
        }
        let Some(owner) = self.source_operator_name(WellKnownProtocol::Future) else { return Ok(None) };
        self.with_source_operator(receiver, owner, span, |registry, protocol, environment| {
            registry.read().future_output_in(receiver, protocol, environment)
        })
    }

    /// A concrete poll can return an earlier loan held by the Future or an
    /// Demand-load any archived stdlib layouts and aliases reachable from `ty`
    /// so `carries_stored_loan` inspects real declarations instead of hitting
    /// conservative `None` fallbacks under sharded `VRMETA2\0` loading.
    fn ensure_stored_loan_layouts_loaded(&mut self, ty: &Type) {
        let Some(metadata) = self.core_metadata.clone() else {
            return;
        };
        self.ensure_aliases_in_type_loaded(ty);
        let normalized = self.unifier.normalize_aliases(ty);
        let mut names = Vec::new();
        Self::push_referenced_type_names(ty, &mut names);
        Self::push_referenced_type_names(&normalized, &mut names);
        for name in names {
            if name.contains(".") {
                if metadata.contains_type(name.as_str()) {
                    self.ensure_stdlib_type_loaded_transitive(&name);
                }
                continue;
            }
            if self.current_module_declared_types.contains(name.as_str()) {
                continue;
            }
            let has_layout = self.ctx.lookup_type(&format!("__struct_fields_{name}")).is_some()
                || self.ctx.lookup_type(&format!("__newtype_inner_{name}")).is_some()
                || self.ctx.lookup_type(&format!("__tuple_fields_{name}")).is_some()
                || self.ctx.type_aliases.contains_key(&name);
            if !has_layout && metadata.contains_type(name.as_str()) {
                self.ensure_stdlib_type_loaded_transitive(&name);
            }
        }
    }

    /// address inside the Future itself. Its implicit polling Context is
    /// retired before the await expression returns to its caller.
    pub(super) fn observe_concrete_await_result(
        &mut self,
        operand: &verum_ast::Expr,
        receiver: &Type,
        output: &Type,
        site: Span,
    ) -> Result<()> {
        use super::{protocol_methods::ProtocolMethodReceiver, returned_values::ReceiverLoan};
        use crate::core_metadata::ReceiverKind;
        use verum_common::well_known_types::WellKnownProtocol;

        // Await implicitly calls the selected poll, including when its value is
        // a tuple or variant and when a pending child retains borrowed storage.
        if self.protocol_dispatch_type_is_known(receiver)
            && matches!(receiver, Type::Named { .. } | Type::Generic { .. })
            && let Some(owner) = self.source_operator_name(WellKnownProtocol::Future)
        {
            let bound = crate::protocol::ProtocolBound::simple(Self::text_to_path(&owner));
            self.check_instantiated_receiver_conditions(receiver, std::slice::from_ref(&bound), site)?;
        }

        self.ensure_stored_loan_layouts_loaded(output);
        let result_may_borrow = self.carries_stored_loan(output);
        if matches!(receiver, Type::Var(_)) && result_may_borrow {
            let origins = self.awaited_parameter_payload(operand, receiver)
                .ok_or_else(|| TypeError::OtherWithCodeSpanned {
                    code: "E312".into(),
                    msg: "the generic Future has no checked origin for a result that can carry a borrow".into(),
                    span: site,
                })?;
            self.record_owned_value_origins(site, Some(origins), true);
            return Ok(());
        }
        if matches!(receiver, Type::DynProtocol { .. } | Type::Exists { .. })
            && result_may_borrow
        {
            return Err(TypeError::OtherWithCodeSpanned {
                code: "E312".into(),
                msg: "the erased Future has no selected poll witness for a result that can carry a borrow".into(),
                span: site,
            });
        }
        // A consumer of this header will only see the recorded requirements.
        // Every other awaited borrow in its body needs an actual poll witness.
        let certify_payload = self.publishing_awaited_parameters() && result_may_borrow;
        if matches!(receiver, Type::Future { .. } | Type::DynProtocol { .. } | Type::Exists { .. })
            || !self.protocol_dispatch_type_is_known(receiver)
        {
            if certify_payload {
                let unavailable = |reason: &str| TypeError::OtherWithCodeSpanned {
                    code: "E312".into(), msg: format!("cannot publish the awaited result of {receiver}: {reason}").into(), span: site,
                };
                let protocol = self.source_operator_name(WellKnownProtocol::Future)
                    .ok_or_else(|| unavailable("no selected Future protocol"))?;
                if !self.complete_slot_value_origins(operand) {
                    return Err(unavailable("the references stored in the operand have no complete origins"));
                }
                let origins = self.aggregate_origins(operand, receiver);
                if !self.defer_applied_await(receiver, &protocol) {
                    return Err(unavailable("the nominal receiver cannot be expressed using the function's type parameters"));
                }
                self.record_owned_value_origins(site, Some(origins), true);
                return Ok(());
            }
            return Ok(());
        }
        if self.borrow_place(operand).is_some() {
            self.check_write_access(operand, None, site)?;
        }
        // A reference stored in an aggregate can outlive the polled future
        // or its temporary Context just like a directly returned reference.
        if !result_may_borrow {
            return Ok(());
        }
        let unavailable = |reason: &str| TypeError::OtherWithCodeSpanned {
            code: "E312".into(),
            msg: format!("cannot establish the lifetime of the awaited result of {receiver}: {reason}").into(),
            span: site,
        };
        // A selected poll body is checked once in its declaring module. A
        // nested await is not a node in that body's bounded result proof.
        if self.source_type_registration.checking_callable_evidence {
            return Err(unavailable("a nested poll has no checked result derivation"));
        }
        let protocol = self.source_operator_name(WellKnownProtocol::Future)
            .ok_or_else(|| unavailable("no selected Future protocol"))?;
        let member = Text::from("poll");
        let declarations = self.applied_protocol_methods_in_hierarchy(
            &protocol, &[], ProtocolMethodReceiver::Call(receiver), &member, site,
        )?;
        let [selected] = declarations.as_slice() else {
            return Err(unavailable("no unambiguous poll method"));
        };
        let method = &selected.method;
        let Type::Function { params, return_type, contexts, .. } = &method.ty else {
            return Err(unavailable("poll has no function signature"));
        };
        if selected.owner != protocol || !selected.arguments.is_empty()
            || method.receiver_kind() != Some(ReceiverKind::SelfMut)
            || !matches!(params.as_slice(), [Type::Reference { mutable: true, .. }])
            || !method.type_param_names.is_empty() || method.is_async || !method.context_requirements.is_empty()
            || contexts.as_ref().is_some_and(|c| !c.is_empty())
            || method.scope.as_ref().is_none_or(|s| s.requires_unsafe || s.is_generator || s.is_variadic || s.extern_abi.is_some())
        {
            return Err(unavailable("poll does not have its checked scoped signature"));
        }
        let result = self.resolve_method_output_projections(return_type, receiver, &Self::text_to_path(&protocol));
        let graph = Shared::new(parking_lot::RwLock::new(self.module_registry.read().clone()));
        let mut budget = super::callable_properties::MAX_SOURCE_CALL_STEPS;
        enum PollResult {
            MovedPayload,
            Body(super::returned_values::CheckedBorrowedMethod),
        }
        let evidence = self.with_checked_borrowed_member(
            receiver, &protocol, &member, ReceiverKind::SelfMut, params.len(), &graph, &mut budget,
            |checker, method| {
                if checker.poll_moves_ready_payload(method, receiver, &result) { return Some(PollResult::MovedPayload); }
                let graph = super::returned_values::borrowed_operand_body(checker, method)?;
                Some(PollResult::Body(checker.checked_borrowed_calls(graph)))
            },
        ).ok_or_else(|| unavailable("the selected poll has no checked result derivation"))?;
        let loan = match evidence {
            PollResult::MovedPayload => ReceiverLoan::Payload,
            PollResult::Body(method) => self.borrowed_result_receiver_loan(&method, receiver, params, &result, site)
                .ok_or_else(|| unavailable("the selected poll may retain or return a borrow of its Context"))?,
        };
        let mut origins = List::new();
        if matches!(loan, ReceiverLoan::Place | ReceiverLoan::PlaceAndPayload) {
            self.collect_borrowed_place_candidates(operand, &mut origins);
            if origins.is_empty() || origins.iter().any(|source| self.ctx.env.is_expression_temporary(source.binding, false)) {
                return Err(unavailable("the selected poll borrows the storage of a temporary Future"));
            }
        }
        if matches!(loan, ReceiverLoan::Payload | ReceiverLoan::PlaceAndPayload) && self.carries_stored_loan(receiver) {
            if !self.complete_slot_value_origins(operand) {
                return Err(unavailable("the references stored in the Future have no complete origins"));
            }
            for source in self.aggregate_origins(operand, receiver) {
                if !origins.contains(&source) { origins.push(source); }
            }
        }
        self.record_owned_value_origins(site, Some(origins), true);
        Ok(())
    }

    /// Source loading and projection must agree on both the selected protocol
    /// and the declaration premises available at the operator site.
    /// Finish loading and release all guards before the resolver runs. Each
    /// resolver acquires a read view only for its concrete protocol query.
    pub(super) fn with_source_operator<R>(
        &mut self, receiver: &Type, owner: Text, span: Span,
        resolve: impl FnOnce(&parking_lot::RwLock<crate::protocol::ProtocolChecker>, &verum_ast::Path,
            crate::protocol::ConstraintEnvironment<'_>) -> std::result::Result<R, Text>,
    ) -> Result<R> {
        let bound = crate::protocol::ProtocolBound::simple(Self::text_to_path(&owner));
        let (protocols, callables) = self.method_dispatch_premises(span)?;
        self.load_source_bound_implementations(receiver, &bound, &protocols, &callables, span)?;
        if let Some(structural) = self.structural_protocol_head(receiver, span)? {
            self.load_scoped_bound_implementations(receiver, &bound, Some(structural))?;
        }
        let environment = self.source_type_registration.proof_environment(&protocols, &callables);
        resolve(&self.protocol_checker, &bound.protocol, environment)
            .map_err(|msg| TypeError::OtherWithCodeSpanned { code: "E405".into(), msg, span })
    }

    /// Retain private methods for checking their owner's implementation, but
    /// consult declaration visibility before any caller-side dispatch can win.
    pub(super) fn check_source_method_visibility(
        &self,
        receiver: &Type,
        method: &str,
        span: Span,
    ) -> Result<()> {
        let Some((module, declaration)) = self.source_receiver_declaration(receiver) else {
            return Ok(());
        };
        let name = declaration.name.name.clone();
        let owner: Text = module.path.to_string().into();
        for implementation in self.find_impl_blocks_for_type(&module.ast, name.as_str()) {
            if !matches!(implementation.kind, verum_ast::decl::ImplKind::Inherent(_)) {
                continue;
            }
            for item in &implementation.items {
                if let ImplItemKind::Function(function) = &item.kind
                    && function.name.name.as_str() == method
                    && (item.attributes.is_empty() || self.cfg_evaluator.should_include(&item.attributes))
                    && self.check_declared_member_visibility(
                        &owner, &function.name.name, &Some(item.visibility.clone()), span,
                        || Some(function.name.span),
                    ).is_err()
                {
                    return Err(TypeError::MethodNotFound {
                        ty: self.get_type_name(receiver).unwrap_or(name),
                        method: method.into(),
                        span,
                        did_you_mean: None,
                        field_fn: None,
                    });
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "../../tests/unit/source_declarations.rs"]
mod tests;
