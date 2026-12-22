//! Resolve context diagnostics against the same module identities used by
//! source imports. A spelling alone cannot prove that a context was forwarded.
use super::{ContextValidationPhase, context_name, evaluate_compile_time_condition, methods};
use verum_ast::{
    FunctionDecl, ItemKind, Module, PathSegment, Visibility,
    decl::ImplItemKind,
    mount_paths::{MountPathKind, mount_paths},
};
use verum_common::{
    List, Map, Set, Text, qualified_name::qualify_module_name, well_known_types::WellKnownType,
};
use verum_modules::{
    ExportKind, ModulePath, ModuleRegistry, imports::path_to_module_path_resolved,
};

fn positive_paths(f: &FunctionDecl) -> impl Iterator<Item = &verum_ast::Path> {
    f.contexts.iter().filter_map(|ctx| {
        if ctx.is_negative
            || ctx
                .condition
                .as_ref()
                .is_some_and(|c| !evaluate_compile_time_condition(c))
        {
            return None;
        }
        Some(&ctx.path)
    })
}

// Keep declaration diagnostics independent of the forwarding evidence.
fn declaration_names(f: &FunctionDecl) -> impl Iterator<Item = &Text> {
    positive_paths(f).filter_map(|path| match path.segments.last()? {
        PathSegment::Name(id) => Some(&id.name),
        _ => None,
    })
}

// A mount binds an unqualified name. The last segment of a qualified
// requirement does not establish the declaration at either end of a call.
pub(super) fn positive_contexts(f: &FunctionDecl) -> impl Iterator<Item = &Text> {
    positive_paths(f).filter_map(|path| path.as_ident().map(|id| &id.name))
}

// Public named reexports are resolved at their declaration, not by looking
// for another file exporting the same leaf. A standalone source registry
// can still be under construction and lack a populated export table.
fn context_key(
    source: &verum_modules::ModuleInfo,
    name: &Text,
    registry: &ModuleRegistry,
) -> Option<Text> {
    if let Some(export) = source.exports.get(name) {
        if export.kind == ExportKind::Context && export.visibility == Visibility::Public {
            let definition = registry.get(export.source_module)?;
            return Some(qualify_module_name(
                &definition.path.to_string(),
                export.original_name.as_ref().unwrap_or(name),
            ));
        }
    }
    source
        .ast
        .items
        .iter()
        .any(|item| context_name(item, true) == Some(name))
        .then(|| qualify_module_name(&source.path.to_string(), name))
}

fn bindings(
    module: &Module,
    owner: &ModulePath,
    required: &Set<Text>,
    registry: &ModuleRegistry,
    archive: &impl Fn(&str, &str) -> bool,
) -> Map<Text, Text> {
    let mut named = Map::<Text, Set<Text>>::new();
    let mut globs = Map::<Text, Set<Text>>::new();
    let mut resolved = Map::new();
    for item in &module.items {
        if let Some(name) = context_name(item, false) {
            resolved.insert(name.clone(), qualify_module_name(&owner.to_string(), name));
            continue;
        }
        let ItemKind::Mount(mount) = &item.kind else {
            continue;
        };
        for leaf in mount_paths(&mount.tree).filter_leaves(|path, kind, alias| {
            kind == MountPathKind::Glob
                || matches!(path.segments.last(), Some(PathSegment::Name(id))
                if required.contains(&alias.or(mount.alias.as_ref()).unwrap_or(id).name))
        }) {
            let path = path_to_module_path_resolved(&leaf.path, owner);
            let record = |surface: &ModulePath,
                          name: &Text,
                          binding: &Text,
                          out: &mut Map<Text, Set<Text>>| {
                let written = surface.to_string();
                let source = registry.get_by_path_aliased(&written);
                let key = source
                    .as_ref()
                    .and_then(|entry| context_key(entry, name, registry))
                    .or_else(|| {
                        let projected = source.as_ref().is_none_or(|entry| {
                            entry.file_id.is_dummy() && entry.ast.items.is_empty()
                        });
                        (projected && archive(&written, name))
                            .then(|| qualify_module_name(&written, name))
                    });
                if let Some(key) = key {
                    out.entry(binding.clone()).or_default().insert(key);
                }
            };
            match leaf.kind {
                MountPathKind::Named => {
                    let (Some(parent), Some(name)) = (path.parent(), path.name()) else {
                        continue;
                    };
                    let binding = leaf
                        .alias
                        .or(mount.alias.as_ref())
                        .map_or(name, |id| &id.name);
                    record(&parent, name, binding, &mut named);
                }
                MountPathKind::Glob => {
                    for name in required {
                        record(&path, name, name, &mut globs);
                    }
                }
            }
        }
    }
    for name in required {
        if let Some(keys) = named.get(name).or_else(|| globs.get(name))
            && keys.len() == 1
            && let Some(key) = keys.iter().next()
        {
            resolved.entry(name.clone()).or_insert_with(|| key.clone());
        }
    }
    resolved
}

impl ContextValidationPhase {
    /// Check mounted names and forwarded requirements without inheriting any
    /// unrelated declarations from the registry. This information is only for
    /// diagnostics. It never authorizes access to a context at a call site.
    pub fn with_mounts(
        mut self,
        module: &Module,
        owner: &str,
        registry: &ModuleRegistry,
        archive: impl Fn(&str, &str) -> bool,
    ) -> Self {
        let mut required = Set::new();
        let mut local_functions = Set::new();
        for item in &module.items {
            match &item.kind {
                ItemKind::Function(f) => {
                    local_functions.insert(f.name.name.clone());
                    required.extend(declaration_names(f).cloned());
                }
                ItemKind::Impl(block) => {
                    for member in &block.items {
                        if let ImplItemKind::Function(f) = &member.kind {
                            required.extend(declaration_names(f).cloned());
                        }
                    }
                }
                _ => {}
            }
        }
        if required.is_empty() {
            return self;
        }
        let current = ModulePath::from_str(owner);
        let visible = bindings(module, &current, &required, registry, &archive);
        self.imported.extend(visible.keys().cloned());
        if visible.is_empty() {
            return self;
        }

        // Inspect each directly mounted provider once. Only a proven match
        // between declaration owners counts as use of a caller requirement.
        let mut imports = Map::<Text, List<(Text, Text)>>::new();
        // Only a unique explicit mount can establish a method owner. Local
        // declarations and extensions can change dispatch for that spelling.
        let mut blocked = Set::new();
        let mut seen = Set::new();
        for item in &module.items {
            let ItemKind::Mount(mount) = &item.kind else {
                let local = match &item.kind {
                    ItemKind::Const(c) => Some(&c.name.name),
                    ItemKind::Static(s) => Some(&s.name.name),
                    ItemKind::Context(c) => Some(&c.name.name),
                    ItemKind::Impl(block) => methods::target(block),
                    kind => kind.type_or_protocol_name().map(|id| &id.name),
                };
                if let Some(name) = local {
                    blocked.insert(name.clone());
                }
                continue;
            };
            for leaf in mount_paths(&mount.tree) {
                if leaf.kind != MountPathKind::Named {
                    continue;
                }
                let path = path_to_module_path_resolved(&leaf.path, &current);
                let (Some(parent), Some(name)) = (path.parent(), path.name()) else {
                    continue;
                };
                let alias = leaf
                    .alias
                    .or(mount.alias.as_ref())
                    .map_or(name, |id| &id.name);
                if !local_functions.contains(alias) {
                    if !seen.insert(alias.clone()) {
                        blocked.insert(alias.clone());
                    }
                    imports
                        .entry(parent.to_string().into())
                        .or_default()
                        .push((name.clone(), alias.clone()));
                }
            }
        }
        for (path, names) in imports {
            let Some(source) = registry.get_by_path_aliased(&path) else {
                continue;
            };
            // A published prelude name may be renamed. Only the actual
            // defining module can establish the language List item type.
            for (name, alias) in &names {
                if !blocked.contains(alias)
                    && let Some(export) = source.exports.get(name)
                    && export.kind == ExportKind::Type
                    && export.visibility == Visibility::Public
                    && export.original_name.as_ref().unwrap_or(name).as_str()
                        == WellKnownType::List.as_str()
                    && let Some(origin) = registry.get(export.source_module)
                    && WellKnownType::List
                        .canonical_archive_modules()
                        .contains(&origin.path.to_string().as_str())
                    && origin.ast.items.iter().any(|item| {
                        matches!(&item.kind, ItemKind::Type(ty)
                        if ty.name.as_str() == WellKnownType::List.as_str()
                            && ty.visibility == Visibility::Public && ty.generics.len() == 1
                            && matches!(ty.body, verum_ast::TypeDeclBody::Record(_)))
                    })
                {
                    self.mounted_methods.entry(alias.clone()).or_default().list = true;
                }
            }
            let functions: List<_> = source
                .ast
                .items
                .iter()
                .filter_map(|item| match &item.kind {
                    ItemKind::Function(f)
                        if f.visibility == Visibility::Public
                            && !f.contexts.is_empty()
                            && names.iter().any(|(name, _)| *name == f.name.name) =>
                    {
                        Some(f)
                    }
                    _ => None,
                })
                .collect();
            let owners = names
                .iter()
                .filter(|(_, alias)| !blocked.contains(alias))
                .map(|(name, _)| name.clone())
                .collect();
            let members = methods::public_methods(&source.ast, &owners);
            if functions.is_empty() && members.is_empty() {
                continue;
            }
            let needs = functions
                .iter()
                .chain(members.iter().map(|(_, _, _, f)| f))
                .flat_map(|f| positive_contexts(f).cloned())
                .collect();
            let providers = bindings(&source.ast, &source.path, &needs, registry, &archive);
            let requirements = |f: &FunctionDecl| {
                let mut matched = Set::new();
                for dependency in positive_contexts(f) {
                    if let Some(key) = providers.get(dependency) {
                        for (name, bound) in &visible {
                            if bound == key {
                                matched.insert(name.clone());
                            }
                        }
                    }
                }
                matched
            };
            for f in functions {
                for (_, alias) in names.iter().filter(|(name, _)| *name == f.name.name) {
                    self.forwarded
                        .entry(alias.clone())
                        .or_default()
                        .extend(requirements(f));
                }
            }
            for (owner, receiver, owner_arity, f) in members {
                let matched = requirements(f);
                if matched.is_empty() {
                    continue;
                }
                for (_, alias) in names
                    .iter()
                    .filter(|(name, alias)| *name == owner && !blocked.contains(alias))
                {
                    let arity = f.params.len() - usize::from(receiver != methods::Receiver::Static);
                    self.mounted_methods
                        .entry(alias.clone())
                        .or_default()
                        .signatures
                        .insert(
                            f.name.name.clone(),
                            methods::Signature {
                                receiver,
                                arity,
                                owner_arity,
                                contexts: matched.clone(),
                            },
                        );
                }
            }
        }
        self
    }
}
