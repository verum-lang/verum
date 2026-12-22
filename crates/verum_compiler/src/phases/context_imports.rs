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
    ExportKind, ModuleId, ModulePath, ModuleRegistry, imports::path_to_module_path_resolved,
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

#[derive(Default)]
struct Requests {
    direct: List<(Text, Text)>,
    qualified: Map<Text, List<ModulePath>>,
}

// The parser represents root.module.fn() as a method call on a field.
// Prove a single explicit public edge from the mounted module to the
// defining function. A glob, a second edge, or an incomplete export table
// is insufficient evidence, even when the last identifier matches.
fn qualified_exports(
    surface: &verum_modules::ModuleInfo,
    registry: &ModuleRegistry,
    requests: &mut Map<ModuleId, Requests>,
) {
    let mut names = Map::new();
    for item in &surface.ast.items {
        let ItemKind::Mount(mount) = &item.kind else {
            continue;
        };
        if mount.visibility != Visibility::Public {
            continue;
        }
        for leaf in mount_paths(&mount.tree) {
            if leaf.kind != MountPathKind::Named {
                return;
            }
            let path = path_to_module_path_resolved(&leaf.path, &surface.path);
            let Some(name) = path.name() else { continue };
            let alias = leaf
                .alias
                .or(mount.alias.as_ref())
                .map_or(name, |id| &id.name);
            names
                .entry(alias.clone())
                .and_modify(|slot| *slot = None)
                .or_insert(Some(path));
        }
    }
    for (alias, path) in names {
        let Some(path) = path else { continue };
        let Some(export) = surface.exports.get(&alias) else {
            continue;
        };
        if export.kind != ExportKind::Function
            || export.visibility != Visibility::Public
            || export.source_module == surface.id
        {
            continue;
        }
        let Some(origin) = registry.get(export.source_module) else {
            continue;
        };
        let name = export.original_name.as_ref().unwrap_or(&alias);
        if path.parent().as_ref() != Some(&origin.path)
            || path.name() != Some(name)
            || !origin.exports.get(name).is_some_and(|entry| {
                entry.kind == ExportKind::Function
                    && entry.visibility == Visibility::Public
                    && entry.source_module == origin.id
            })
        {
            continue;
        }
        requests
            .entry(origin.id)
            .or_default()
            .qualified
            .entry(name.clone())
            .or_default()
            .push(surface.path.join(alias));
    }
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
        let mut globs = List::<Text>::new();
        let mut namespaces = Set::new();
        for item in &module.items {
            let ItemKind::Mount(mount) = &item.kind else {
                if let ItemKind::Module(m) = &item.kind
                    && m.items.is_some()
                {
                    namespaces.insert(m.name.name.clone());
                }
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
                    globs.push(
                        path_to_module_path_resolved(&leaf.path, &current)
                            .to_string()
                            .into(),
                    );
                    continue;
                }
                let path = path_to_module_path_resolved(&leaf.path, &current);
                let (Some(parent), Some(name)) = (path.parent(), path.name()) else {
                    if let Some(name) = path.name() {
                        let alias = leaf
                            .alias
                            .or(mount.alias.as_ref())
                            .map_or(name, |id| &id.name);
                        namespaces.insert(alias.clone());
                    }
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
        // Group all direct imports and public forwarding edges by the
        // defining module. Resolve providers once per owner, including when
        // several facades or aliases point at the same declaration.
        let mut requests = Map::<ModuleId, Requests>::new();
        for (path, names) in imports {
            let Some(source) = registry.get_by_path_aliased(&path) else {
                continue;
            };
            if let Some(root) = source.path.segments().first()
                && source.path.to_string() == path.as_str()
                && !namespaces.contains(root)
                && !blocked.contains(root)
                && !seen.contains(root)
                && !local_functions.contains(root)
                && names.iter().any(|(name, alias)| {
                    !blocked.contains(alias)
                        && source
                            .exports
                            .get(name)
                            .is_some_and(|e| e.visibility == Visibility::Public)
                })
                && !globs.iter().any(|glob| {
                    registry
                        .get_by_path_aliased(glob)
                        .is_none_or(|m| m.exports.get(root).is_some())
                })
            {
                qualified_exports(&source, registry, &mut requests);
            }
            requests.entry(source.id).or_default().direct.extend(names);
        }
        for (
            id,
            Requests {
                direct: names,
                mut qualified,
            },
        ) in requests
        {
            let Some(source) = registry.get(id) else {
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
            let mut aliases = Map::<Text, List<&Text>>::new();
            for (name, alias) in &names {
                aliases.entry(name.clone()).or_default().push(alias);
            }
            let mut functions = List::new();
            let mut declarations = Set::new();
            for item in &source.ast.items {
                let ItemKind::Function(f) = &item.kind else {
                    continue;
                };
                let name = &f.name.name;
                if qualified.contains_key(name) && !declarations.insert(name.clone()) {
                    qualified.remove(name);
                }
                if f.visibility == Visibility::Public
                    && !f.contexts.is_empty()
                    && (aliases.contains_key(name) || qualified.contains_key(name))
                {
                    functions.push(f);
                }
            }
            let owners: Set<_> = names
                .iter()
                .filter(|(_, alias)| !blocked.contains(alias))
                .map(|(name, _)| name.clone())
                .collect();
            let members = if owners.is_empty() {
                List::new()
            } else {
                methods::public_methods(&source.ast, &owners)
            };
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
                let matched = requirements(f);
                for alias in aliases.get(&f.name.name).into_iter().flatten() {
                    self.forwarded
                        .entry((*alias).clone())
                        .or_default()
                        .extend(matched.iter().cloned());
                }
                if matched.is_empty() || !f.generics.is_empty() || f.is_variadic {
                    continue;
                }
                for route in qualified.remove(&f.name.name).into_iter().flatten() {
                    if let Some(root) = route.segments().first() {
                        self.mounted_methods
                            .entry(root.clone())
                            .or_default()
                            .reexports
                            .insert(route, (f.params.len(), matched.clone()));
                    }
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
