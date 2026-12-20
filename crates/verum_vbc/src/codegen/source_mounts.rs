//! Bind qualified value mounts to declared functions, constants, constructors and public re-exports.
use super::{FunctionInfo, VbcCodegen};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use verum_ast::{Item, ItemKind, MountTree, MountTreeKind};
use verum_common::{Map, Set, Text};

#[cfg(test)]
#[path = "../../tests/codegen/source_lexical_scopes.rs"]
mod lexical_scope_tests;

/// Collect only absolute call edges in the bodies compiled by this unit.
/// The existing mutable AST walker exposes direct children by reference.
/// We use it on the prepared source without cloning or rewriting any node.
impl VbcCodegen {
    pub(super) fn qualified_call_owners(&self, module: &mut verum_ast::Module, root: &str) -> BTreeSet<Text> {
        use verum_ast::expr::ConditionKind;
        use verum_ast::{Block, Expr, ExprKind as E, FunctionBody, FunctionParamKind, StmtKind as S};
        use verum_common::List;
        enum Work<'a> {
            Item(&'a mut Item),
            Function(&'a mut verum_ast::FunctionDecl),
            Block(&'a mut Block),
            Expr(&'a mut Expr),
        }
        let head = root.split('.').next().unwrap_or(root);
        let mut owners = BTreeSet::new();
        let mut pending: List<_> = module.items.iter_mut().map(Work::Item).collect();
        while let Some(work) = pending.pop() {
            let expr = match work {
                Work::Item(item) => {
                    if !self.should_compile_item(item) { continue; }
                    match &mut item.kind {
                        ItemKind::Function(function) => pending.push(Work::Function(function)),
                        ItemKind::Impl(decl) => {
                            for member in &mut decl.items {
                                if let verum_ast::decl::ImplItemKind::Function(function) = &mut member.kind
                                    && self.cfg_evaluator.should_include(&member.attributes)
                                {
                                    pending.push(Work::Function(function));
                                }
                            }
                        }
                        ItemKind::Module(inner) => {
                            if let Some(items) = &mut inner.items { pending.extend(items.iter_mut().map(Work::Item)); }
                        }
                        _ => {}
                    }
                    continue;
                }
                Work::Function(function) => {
                    if !self.cfg_evaluator.should_include(&function.attributes)
                        || function.params.iter().any(|p| matches!(&p.kind,
                            FunctionParamKind::Regular { pattern, .. } if pattern.binds_name(head)))
                    { continue; }
                    match &mut function.body {
                        Some(FunctionBody::Expr(expr)) => pending.push(Work::Expr(expr)),
                        Some(FunctionBody::Block(block)) => pending.push(Work::Block(block)),
                        None => {}
                    }
                    continue;
                }
                Work::Block(block) => {
                    // A let shadows the root only after its initializer and
                    // its failure branch. Other blocks have their own queue entry.
                    let mut shadowed = false;
                    for stmt in &mut block.stmts {
                        if !self.should_compile_stmt(stmt) { continue; }
                        match &mut stmt.kind {
                            S::Let { value, pattern, .. } => {
                                if let Some(value) = value { pending.push(Work::Expr(value)); }
                                shadowed = pattern.binds_name(head);
                            }
                            S::LetElse { value, pattern, else_block, .. } => {
                                pending.push(Work::Expr(value));
                                pending.push(Work::Block(else_block));
                                shadowed = pattern.binds_name(head);
                            }
                            S::Expr { expr, .. } | S::Defer(expr) | S::Errdefer(expr) => pending.push(Work::Expr(expr)),
                            S::Item(item) => pending.push(Work::Item(item)),
                            S::Provide { value, .. } => pending.push(Work::Expr(value)),
                            S::ProvideScope { value, block, .. } => {
                                pending.push(Work::Expr(value));
                                pending.push(Work::Expr(block));
                            }
                            S::Empty => {}
                        }
                        if shadowed { break; }
                    }
                    if !shadowed && let Some(expr) = &mut block.expr { pending.push(Work::Expr(expr)); }
                    continue;
                }
                Work::Expr(expr) => expr,
            };
            // Only a written path can supply a provider before lexical lookup.
            let owner = match &expr.kind {
                E::MethodCall { receiver, .. } => Self::constant_path(receiver),
                E::Call { func, .. } => Self::constant_path(func)
                    .and_then(|path| path.rsplit_once('.').map(|(owner, _)| owner.to_owned())),
                _ => None,
            };
            if let Some(owner) = owner
                && (owner == root || owner.strip_prefix(root).is_some_and(|s| s.starts_with('.')))
            {
                owners.insert(owner.into());
            }
            if !matches!(&expr.kind, E::Block(_) | E::Unsafe(_) | E::Async(_) | E::Meta(_)
                | E::Loop { .. } | E::While { .. } | E::Closure { .. } | E::For { .. }
                | E::ForAwait { .. } | E::If { .. } | E::Match { .. })
            {
                verum_ast::visit_mut::each_child_expr_and_item_mut(
                    expr, &mut |child| pending.push(Work::Expr(child)), &mut |_| {},
                );
                continue;
            }
            match &mut expr.kind {
                E::Block(block) | E::Unsafe(block) | E::Async(block) | E::Meta(block)
                | E::Loop { body: block, .. } => pending.push(Work::Block(block)),
                E::While { condition, body, .. } => {
                    pending.push(Work::Expr(condition));
                    pending.push(Work::Block(body));
                }
                E::Closure { params, body, .. } => {
                    if !params.iter().any(|p| p.pattern.binds_name(head)) { pending.push(Work::Expr(body)); }
                }
                E::For { pattern, iter, body, .. }
                | E::ForAwait { pattern, async_iterable: iter, body, .. } => {
                    pending.push(Work::Expr(iter));
                    if !pattern.binds_name(head) { pending.push(Work::Block(body)); }
                }
                E::If { condition, then_branch, else_branch } => {
                    if let Some(other) = else_branch { pending.push(Work::Expr(other)); }
                    let mut shadowed = false;
                    for cond in &mut condition.conditions {
                        match cond {
                            ConditionKind::Expr(value) => pending.push(Work::Expr(value)),
                            ConditionKind::Let { pattern, value } => {
                                pending.push(Work::Expr(value));
                                if pattern.binds_name(head) { shadowed = true; break; }
                            }
                        }
                    }
                    if !shadowed { pending.push(Work::Block(then_branch)); }
                }
                E::Match { expr, arms } => {
                    pending.push(Work::Expr(expr));
                    for arm in arms {
                        if arm.pattern.binds_name(head) { continue; }
                        if let Some(guard) = &mut arm.guard { pending.push(Work::Expr(guard)); }
                        pending.push(Work::Expr(&mut arm.body));
                    }
                }
                _ => unreachable!("only scoped expressions remain"),
            }
        }
        owners
    }
}

pub(super) fn mount_path_parts(written: &str) -> Vec<String> {
    if let Some(tail) = written.strip_prefix("..") {
        std::iter::once(".".to_owned())
            .chain(tail.split('.').map(str::to_owned))
            .collect()
    } else {
        written.split('.').map(str::to_owned).collect()
    }
}

/// Grouped `self` selects the enclosing namespace. Both declaration discovery
/// and executable import registration must preserve that same selected path.
pub(super) fn named_mount_segments(path: &verum_ast::Path) -> &[verum_ast::PathSegment] {
    let segments = path.segments.as_slice();
    if segments.len() > 1 && matches!(segments.last(), Some(verum_ast::PathSegment::SelfValue)) {
        &segments[..segments.len() - 1]
    } else {
        segments
    }
}

pub(super) fn visit_named_mounts(
    tree: &MountTree,
    outer_alias: Option<&verum_ast::ty::Ident>,
    visit: &mut impl FnMut(&str, String),
) {
    use verum_ast::mount_paths::{MountPathKind, mount_paths};
    let outer_alias = matches!(tree.kind, MountTreeKind::Path(_)).then_some(outer_alias).flatten();
    for entry in mount_paths(tree).filter(|entry| entry.kind == MountPathKind::Named) {
        let selected_len = named_mount_segments(&entry.path).len();
        let mut target = entry.path;
        target.segments.truncate(selected_len);
        let full = target.to_string().replace("::", ".");
        let alias = entry.alias.or(outer_alias).map(|name| name.name.as_str())
            .unwrap_or_else(|| full.rsplit('.').next().unwrap());
        visit(&alias.to_owned(), full);
    }
}

/// Named mounts use the declaring module's namespace. Store these separately
/// from ordinary callable aliases so they never extend a glob or suffix lookup.
#[derive(Default)]
pub(super) struct ArchiveVariants {
    by_mount: Map<Text, verum_common::List<ArchiveVariant>>,
}

struct ArchiveVariant {
    key: Text,
    visibility: crate::types::Visibility,
    function: FunctionInfo,
}

impl VbcCodegen {
    pub(super) fn index_archive_variants(&mut self, ty: &crate::types::TypeDescriptor) {
        use crate::types::{TypeKind, VariantKind};
        if !matches!(ty.kind, TypeKind::Sum) { return; }
        let Some(owner) = ty.origin_module.and_then(|id| self.ctx.strings.get(id.0 as usize))
            .filter(|name| !name.is_empty()) else { return };
        let Some(parent) = self.type_declaration_identity(ty) else { return };
        for (index, variant) in ty.variants.iter().enumerate() {
            let Some(name) = self.ctx.strings.get(variant.name.0 as usize) else { continue };
            // Ordinary sums need no retained AST. Their constructor tags
            // still have to follow the same declaration order as source.
            if variant.tag as usize != index {
                self.record_source_declaration_error(super::CodegenError::new(
                    super::CodegenErrorKind::InvalidSourceSignature(
                        format!("archive variant {parent}.{name} has tag {}, expected {index}", variant.tag))));
                return;
            }
            let count = match variant.kind {
                VariantKind::Unit => 0,
                VariantKind::Tuple => variant.arity as usize,
                VariantKind::Record => variant.fields.len(),
            };
            let payload = (!variant.fields.is_empty()).then(|| variant.fields.iter().map(|field| {
                self.render_field_type_ref(&field.type_ref, true).unwrap_or_default()
            }).collect());
            let key = Text::from(format!("{parent}.{name}"));
            let entries = self.archive_variants.by_mount.entry(format!("{owner}.{name}").into()).or_default();
            if entries.iter().any(|entry| entry.key == key) { continue; }
            entries.push(ArchiveVariant {
                key,
                visibility: ty.visibility,
                function: FunctionInfo {
                    id: crate::module::FunctionId(u32::MAX - variant.tag),
                    param_count: count,
                    param_names: (0..count).map(|i| format!("_{i}")).collect(),
                    variant_tag: Some(variant.tag),
                    parent_type_name: Some(parent.to_string()),
                    return_type_name: Some(parent.to_string()),
                    variant_payload_types: payload,
                    ..Default::default()
                },
            });
        }
    }
}

/// Source declaration owners and public re-export edges. The index contains
/// no module-local function or type IDs and can be shared by other VBC units.
#[derive(Default)]
pub struct SourceExports {
    pub(super) ambiguous_variants: HashSet<String>,
    modules: HashMap<String, ModuleExports>,
    // Both bootstrap and archive imports can precede the facade's AST.
    // Only the terminal descriptor determines whether an edge names a type.
    nominal_reexports: Map<Text, Set<Text>>,
}

#[derive(Default)]
struct ModuleExports {
    // Only inline AST nesting establishes lexical ancestry. A file's dotted
    // namespace does not grant access to declarations in another file.
    lexical_parents: BTreeSet<String>,
    declarations: HashMap<String, Vec<DeclaredExport>>,
    named: HashMap<String, BTreeSet<WrittenMountPath>>,
    globs: BTreeSet<WrittenMountPath>,
    lexical_globs: BTreeMap<WrittenMountPath, GlobOrigin>,
    public_children: BTreeSet<String>,
}

/// Lexical imports on an archived default body. Neither a public export
/// of the client nor a second source of nominal declaration bindings.
pub(super) struct CompanionValueScope {
    named: Map<Text, SourceMountBinding>,
    exports: ModuleExports,
}

/// Category and visibility belong to the same declaration. A public value
/// cannot change the visibility of a same-named private type.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum DeclarationCategory { Type, Callable, Value, Context, ContextProtocol, Namespace }

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum DeclarationNamespace { Type, Value, Module }

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum SourceValueKind { Callable, Value, Constructor, NominalConstructor }

pub(super) struct SourceValueSelection<'a> {
    pub(super) key: String,
    pub(super) function: &'a FunctionInfo,
    pub(super) kind: SourceValueKind,
}

impl DeclarationCategory {
    fn namespace(self) -> DeclarationNamespace {
        match self {
            Self::Type | Self::ContextProtocol => DeclarationNamespace::Type,
            Self::Callable | Self::Value | Self::Context => DeclarationNamespace::Value,
            Self::Namespace => DeclarationNamespace::Module,
        }
    }
}

#[derive(Clone, PartialEq)]
struct DeclaredExport {
    target: String,
    category: DeclarationCategory,
    visibility: verum_ast::Visibility,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum GlobOrigin { ImplicitPrelude, ImplicitSiblings, Written }

impl GlobOrigin {
    // The single-file driver adds a private sibling glob to approximate
    // unit compilation. It cannot compete with a written import. The
    // implicit language prelude is the last resort in either namespace.
    const LOOKUP: [Self; 3] = [Self::Written, Self::ImplicitSiblings, Self::ImplicitPrelude];
}

impl ModuleExports {
    fn mount_glob(&mut self, path: WrittenMountPath, origin: GlobOrigin) {
        self.lexical_globs.entry(path)
            .and_modify(|previous| *previous = (*previous).max(origin)).or_insert(origin);
    }

    fn declare(&mut self, name: &str, target: String, category: DeclarationCategory,
        visibility: &verum_ast::Visibility) {
        let declaration = DeclaredExport { target, category, visibility: visibility.clone() };
        let entries = self.declarations.entry(name.to_owned()).or_default();
        if !entries.contains(&declaration) { entries.push(declaration); }
    }
}

/// Export discovery can precede namespace discovery. Keep the written edge
/// distinct from the canonical path queued by export traversal; selecting an
/// early partial roster would make merge order change the declaration owner.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct WrittenMountPath(verum_common::Text);

impl WrittenMountPath {
    fn select(&self, codegen: &VbcCodegen, owner: &str) -> verum_common::Text {
        codegen.select_source_mount_path(&self.0, owner)
    }
}

/// Retain every selected import until its declaration namespace is known.
/// A value import and a type import may legally share a local spelling.
#[derive(Clone)]
pub(super) enum SourceMountBinding {
    Targets(BTreeSet<Text>),
    Blocked,
}

impl From<Option<Text>> for SourceMountBinding {
    fn from(target: Option<Text>) -> Self {
        match target {
            Some(target) => Self::Targets(BTreeSet::from([target])),
            None => Self::Blocked,
        }
    }
}

#[derive(Default)]
struct ExportCandidates {
    declarations: BTreeMap<String, BTreeSet<DeclarationCategory>>,
    inaccessible: bool,
    unresolved: bool,
}

impl SourceExports {
    /// Record that an unqualified variant name cannot identify a unique export.
    pub fn mark_ambiguous_variant(&mut self, name: &str) {
        self.ambiguous_variants.insert(name.to_owned());
    }

    fn merge_module(&mut self, owner: String, exports: ModuleExports) {
        use std::collections::hash_map::Entry;
        let scope = match self.modules.entry(owner) {
            Entry::Vacant(entry) => { entry.insert(exports); return; }
            Entry::Occupied(entry) => entry.into_mut(),
        };
        for (name, declarations) in exports.declarations {
            for declaration in declarations {
                scope.declare(&name, declaration.target, declaration.category, &declaration.visibility);
            }
        }
        for (alias, targets) in exports.named {
            scope.named.entry(alias).or_default().extend(targets);
        }
        scope.globs.extend(exports.globs);
        for (path, origin) in exports.lexical_globs { scope.mount_glob(path, origin); }
        scope.public_children.extend(exports.public_children);
        scope.lexical_parents.extend(exports.lexical_parents);
    }
}

impl ExportCandidates {
    fn insert(&mut self, target: String, category: DeclarationCategory) {
        self.declarations.entry(target).or_default().insert(category);
    }

    fn nominal(&self) -> Option<&String> {
        if self.unresolved { return None; }
        let mut types = self.declarations.iter()
            .filter(|(_, kinds)| kinds.iter().any(|kind| kind.namespace() == DeclarationNamespace::Type));
        let first = types.next()?.0;
        types.next().is_none().then_some(first)
    }

    fn only_values(&self) -> bool {
        !self.inaccessible && !self.unresolved && !self.declarations.is_empty()
            && self.declarations.values().all(|kinds| kinds.iter()
                .all(|kind| matches!(kind, DeclarationCategory::Callable | DeclarationCategory::Value | DeclarationCategory::Context)))
    }
}

impl VbcCodegen {
    /// Source consumers share the AST's implicit-import policy. Publishing the
    /// private lexical edge avoids cloning complete modules solely to prepend
    /// the same mount that ordinary file compilation injects.
    pub(super) fn collect_module_exports(&mut self, owner: &str, module: &verum_ast::Module) {
        self.collect_callable_exports(owner, &module.items);
        if let Some(path) = verum_ast::prelude::implicit_prelude_path(module) {
            self.source_exports.modules.entry(owner.to_owned()).or_default()
                .mount_glob(WrittenMountPath(path.into()), GlobOrigin::ImplicitPrelude);
        }
    }

    /// Select a written import once. Explicit relative/cog paths and the
    /// source's root-qualified paths already identify their namespace; only
    /// an unqualified module head participates in lexical namespace lookup.
    pub(super) fn select_source_mount_path(&self, written: &str, owner: &str) -> verum_common::Text {
        let mut parts = mount_path_parts(written);
        // In a mount, `self` names the current namespace. Keep this selection
        // separate from expression paths where `self` is a value receiver.
        if parts.first().is_some_and(|head| head == "self") {
            parts[0] = ".".to_owned();
        }
        if let Some(selected) = Self::resolve_module_path_head_in_scope(&parts, owner) {
            return selected.join(".").into();
        }
        let root = owner.split('.').next().unwrap_or_default();
        if !root.is_empty() && parts.first().is_some_and(|head| head == root) {
            return written.into();
        }
        self.source_module_owners.namespace(written, owner, root)
            .or_else(|| self.source_module_owners.member(written, owner, root))
            .unwrap_or_else(|| written.into())
    }

    /// Import intent belongs to the declaring source, independently of item
    /// order. Capture paths before signatures, without binding callable IDs or
    /// requiring the imported descriptors to have been collected yet.
    pub(super) fn publish_source_type_mount(
        &mut self,
        owner: &str,
        mount: &verum_ast::MountDecl,
    ) {
        visit_named_mounts(&mount.tree, mount.alias.as_ref(), &mut |alias, written| {
            let target = self.select_source_mount_path(&written, owner);
            self.record_source_type_mount(owner, alias, &target);
        });
    }

    /// Bind runtime dependency slots to the declaration shared by users and
    /// providers. An injectable context lives in the value namespace; a
    /// context protocol or value-typed dependency already has a nominal ID.
    pub(super) fn declared_context_owner(&self, written: &str) -> super::CodegenResult<String> {
        let mut scope = self.lexical_type_scope();
        let name = Text::from(written);
        loop {
            let local = crate::module::qualify_module_name(scope, written);
            if self.source_context_declarations.contains_key(&local) {
                return Ok(local);
            }
            let mut owners = BTreeSet::new();
            let mut select = |path: &str| -> super::CodegenResult<()> {
                let candidates = self.source_export_candidates(path, Some(scope));
                if (candidates.inaccessible || candidates.unresolved)
                    && self.source_export_has_context(path) {
                    return Err(super::CodegenError::internal(format!(
                        "context binding `{path}` is inaccessible or unresolved in `{scope}`"
                    )));
                }
                owners.extend(candidates.declarations.into_iter().filter_map(|(owner, kinds)| {
                    kinds.iter().any(|kind| matches!(
                        kind, DeclarationCategory::Context | DeclarationCategory::ContextProtocol
                    )).then_some(owner)
                }));
                Ok(())
            };
            match self.source_type_mounts.get(&Text::from(scope)).and_then(|mounts| mounts.get(&name)) {
                Some(SourceMountBinding::Targets(targets)) => {
                    for target in targets { select(target)?; }
                }
                Some(SourceMountBinding::Blocked) => return Err(super::CodegenError::internal(
                    format!("ambiguous context binding `{written}` in `{scope}`")
                )),
                None => {
                    if let Some(source) = self.source_export_scope(scope) {
                        for root in source.lexical_globs.keys() {
                            select(&format!("{}.{written}", root.select(self, scope)))?;
                        }
                    }
                }
            }
            if owners.len() > 1 {
                return Err(super::CodegenError::internal(format!(
                    "ambiguous context binding `{written}` in `{scope}`"
                )));
            }
            if let Some(owner) = owners.pop_first() {
                return Ok(owner);
            }
            if let Some(Some(id)) = self.source_nominal_type_id(written)
                && let Some(owner) = self.type_by_id(id).and_then(|ty| self.type_declaration_identity(ty)) {
                return Ok(owner.into_string());
            }
            match self.lexical_type_parent(scope) {
                Some(Some(parent)) => scope = parent,
                _ => return Err(super::CodegenError::internal(format!(
                    "no declaration for context binding `{written}` in `{scope}`"
                ))),
            }
        }
    }

    pub(super) fn context_operand(&mut self, written: &str) -> super::CodegenResult<u32> {
        let owner = self.declared_context_owner(written)?;
        Ok(self.intern_string(&owner))
    }

    pub(super) fn declared_context_ref(&mut self, written: &str) -> super::CodegenResult<crate::types::ContextRef> {
        let owner = self.declared_context_owner(written)?;
        Ok(crate::types::ContextRef(self.intern_context_name(&owner)))
    }

    fn source_export_has_context(&self, path: &str) -> bool {
        self.source_context_declarations.contains_key(path)
            || path.rsplit_once('.').is_some_and(|(owner, leaf)| {
                self.source_export_scope(owner).and_then(|source| source.declarations.get(leaf))
                    .is_some_and(|decls| decls.iter().any(|d| matches!(
                        d.category, DeclarationCategory::Context | DeclarationCategory::ContextProtocol
                    )))
            })
    }

    /// Record a selected canonical path, never an unresolved source spelling.
    /// Repeated declaration passes are idempotent. Distinct explicit targets
    /// remain ambiguous; a later item cannot silently replace their evidence.
    pub(super) fn record_source_type_mount(&mut self, owner: &str, alias: &str, target: &str) {
        let binding = self.source_type_mounts.entry(owner.into()).or_default()
            .entry(alias.into()).or_insert_with(|| SourceMountBinding::Targets(BTreeSet::new()));
        if let SourceMountBinding::Targets(targets) = binding {
            targets.insert(target.into());
        }
    }

    /// Select the written type/namespace mount in its declaring lexical scope.
    /// A binding (including a blocked one) shadows outer bindings. A dotted
    /// file owner is not a lexical parent, and cycles never authorize a name.
    /// The selected path still requires ordinary declaration/visibility checks.
    pub fn source_mount_binding(&self, owner: &str, name: &str) -> Option<Option<&Text>> {
        // Source collection stores the anonymous unit at the empty path.
        // The output name can also be a real, unrelated inline module.
        let mut scope = owner;
        let mut visited = Set::new();
        loop {
            if !visited.insert(scope) { return Some(None); }
            if let Some(binding) = self.source_type_binding(scope, name) {
                return Some(binding);
            }
            scope = match self.lexical_type_parent(scope) {
                Some(Some(parent)) => parent,
                Some(None) => return Some(None),
                None => return None,
            };
        }
    }

    /// Context registry lookup receives a canonical mount selection, never a
    /// process-wide short-name alias. Missing members of a selected mount do
    /// not fall through to another declaration with the same leaf.
    pub(super) fn resolve_qualified_source_call(
        &self, parts: &[String], arity: usize,
    ) -> Option<(String, FunctionInfo)> {
        if parts.len() < 2 { return None; }
        let scope = self.lexical_type_scope();
        if let Some(binding) = self.source_mount_binding(scope, &parts[0]) {
            let target = binding?;
            let path = format!("{target}.{}", parts[1..].join("."));
            return self.resolve_source_value_export(&path, scope).ok().flatten()
                .filter(|(key, info)| {
                    if info.foreign_declaration.is_some() {
                        info.param_count == arity || self.ctx.arity_admits(key, info, arity)
                    } else {
                        info.id.0 != u32::MAX && info.param_count == arity
                    }
                });
        }
        self.ctx.resolve_qualified_dotted_call_in_scope(parts, arity, Some(scope))
    }

    /// A known value declaration contributes no binding in type position.
    /// Unknown, inaccessible and conflicting imports retain their refusal.
    pub(super) fn select_type_mount<'a>(
        &self, binding: &'a SourceMountBinding, owner: &str,
    ) -> Option<Option<&'a Text>> {
        let SourceMountBinding::Targets(targets) = binding else { return Some(None) };
        let mut selected = None;
        for target in targets {
            if self.source_export_candidates(target, Some(owner)).only_values() { continue; }
            if selected.is_some() { return Some(None); }
            selected = Some(target);
        }
        selected.map(Some)
    }

    /// Retain the import inputs of the actual lexical ancestors, including
    /// value and context names. A type-only binding map cannot identify a body
    /// whose same-spelled callable import was rebound to another module.
    pub(super) fn definition_lexical_scopes(
        &self, owner: &str,
    ) -> super::CodegenResult<verum_common::List<verum_ast::source_definition::LexicalScope>> {
        let mut result = verum_common::List::new();
        let mut visited = Set::new();
        let mut current = Some(owner);
        while let Some(owner) = current {
            if !visited.insert(owner) {
                return Err(super::CodegenError::new(super::CodegenErrorKind::InvalidSourceSignature(
                    "cyclic lexical scope in source definition identity".into(),
                )));
            }
            let named = self.source_type_mounts.get(&Text::from(owner));
            let source = self.source_export_scope(owner);
            let ordered: BTreeMap<_, _> = named.into_iter().flat_map(|names| names.iter()).collect();
            result.push(verum_ast::source_definition::LexicalScope {
                owner: owner.into(), known: named.is_some() || source.is_some(),
                named: ordered.into_iter().map(|(name, binding)| (name.clone(), match binding {
                    SourceMountBinding::Targets(targets) => Some(targets.iter().cloned().collect()),
                    SourceMountBinding::Blocked => None,
                })).collect(),
                globs: source.into_iter().flat_map(|scope| scope.lexical_globs.keys())
                    .map(|path| path.0.clone()).collect(),
            });
            current = self.lexical_type_parent(owner).flatten();
        }
        Ok(result)
    }

    /// Archive readers receive the declaration's selected type environment,
    /// not import syntax that would need a different module graph to resolve.
    /// Inline child modules (e.g. `core.base.iterator.Transducer`) inherit
    /// enclosing-module type declarations and mounts along `lexical_type_parent`
    /// without shadowing their own declarations or mounts (T5600).
    pub(super) fn declaration_source_type_bindings(
        &self,
        owner: &str,
    ) -> Option<verum_common::OrderedMap<Text, Option<Text>>> {
        let own = self.declaration_source_type_bindings_single(owner);
        let first_parent = self.lexical_type_parent(owner).flatten();
        if own.is_none() && first_parent.is_none() {
            return None;
        }
        let mut bindings = own.unwrap_or_default();
        if let Some(parent_start) = first_parent {
            let mut visited = HashSet::new();
            visited.insert(owner.to_string());
            let mut shadowed: HashSet<String> = HashSet::new();
            if let Some(exports) = self.source_export_scope(owner) {
                for (name, decls) in &exports.declarations {
                    if decls
                        .iter()
                        .any(|d| d.category.namespace() == DeclarationNamespace::Type)
                    {
                        shadowed.insert(name.clone());
                    }
                }
            }
            let mut current = Some(parent_start);
            let mut depth = 0usize;
            while let Some(parent) = current {
                depth += 1;
                if depth > 64 || !visited.insert(parent.to_string()) {
                    break;
                }
                if let Some(parent_exports) = self.source_export_scope(parent) {
                    for (name, decls) in &parent_exports.declarations {
                        let key = Text::from(name.as_str());
                        if bindings.contains_key(&key)
                            || shadowed.contains(name.as_str())
                            || self.type_name_to_id.contains_key(&format!("{owner}.{name}"))
                        {
                            continue;
                        }
                        let type_count = decls
                            .iter()
                            .filter(|d| d.category.namespace() == DeclarationNamespace::Type)
                            .count();
                        if type_count == 1 {
                            bindings.insert(key, Some(format!("{parent}.{name}").into()));
                        } else if type_count > 1 {
                            bindings.insert(key, None);
                        }
                    }
                }
                if let Some(parent_bindings) = self.declaration_source_type_bindings_single(parent)
                {
                    for (name, target) in parent_bindings {
                        if bindings.contains_key(&name)
                            || shadowed.contains(name.as_str())
                            || self.type_name_to_id.contains_key(&format!("{owner}.{name}"))
                        {
                            continue;
                        }
                        bindings.insert(name, target);
                    }
                }
                if let Some(parent_exports) = self.source_export_scope(parent) {
                    for (name, decls) in &parent_exports.declarations {
                        if decls
                            .iter()
                            .any(|d| d.category.namespace() == DeclarationNamespace::Type)
                        {
                            shadowed.insert(name.clone());
                        }
                    }
                }
                current = self.lexical_type_parent(parent).flatten();
            }
        }
        Some(bindings)
    }

    fn declaration_source_type_bindings_single(
        &self,
        owner: &str,
    ) -> Option<verum_common::OrderedMap<Text, Option<Text>>> {
        let owner_key = Text::from(owner);
        let named = self.source_type_mounts.get(&owner_key);
        let default_methods = self.default_method_type_bindings.get(&owner_key);
        if named.is_none() && default_methods.is_none() {
            return None;
        }
        let mut bindings: verum_common::OrderedMap<Text, Option<Text>> = named
            .into_iter()
            .flat_map(|entries| entries.iter())
            .filter_map(|(name, binding)| {
                let selected = self.select_type_mount(binding, owner)?;
                let canonical = selected.and_then(|target| {
                    let types = self.source_export_candidates_in(
                        target, Some(owner), Some(DeclarationNamespace::Type),
                    );
                    if types.inaccessible || types.unresolved { return None; }
                    if let Some(canonical) = types.nominal() { return Some(canonical.clone().into()); }
                    if !types.declarations.is_empty() { return None; }
                    let namespaces = self.source_export_candidates_in(
                        target, Some(owner), Some(DeclarationNamespace::Module),
                    );
                    if namespaces.inaccessible || namespaces.unresolved { return None; }
                    if namespaces.declarations.len() == 1 {
                        return namespaces.declarations.keys().next().cloned().map(Into::into);
                    }
                    if !namespaces.declarations.is_empty() { return None; }
                    // An unavailable declaration still has an exact selected
                    // import identity. Preserve it for completion/conflict
                    // checks; the reader must resolve it before using a type.
                    Some(target.clone())
                });
                Some((name.clone(), canonical))
            }).collect();

        if let Some(exports) = self.source_export_scope(owner) {
            let mut pending: Vec<_> = exports.lexical_globs.keys()
                .map(|path| path.select(self, owner).into_string()).collect();
            let mut visited = HashSet::new();
            let mut candidates = BTreeSet::new();
            while let Some(path) = pending.pop() {
                if !visited.insert(path.clone()) { continue; }
                let Some(scope) = self.source_export_scope(&path) else { continue };
                candidates.extend(scope.declarations.iter().filter(|(_, declarations)|
                    declarations.iter().any(|decl| decl.category.namespace() == DeclarationNamespace::Type))
                    .map(|(name, _)| name.clone()));
                candidates.extend(scope.named.keys().cloned());
                pending.extend(scope.globs.iter().map(|edge| edge.select(self, &path).into_string()));
                pending.extend(scope.public_children.iter().cloned());
            }
            for name in candidates {
                if bindings.contains_key(&Text::from(name.as_str()))
                    || self.type_name_to_id.contains_key(&format!("{owner}.{name}"))
                { continue; }
                if let Some(selected) = self.source_glob_type_path(&name, owner) {
                    bindings.insert(name.into(), selected.map(Into::into));
                }
            }
        }
        if let Some(globs) = self.bootstrap_glob_type_mounts.get(&owner_key) {
            for (name, target) in globs {
                if bindings.contains_key(name)
                    || self.type_name_to_id.contains_key(&format!("{owner}.{name}"))
                { continue; }
                bindings.insert(name.clone(), target.clone());
            }
        }
        if let Some(entries) = default_methods {
            for (name, target) in entries {
                bindings.entry(name.clone()).or_insert_with(|| target.clone());
            }
        }
        Some(bindings)
    }

    /// Publish the completed declaration pass without copying bodies or
    /// interpreting function IDs from another compilation unit.
    pub fn publish_source_exports(&mut self, index: &mut SourceExports) {
        let unit = std::mem::take(&mut self.source_exports);
        for (owner, exports) in unit.modules {
            index.merge_module(owner, exports);
        }
        for (written, targets) in unit.nominal_reexports {
            index.nominal_reexports.entry(written).or_default().extend(targets);
        }
    }

    /// Constructors are inline values. Their source-owned names, tags and
    /// payloads are transferable even when the defining unit has no bodies yet.
    pub fn declared_variant_constructors(&self) -> std::collections::BTreeMap<&str, &FunctionInfo> {
        self.source_exports.modules.values()
            .flat_map(|module| module.declarations.values().flatten())
            .filter_map(|declaration| {
                let key = declaration.target.as_str();
                let info = self.ctx.functions.get(key)?;
                info.variant_tag.map(|_| (key, info))
            })
            .collect()
    }

    /// Resolve external facades through their original source declarations.
    pub fn set_source_exports(&mut self, index: std::sync::Arc<SourceExports>) {
        for owner in index.modules.keys() {
            self.source_module_owners.declare(owner);
        }
        self.dependency_source_exports = Some(index);
    }

    fn source_export_scope(&self, owner: &str) -> Option<&ModuleExports> {
        self.source_exports.modules.get(owner).or_else(|| {
            self.dependency_source_exports.as_ref()?.modules.get(owner)
        })
    }

    /// Keep a public, qualified export edge without assigning a type ID or
    /// publishing a bare name. Resolution still checks the terminal owner and
    /// visibility, including for chains that cross several archive entries.
    pub fn retain_nominal_reexport(&mut self, written: &str, declared: &str) {
        if written == declared { return; }
        self.source_exports.nominal_reexports.entry(written.into())
            .or_default().insert(declared.into());
    }

    fn nominal_reexports<'a>(&'a self, path: &'a str) -> impl Iterator<Item = &'a Text> {
        let key = Text::from(path);
        self.source_exports.nominal_reexports.get(&key).into_iter().flatten()
            .chain(self.dependency_source_exports.as_ref()
                .and_then(|index| index.nominal_reexports.get(&key)).into_iter().flatten())
    }

    pub(super) fn record_inline_type_parent(&mut self, child: &str, parent: &str) {
        self.source_exports.modules.entry(child.to_owned()).or_default()
            .lexical_parents.insert(parent.to_owned());
    }

    /// `Some(None)` refuses conflicting lexical ownership; it never selects an
    /// arbitrary parent from a merged declaration graph.
    pub(super) fn lexical_type_parent(&self, owner: &str) -> Option<Option<&str>> {
        let parents = &self.source_export_scope(owner)?.lexical_parents;
        if parents.is_empty() { return None; }
        Some((parents.len() == 1).then(|| parents.first().unwrap().as_str()))
    }

    /// A mounted or forward-declared module may still be awaiting a body.
    /// This only establishes that the receiver exists. Method selection and
    /// visibility remain with the ordinary qualified lookup.
    pub(super) fn declared_receiver_namespace(&self, name: &str) -> bool {
        let mut scope = self.lexical_type_scope();
        if self.source_mount_binding(scope, name).is_some() || self.source_export_scope(name).is_some() {
            return true;
        }
        let mut visited = Set::new();
        while visited.insert(scope) {
            if self.source_export_scope(scope)
                .and_then(|exports| exports.declarations.get(name))
                .is_some_and(|items| items.iter().any(|item| item.category == DeclarationCategory::Namespace))
            {
                return true;
            }
            let Some(Some(parent)) = self.lexical_type_parent(scope) else { break };
            scope = parent;
        }
        false
    }

    /// A namespace binding requires its declaration in the parent and the loaded child scope.
    pub(super) fn declared_namespace_mount(&self, path: &str, consumer: &str) -> super::CodegenResult<bool> {
        let Some((owner, name)) = path.rsplit_once('.') else { return Ok(false) };
        let Some(parent) = self.source_export_scope(owner) else { return Ok(false) };
        let Some(declarations) = parent.declarations.get(name) else { return Ok(false) };
        let namespaces: Vec<_> = declarations.iter().filter(|declaration|
            declaration.category == DeclarationCategory::Namespace && declaration.target == path).collect();
        if namespaces.is_empty() || self.source_export_scope(path).is_none() { return Ok(false); }
        let visible = namespaces.iter().all(|declaration| {
            declaration.visibility.resolve_declared_scope(owner).is_ok_and(|policy| {
                policy.visible_from(owner.split('.'), consumer.split('.'))
            })
        });
        if !visible {
            return Err(super::CodegenError::new(super::CodegenErrorKind::InvalidSourceMount(vec![
                format!("module `{path}` is inaccessible from `{consumer}`"),
            ])));
        }
        Ok(true)
    }

    pub(super) fn collect_callable_exports(&mut self, owner: &str, items: &[Item]) {
        let exports = self.callable_scope(owner, items, true);
        self.source_callable_names.extend(exports.declarations.iter()
            .filter(|(_, declarations)| declarations.iter().any(|d| d.category == DeclarationCategory::Callable))
            .map(|(name, _)| name.clone()));
        self.source_exports.merge_module(owner.to_owned(), exports);
    }

    /// Use the same import syntax, declaration shadowing and cfg selection as
    /// a normal module. Inline owners are processed by the blanket work queue.
    pub(super) fn retain_companion_value_scope(
        &mut self, owner: &str, items: &[Item], prelude: Option<&str>,
    ) {
        let mut exports = self.callable_scope(owner, items, false);
        if let Some(path) = prelude {
            exports.mount_glob(WrittenMountPath(path.into()), GlobOrigin::ImplicitPrelude);
        }
        let mut named = Map::new();
        for item in items {
            let ItemKind::Mount(mount) = &item.kind else { continue };
            if !self.should_compile_item(item) { continue; }
            visit_named_mounts(&mount.tree, mount.alias.as_ref(), &mut |alias, written| {
                let binding = named.entry(Text::from(alias))
                    .or_insert_with(|| SourceMountBinding::Targets(BTreeSet::new()));
                if let SourceMountBinding::Targets(targets) = binding {
                    targets.insert(self.select_source_mount_path(&written, owner));
                }
            });
        }
        self.companion_value_scopes.insert(owner.into(), CompanionValueScope { named, exports });
    }

    fn companion_value_scope(&self, owner: &str) -> Option<&CompanionValueScope> {
        if self.ctx.lexical_source_module.as_deref() != Some(owner)
            || self.unit_module_paths.contains(owner)
        {
            return None;
        }
        self.companion_value_scopes.get_borrowed(owner)
    }

    fn callable_scope(&mut self, owner: &str, items: &[Item], publish_children: bool) -> ModuleExports {
        let mut exports = ModuleExports::default();
        for item in items {
            if !self.should_compile_item(item) {
                continue;
            }
            let mut declare = |name: &verum_ast::Ident, visibility: &verum_ast::Visibility, category| {
                exports.declare(&name.name, crate::module::qualify_module_name(owner, &name.name), category, visibility);
            };
            use DeclarationCategory::{Callable, Namespace, Type, Value};
            match &item.kind {
                ItemKind::Function(d) => declare(&d.name, &d.visibility, Callable),
                ItemKind::ExternBlock(block) => {
                    for function in &block.functions {
                        if self.cfg_evaluator.should_include(&function.attributes) {
                            declare(&function.name, &function.visibility, Callable);
                        }
                    }
                }
                ItemKind::Type(d) => {
                    let category = if matches!(&d.body, verum_ast::TypeDeclBody::Protocol(body) if body.is_context) {
                        DeclarationCategory::ContextProtocol
                    } else { Type };
                    declare(&d.name, &d.visibility, category);
                    if let verum_ast::TypeDeclBody::Variant(variants)
                        | verum_ast::TypeDeclBody::Inductive(variants) = &d.body
                    {
                        let parent = crate::module::qualify_module_name(owner, &d.name.name);
                        for variant in variants {
                            let name = variant.name.name.as_str();
                            exports.declare(name, format!("{parent}.{name}"), Callable, &d.visibility);
                        }
                    }
                }
                ItemKind::Protocol(d) => declare(&d.name, &d.visibility,
                    if d.is_context { DeclarationCategory::ContextProtocol } else { Type }),
                ItemKind::Const(d) => declare(&d.name, &d.visibility, Value),
                ItemKind::Static(d) => declare(&d.name, &d.visibility, Value),
                ItemKind::Context(d) => declare(&d.name, &d.visibility, DeclarationCategory::Context),
                ItemKind::ContextGroup(d) => declare(&d.name, &d.visibility, Value),
                ItemKind::Meta(d) => declare(&d.name, &d.visibility, Value),
                ItemKind::Predicate(d) => declare(&d.name, &d.visibility, Value),
                ItemKind::Theorem(d) | ItemKind::Lemma(d) | ItemKind::Corollary(d) => {
                    declare(&d.name, &d.visibility, Value);
                }
                ItemKind::Axiom(d) => declare(&d.name, &d.visibility, Value),
                ItemKind::Mount(mount) => {
                    for parts in Self::extract_glob_mount_paths(&mount.tree) {
                        let path = WrittenMountPath(parts.join(".").into());
                        if mount.visibility.is_public() {
                            exports.globs.insert(path.clone());
                        }
                        let origin = match (mount.span.is_empty(), path.0.as_str()) {
                            (true, verum_ast::prelude::IMPLICIT_PRELUDE) => GlobOrigin::ImplicitPrelude,
                            (true, "super") => GlobOrigin::ImplicitSiblings,
                            _ => GlobOrigin::Written,
                        };
                        exports.mount_glob(path, origin);
                    }
                    if !mount.visibility.is_public() {
                        continue;
                    }
                    visit_named_mounts(
                        &mount.tree,
                        mount.alias.as_ref(),
                        &mut |alias, target| {
                            let target = WrittenMountPath(target.into());
                            exports
                                .named
                                .entry(alias.to_owned())
                                .or_default()
                                .insert(target);
                        },
                    );
                }
                ItemKind::Module(module) => {
                    let name = module.name.name.as_str();
                    let child = crate::module::qualify_module_name(owner, name);
                    if child != owner {
                        exports.declare(name, child.clone(), Namespace, &module.visibility);
                    }
                    if let Some(items) = &module.items {
                        if publish_children {
                            self.collect_callable_exports(&child, items);
                        }
                        if module.visibility.is_public() {
                            exports.public_children.insert(child);
                        }
                    }
                }
                _ => {}
            }
        }
        exports
    }

    /// Constructors and foreign calls acquire a canonical callable identity
    /// during declaration registration, after target and ABI selection.
    pub(super) fn record_declared_callable(&mut self, owner: &str, name: &str, key: &str) {
        let Some(source) = self.source_exports.modules.get_mut(owner) else {
            return;
        };
        // Source discovery owns the declaration and its visibility; later
        // executable registration may only confirm that exact selected target.
        if source.declarations.get(name).is_some_and(|declarations| declarations.iter()
            .any(|d| d.target == key && d.category == DeclarationCategory::Callable))
        {
            self.source_callable_names.insert(name.to_owned());
        }
    }

    /// An implementation may precede its protocol body in bootstrap. Reserve
    /// the declared import target so its vtable row survives descriptor import.
    pub(super) fn implementation_protocol_id(
        &mut self,
        path: &verum_ast::Path,
        leaf: &str,
    ) -> super::CodegenResult<crate::types::TypeId> {
        use crate::types::{StringId, TypeDescriptor, TypeKind};
        let scope = self.lexical_type_scope();
        let written = self.declared_dyn_path(path);
        let key = Self::resolve_module_path_head_in_scope(&mount_path_parts(&written), scope)
            .map(|parts| parts.join("."))
            .unwrap_or(written);
        let selected = if key == leaf
            && let Some(glob) = self.source_glob_type_id(leaf, scope)
        {
            Some(glob.ok_or_else(|| {
                super::CodegenError::with_span(
                    super::CodegenErrorKind::TypeInference(format!(
                        "no unique visible protocol for `{leaf}`"
                    )),
                    path.span,
                )
            })?)
        } else {
            self.source_export_type_id(&key, scope)
                .or_else(|| self.type_name_to_id.get(&key).copied())
        };
        if let Some(id) = selected {
            if self
                .type_by_id(id)
                .is_some_and(|decl| decl.kind != TypeKind::Protocol)
            {
                return Err(super::CodegenError::with_span(
                    super::CodegenErrorKind::TypeInference(format!(
                        "implementation target `{key}` is not a protocol"
                    )),
                    path.span,
                ));
            }
            return Ok(id);
        }
        let (module, name) = key
            .rsplit_once('.')
            .map_or((None, key.as_str()), |(m, n)| (Some(m), n));
        let id = self.alloc_user_type_id();
        let name = StringId(self.ctx.intern_string_raw(name));
        let origin_module = module.map(|name| StringId(self.ctx.intern_string_raw(name)));
        self.push_type_descriptor(TypeDescriptor {
            id,
            name,
            kind: TypeKind::Protocol,
            origin_module,
            ..Default::default()
        });
        self.type_name_to_id.insert(key, id);
        Ok(id)
    }

    pub(super) fn source_value_mount(
        &self,
        path: &str,
        alias: &str,
    ) -> Option<String> {
        let (owner, name) = path.rsplit_once('.')?;
        let Some(source) = self.source_export_scope(owner) else {
            return (self.type_name_to_id.contains_key(path)
                || self.archive_variants.by_mount.get_borrowed(path).is_some())
                .then(|| path.to_owned());
        };
        // A bare constant is evidence of a value-name collision, never
        // authority to answer a qualified import. Resolve the written
        // owner even when the imported binding is never read.
        let named_value = source.declarations.contains_key(name) || source.named.contains_key(name)
            || self.ctx.functions.get(name).is_some_and(|info| info.is_const)
            || [name, alias].into_iter().any(|leaf| {
                self.source_callable_names.contains(leaf)
                    || self.ctx.functions.get(leaf).is_some_and(|info| {
                        info.variant_tag.is_some()
                            || info.has_source_body
                                && info.parent_type_name.is_none()
                                && !info.is_const
                                && info.param_names.first().is_none_or(|first| first != "self")
                    })
            });
        named_value.then(|| path.to_owned())
    }

    /// Archive-only dependencies have a shared executable registry for functions,
    /// constants and nominal constructors. Mirror the source namespaces here:
    /// the type declaration (including visibility) owns a nominal constructor.
    fn archive_value_category(&self, path: &str) -> Option<DeclarationCategory> {
        let function = self.ctx.lookup_qualified_function(path)?;
        if function.nominal_constructor_type().is_some() { return None; }
        Some(if function.is_const { DeclarationCategory::Value } else { DeclarationCategory::Callable })
    }

    /// Classify reachable declarations without selecting a precedence tier.
    /// This finite, cycle-safe inventory distinguishes a valid other-namespace
    /// export from an unresolved named re-export. Selection still happens below.
    fn export_namespaces(&self, path: &str) -> BTreeSet<DeclarationNamespace> {
        let mut found = BTreeSet::new();
        let mut pending = vec![(path.to_owned(), true, false)];
        let mut visited = HashSet::new();
        while let Some((path, include_declarations, type_only)) = pending.pop() {
            if !visited.insert((path.clone(), include_declarations, type_only)) { continue; }
            let Some((owner, name)) = path.rsplit_once('.') else { continue };
            let Some(source) = self.source_export_scope(owner) else {
                // A public mount may denote only a value. Its existence cannot
                // establish a type or mask an unresolved named re-export.
                pending.extend(self.nominal_reexports(&path).map(|target| (target.to_string(), true, true)));
                if self.type_name_to_id.get(&path).and_then(|id| self.type_by_id(*id))
                    .and_then(|ty| self.type_declaration_identity(ty)).is_some_and(|key| key.as_str() == path)
                { found.insert(DeclarationNamespace::Type); }
                if !type_only && self.archive_value_category(&path).is_some() { found.insert(DeclarationNamespace::Value); }
                continue;
            };
            if include_declarations && let Some(declarations) = source.declarations.get(name) {
                found.extend(declarations.iter().filter(|declaration|
                    declaration.category != DeclarationCategory::Namespace
                        || self.source_export_scope(&declaration.target).is_some())
                    .map(|declaration| declaration.category.namespace())
                    .filter(|namespace| !type_only || *namespace == DeclarationNamespace::Type));
            }
            if let Some(targets) = source.named.get(name) {
                pending.extend(targets.iter().map(|target| (target.select(self, owner).into_string(), true, type_only)));
            }
            pending.extend(source.globs.iter()
                .map(|module| (format!("{}.{name}", module.select(self, owner)), true, type_only)));
            pending.extend(source.public_children.iter().map(|child| (format!("{child}.{name}"), false, type_only)));
        }
        found
    }

    fn is_builtin_primitive_type_export(owner: &str, name: &str) -> bool {
        matches!(owner, "core.base" | "core.base.primitives")
            && name.starts_with(|c: char| c.is_ascii_uppercase())
            && verum_common::well_known_types::type_names::is_primitive_value_type(name)
    }

    pub(super) fn resolve_source_type_export(&self, path: &str, consumer: &str) -> Option<String> {
        let candidates = self.source_export_candidates_in(
            path,
            Some(consumer),
            Some(DeclarationNamespace::Type),
        );
        if candidates.inaccessible {
            return None;
        }
        candidates.nominal().cloned()
    }

    fn source_export_candidates(&self, path: &str, consumer: Option<&str>) -> ExportCandidates {
        self.source_export_candidates_in(path, consumer, None)
    }

    /// Precedence is local to the requested namespace. A declared value cannot
    /// hide a type re-export, and a named value import cannot hide a type glob.
    /// The worklist retains cycle detection; its per-query category inventory
    /// cannot become a stale cross-unit resolution cache.
    fn source_export_candidates_in(
        &self, path: &str, consumer: Option<&str>, namespace: Option<DeclarationNamespace>,
    ) -> ExportCandidates {
        let root = path;
        let mut found = ExportCandidates::default();
        let mut pending: Vec<_> = [DeclarationNamespace::Type, DeclarationNamespace::Value, DeclarationNamespace::Module]
            .into_iter().filter(|candidate| namespace.is_none_or(|ns| ns == *candidate))
            .map(|ns| (path.to_owned(), true, ns)).collect();
        let mut visited = HashSet::new();
        let mut categories = HashMap::<String, BTreeSet<DeclarationNamespace>>::new();
        while let Some((path, include_declarations, namespace)) = pending.pop() {
            if !visited.insert((path.clone(), include_declarations, namespace)) { continue; }
            let Some((owner, name)) = path.rsplit_once('.') else { continue };
            let Some(source) = self.source_export_scope(owner) else {
                if namespace == DeclarationNamespace::Type {
                    pending.extend(self.nominal_reexports(&path)
                        .map(|target| (target.to_string(), true, namespace)));
                }
                if namespace == DeclarationNamespace::Type
                    && let Some(id) = self.type_name_to_id.get(&path)
                    && let Some(descriptor) = self.type_by_id(*id)
                    && self.type_declaration_identity(descriptor).is_some_and(|identity| identity.as_str() == path)
                {
                    if let Some(consumer) = consumer {
                        use crate::types::Visibility;
                        let visible = match descriptor.visibility {
                            Visibility::Public => true,
                            Visibility::Cog => path == root && owner.split('.').next() == consumer.split('.').next(),
                            Visibility::Private => path == root && owner == consumer,
                        };
                        if !visible { found.inaccessible = true; continue; }
                    }
                    found.insert(path, DeclarationCategory::Type);
                } else if namespace == DeclarationNamespace::Value
                    && let Some(category) = self.archive_value_category(&path)
                {
                    found.insert(path, category);
                }
                continue;
            };
            let declarations: Vec<_> = source.declarations.get(name).into_iter().flatten()
                .filter(|declaration| include_declarations && declaration.category.namespace() == namespace).collect();
            if !declarations.is_empty() {
                for declaration in declarations {
                    let visible = if path != root {
                        declaration.visibility.is_public()
                    } else if let Some(consumer) = consumer {
                        declaration.visibility.resolve_declared_scope(owner).is_ok_and(|policy|
                            policy.visible_from(owner.split('.'), consumer.split('.')))
                    } else { true };
                    if !visible { found.inaccessible = true; continue; }
                    if declaration.category == DeclarationCategory::Namespace
                        && self.source_export_scope(&declaration.target).is_none()
                    { continue; }
                    found.insert(declaration.target.clone(), declaration.category);
                }
                continue;
            }
            let mut named_selected = false;
            if let Some(targets) = source.named.get(name) {
                for target in targets {
                    let target = target.select(self, owner).into_string();
                    let exported = categories.entry(target.clone()).or_insert_with(|| self.export_namespaces(&target));
                    if exported.contains(&namespace) {
                        pending.push((target, true, namespace));
                        named_selected = true;
                    } else if exported.is_empty() {
                        // An unresolved explicit target is not evidence that
                        // it occupies some different namespace.
                        found.unresolved = true;
                        named_selected = true;
                    }
                }
            }
            if named_selected { continue; }
            pending.extend(source.globs.iter()
                .map(|module| (format!("{}.{name}", module.select(self, owner)), true, namespace)));
            pending.extend(source.public_children.iter().map(|child| (format!("{child}.{name}"), false, namespace)));
        }
        found
    }

    /// A lexical wildcard has lower precedence than a declaration or a named
    /// import. A populated but ambiguous export must block the bare-name path.
    pub(super) fn source_glob_type_id(
        &self,
        name: &str,
        scope: &str,
    ) -> Option<Option<crate::types::TypeId>> {
        self.source_glob_type_path(name, scope)
            .map(|selected| selected.and_then(|canonical| self.type_name_to_id.get(&canonical).copied()))
    }

    /// Preserve the selected declaration path before lowering it to a local
    /// TypeId; archives need this identity independently of descriptor slots.
    fn source_glob_type_path(&self, name: &str, scope: &str) -> Option<Option<String>> {
        if name.contains('.') {
            return None;
        }
        let roots = &self
            .source_exports
            .modules
            .get(scope)?
            .lexical_globs;
        for rank in GlobOrigin::LOOKUP {
            let mut found = None;
            let mut inaccessible = false;
            for (root, origin) in roots {
                if *origin != rank { continue; }
                let path = format!("{}.{name}", root.select(self, scope));
                let candidates = self.source_export_candidates_in(&path, Some(scope), Some(DeclarationNamespace::Type));
                if candidates.unresolved { return Some(None); }
                inaccessible |= candidates.inaccessible;
                if candidates.declarations.is_empty() || candidates.only_values() {
                    continue;
                }
                let Some(nominal) = candidates.nominal() else { return Some(None); };
                if found.as_ref().is_some_and(|other| other != nominal) {
                    return Some(None);
                }
                found = Some(nominal.clone());
            }
            // Only a genuinely absent name can fall through to a lower rank.
            if found.is_some() || inaccessible { return Some(found); }
        }
        None
    }

    pub(super) fn source_export_type_id(
        &self,
        path: &str,
        scope: &str,
    ) -> Option<crate::types::TypeId> {
        let selected = self.select_source_mount_path(path, scope);
        self.canonical_source_export_type_id(&selected, scope)
    }

    /// Resolve an already selected canonical path without rewriting its owner.
    pub(super) fn canonical_source_export_type_id(
        &self,
        path: &str,
        scope: &str,
    ) -> Option<crate::types::TypeId> {
        let (owner, name) = path.rsplit_once('.')?;
        // The language's reserved sums exist before their source bundle is
        // baked. Once a source scope or descriptor exists, its declaration and
        // visibility are authoritative; this cannot override a refusal.
        if let Some(id) = Self::canonical_sum_type_id(owner, name)
            && self.source_export_scope(owner).is_none()
            && self.type_by_id(id).is_none()
            && self.type_name_to_id.get(path).is_none_or(|selected| *selected == id)
        {
            return Some(id);
        }
        let mut consumer = scope;
        loop {
            let candidates = self.source_export_candidates_in(path, Some(consumer), Some(DeclarationNamespace::Type));
            if !candidates.inaccessible {
                return self.type_name_to_id.get(candidates.nominal()?).copied();
            }
            // Inline lexical children share their enclosing declaration scope;
            // dotted module names in separate files do not grant that access.
            consumer = self.lexical_type_parent(consumer)??;
        }
    }

    pub(super) fn resolve_source_value_export(
        &self, path: &str, consumer: &str,
    ) -> Result<Option<(String, FunctionInfo)>, String> {
        self.resolve_source_value_export_ref(path, consumer)
            .map(|selected| selected.map(|selected| (selected.key, selected.function.clone())))
    }

    /// Resolve a re-exported or direct callable path to its canonical declaring
    /// callable target(s) during bootstrap dependency import.
    pub(super) fn bootstrap_value_export_targets(
        &self,
        path: &str,
        consumer: &str,
    ) -> Vec<String> {
        let candidates = self.source_export_candidates_in(
            path,
            Some(consumer),
            Some(DeclarationNamespace::Value),
        );
        if candidates.inaccessible || candidates.unresolved {
            return Vec::new();
        }
        candidates
            .declarations
            .into_iter()
            .filter_map(|(target, kinds)| {
                (kinds.contains(&DeclarationCategory::Callable)
                    || kinds.contains(&DeclarationCategory::Value))
                    .then_some(target)
            })
            .collect()
    }

    fn source_value_declaration<'a>(
        &'a self, key: &str, kinds: &BTreeSet<DeclarationCategory>,
    ) -> Option<SourceValueSelection<'a>> {
        let function = self.ctx.lookup_function(key)?;
        let kind = if kinds.contains(&DeclarationCategory::Callable) {
            if function.variant_tag.is_some() { SourceValueKind::Constructor }
            else { SourceValueKind::Callable }
        } else if kinds.contains(&DeclarationCategory::Value) && function.is_const {
            SourceValueKind::Value
        } else {
            return None;
        };
        Some(SourceValueSelection { key: key.to_owned(), function, kind })
    }

    /// Use the live declaration for call-site queries; registration callers
    /// explicitly take their own snapshot through resolve_source_value_export.
    fn resolve_source_value_export_ref(
        &self, path: &str, consumer: &str,
    ) -> Result<Option<SourceValueSelection<'_>>, String> {
        let mut scope = consumer;
        let candidates = loop {
            let candidates = self.source_export_candidates_in(path, Some(scope), Some(DeclarationNamespace::Value));
            if !candidates.inaccessible { break candidates; }
            let Some(Some(parent)) = self.lexical_type_parent(scope) else {
                return Err(format!("callable mount `{path}` is inaccessible from `{consumer}`"));
            };
            scope = parent;
        };
        if candidates.unresolved {
            return Err(format!("unresolved callable re-export for mount `{path}`"));
        }
        if let Some((owner, _)) = path.rsplit_once('.')
            && self.source_export_scope(owner).is_none()
            && let Some(entries) = self.archive_variants.by_mount.get_borrowed(path)
        {
            use crate::types::Visibility;
            let mut accessible = entries.iter().filter(|entry| match entry.visibility {
                Visibility::Public => true,
                Visibility::Cog => owner.split('.').next() == consumer.split('.').next(),
                Visibility::Private => owner == consumer,
            });
            if let Some(entry) = accessible.next() {
                if accessible.next().is_some() || !candidates.declarations.is_empty() {
                    return Err(format!("ambiguous constructor mount `{path}`"));
                }
                return Ok(Some(SourceValueSelection {
                    key: entry.key.to_string(), function: &entry.function, kind: SourceValueKind::Constructor,
                }));
            }
            if candidates.declarations.is_empty() {
                return Err(format!("constructor mount `{path}` is inaccessible from `{consumer}`"));
            }
        }
        if candidates.declarations.len() > 1 {
            return Err(format!("ambiguous callable mount `{path}`: {}",
                candidates.declarations.keys().cloned().collect::<Vec<_>>().join(", ")));
        }
        if let Some((key, kinds)) = candidates.declarations.first_key_value() {
            if let Some(selected) = self.source_value_declaration(key, kinds) {
                return Ok(Some(selected));
            }
            if !kinds.contains(&DeclarationCategory::Callable) { return Ok(None); }
        } else {
            // A nominal constructor is available only when no source value
            // declaration occupies this name. A private function cannot borrow
            // a public same-named type's visibility through this path.
            let nominal = self.source_export_candidates_in(path, Some(scope), Some(DeclarationNamespace::Type));
            if nominal.inaccessible { return Err(format!("type mount `{path}` is inaccessible from `{consumer}`")); }
            if nominal.declarations.len() > 1 {
                return Err(format!("ambiguous type mount `{path}`: {}",
                    nominal.declarations.keys().cloned().collect::<Vec<_>>().join(", ")));
            }
            if let Some(key) = nominal.nominal() {
                let Some(ty) = self.type_name_to_id.get(key).and_then(|id| self.type_by_id(*id)) else {
                    return Ok(None);
                };
                if !ty.exports_value_constructor() { return Ok(None); }
                let Some(function) = self.ctx.lookup_qualified_function(key) else { return Ok(None); };
                if function.nominal_constructor_type() != Some(ty.id) {
                    return Err(format!("constructor for mount `{path}` does not belong to `{key}`"));
                }
                return Ok(Some(SourceValueSelection {
                    key: key.clone(), function, kind: SourceValueKind::NominalConstructor,
                }));
            }
            if !nominal.declarations.is_empty() { return Ok(None); }
            let namespace = self.source_export_candidates_in(path, Some(scope), Some(DeclarationNamespace::Module));
            if !namespace.declarations.is_empty() && !namespace.inaccessible { return Ok(None); }
            // Language primitive value types (`Bool`, `Int`, `Float`, `Char`, ...)
            // are built-in types without a `type` declaration in `core.base`,
            // so `mount core.base.{Bool, Int, Float}` is a valid type mount
            // (producing no callable binding) even when another module declares
            // a same-named sum variant (e.g. `core.base.data.Data.{Bool,Int,Float}`).
            if let Some((owner, name)) = path.rsplit_once('.')
                && Self::is_builtin_primitive_type_export(owner, name)
            {
                return Ok(None);
            }
        }
        Err(format!("no callable declaration for mount `{path}`"))
    }

    /// Resolve a value import in the body owner's namespace. The mount
    /// inventory is shared with type lookup, but a value binding is not a type
    /// binding. Missing, private and conflicting declarations cannot supply an
    /// ambient builtin or another source unit's same-named function.
    pub(super) fn source_mounted_function(
        &self, name: &str, arity: usize,
    ) -> Option<super::CodegenResult<&FunctionInfo>> {
        self.source_mounted_value(name).map(|selected| selected.map(|selected|
            self.ctx.lookup_function_with_arity(&selected.key, arity).unwrap_or(selected.function)))
    }

    /// A function used as a value has no call-site arity. Retain the selected
    /// source binding before a callable context can choose an overload.
    pub(super) fn source_mounted_value(
        &self, name: &str,
    ) -> Option<super::CodegenResult<SourceValueSelection<'_>>> {
        let owner = self.lexical_type_scope();
        let Some(binding) = self.named_value_binding(owner, name) else {
            return self.source_glob_value(name, owner);
        };
        let invalid = |message: String| super::CodegenError::new(
            super::CodegenErrorKind::InvalidSourceMount([message].into_iter().collect()));
        let SourceMountBinding::Targets(targets) = binding else {
            return Some(Err(invalid(format!("conflicting callable binding `{name}` in `{owner}`"))));
        };
        let mut candidates = Vec::new();
        for path in targets {
            match self.resolve_source_value_export_ref(path, owner) {
                Ok(Some(candidate)) => candidates.push(candidate),
                Ok(None) => {}
                Err(message) => {
                    let detail = if path.as_str().rsplit('.').next() == Some(name) {
                        message
                    } else {
                        format!("{message} (mounted as `{name}`)")
                    };
                    return Some(Err(invalid(detail)));
                }
            }
        }
        // Separate named mounts may bind a type and a value under one name.
        // The type contributes its constructor only in the absence of a value.
        let has_value = candidates.iter().any(|c| c.kind != SourceValueKind::NominalConstructor);
        let mut candidates = candidates.into_iter().filter(|c| !has_value || c.kind != SourceValueKind::NominalConstructor);
        let Some(selected) = candidates.next() else { return self.source_glob_value(name, owner); };
        if candidates.any(|c| c.key != selected.key || c.kind != selected.kind) {
            return Some(Err(invalid(format!("ambiguous callable binding `{name}` in `{owner}`"))));
        }
        Some(Ok(selected))
    }

    /// A mounted data read must retain the selected declaration through type
    /// inference and emission, even if a different dependency owns the bare key.
    pub(super) fn mounted_data_value(&self, name: &str) -> super::CodegenResult<Option<&FunctionInfo>> {
        use crate::types::TypeRef;
        let Some(selected) = self.source_mounted_value(name).transpose()? else { return Ok(None); };
        let function = selected.function;
        let valid = match selected.kind {
            SourceValueKind::Constructor if function.param_count == 0 => function.variant_tag.is_some(),
            SourceValueKind::Callable | SourceValueKind::Constructor => return Ok(None),
            SourceValueKind::Value => function.is_const && function.variant_tag.is_none(),
            SourceValueKind::NominalConstructor => function.nominal_constructor_type()
                .and_then(|id| self.type_by_id(id)).is_some_and(|ty| {
                    ty.fields.is_empty() && ty.type_params.is_empty()
                        && matches!(&function.callable_signature,
                            Some(TypeRef::Function { is_async: false, params, return_type, contexts })
                                if params.is_empty() && contexts.is_empty()
                                    && **return_type == TypeRef::Concrete(ty.id))
                }),
        };
        if !valid || function.param_count != 0 || function.is_async || function.is_generator {
            return Err(super::CodegenError::new(super::CodegenErrorKind::InvalidSourceSignature(
                format!("invalid mounted value declaration for `{}`", selected.key))));
        }
        Ok(Some(function))
    }

    /// Resolve canonical value export targets for a bare name visible in `owner`
    /// via explicit named mounts, written globs, or the implicit prelude.
    /// Used by bootstrap import to pull free functions called from inherited
    /// protocol default bodies (e.g. `core.prelude.assert` -> `core.base.panic.assert`).
    pub(super) fn bootstrap_scope_value_targets(&self, owner: &str, name: &str) -> Vec<String> {
        if name.contains('.') {
            return Vec::new();
        }
        let mut results = Vec::new();
        if let Some(SourceMountBinding::Targets(targets)) = self
            .source_type_mounts
            .get(&Text::from(owner))
            .and_then(|bindings| bindings.get(&Text::from(name)))
        {
            for path in targets {
                for target in self.bootstrap_value_export_targets(path, owner) {
                    if !results.contains(&target) {
                        results.push(target);
                    }
                }
            }
            if !results.is_empty() {
                return results;
            }
        }
        let Some(scope) = self.source_export_scope(owner) else {
            return results;
        };
        if scope.declarations.get(name).is_some_and(|declarations| {
            declarations
                .iter()
                .any(|d| d.category.namespace() == DeclarationNamespace::Value)
        }) {
            return results;
        }
        for rank in GlobOrigin::LOOKUP {
            for (root, origin) in &scope.lexical_globs {
                if *origin != rank {
                    continue;
                }
                let path = format!("{}.{name}", root.select(self, owner));
                for target in self.bootstrap_value_export_targets(&path, owner) {
                    if !results.contains(&target) {
                        results.push(target);
                    }
                }
            }
            if !results.is_empty() {
                break;
            }
        }
        results
    }

    fn named_value_binding(&self, owner: &str, name: &str) -> Option<&SourceMountBinding> {
        match self.companion_value_scope(owner) {
            Some(scope) => scope.named.get_borrowed(name),
            None => self.source_type_mounts.get_borrowed(owner)
                .and_then(|bindings| bindings.get_borrowed(name)),
        }
    }

    /// Static cells are not callable descriptors. Identify the declaration
    /// using the same mount precedence and visibility as other values before
    /// consulting its storage slot. Never select a dependency by a bare key.
    pub(super) fn initializer_static_slot(&self, name: &str) -> super::CodegenResult<Option<u16>> {
        let owner = self.lexical_type_scope();
        let slots = &self.ctx.thread_local_vars;
        if let Some(&slot) = slots.get(&crate::module::qualify_module_name(owner, name))
            && matches!(self.static_cell_types.get(&slot),
                Some(super::StaticCellType::Source { owner: declared, .. }) if declared == owner)
        {
            return Ok(Some(slot));
        }
        if self.module_constant_bindings.get(&(owner.into(), name.into())).is_some()
            || self.ctx.lookup_declared_function(name).is_some()
        {
            return Ok(None);
        }
        if let Some(binding) = self.named_value_binding(owner, name) {
            let SourceMountBinding::Targets(targets) = binding else { return Ok(None); };
            let mut selected = None;
            for path in targets {
                let candidates = self.source_export_candidates_in(path, Some(owner), Some(DeclarationNamespace::Value));
                if candidates.unresolved || candidates.inaccessible { return Ok(None); }
                for (key, _) in candidates.declarations {
                    if selected.as_ref().is_some_and(|other| other != &key) {
                        return Err(super::CodegenError::new(super::CodegenErrorKind::InvalidSourceMount(
                            vec![format!("ambiguous value binding '{name}' in '{owner}'")])));
                    }
                    selected = Some(key);
                }
            }
            if let Some(key) = selected { return Ok(slots.get(&key).copied()); }
        }
        if !slots.contains_key(name) { return Ok(None); }
        Ok(self.source_glob_declaration(name, owner).transpose()?
            .and_then(|(key, _)| slots.get(&key).copied()))
    }

    fn source_glob_value(
        &self, name: &str, owner: &str,
    ) -> Option<super::CodegenResult<SourceValueSelection<'_>>> {
        let (key, kinds) = match self.source_glob_declaration(name, owner)? {
            Ok(found) => found,
            Err(error) => return Some(Err(error)),
        };
        self.source_value_declaration(&key, &kinds).map(Ok).or_else(||
            kinds.contains(&DeclarationCategory::Callable).then(|| Err(super::CodegenError::new(
                super::CodegenErrorKind::InvalidSourceMount(vec![
                    format!("unlinked wildcard value `{name}` in `{owner}`")
                ])))))
    }

    fn source_glob_declaration(
        &self, name: &str, owner: &str,
    ) -> Option<super::CodegenResult<(String, BTreeSet<DeclarationCategory>)>> {
        let scope = self.companion_value_scope(owner).map(|scope| &scope.exports)
            .or_else(|| self.source_export_scope(owner))?;
        if name.contains('.') || scope.lexical_globs.is_empty()
            || scope.declarations.get(name).is_some_and(|declarations| declarations.iter()
                .any(|d| d.category.namespace() == DeclarationNamespace::Value))
        {
            return None;
        }
        let invalid = |reason: &str| super::CodegenError::new(
            super::CodegenErrorKind::InvalidSourceMount(vec![
                format!("{reason} wildcard value `{name}` in `{owner}`")
            ]));
        for rank in GlobOrigin::LOOKUP {
            let mut found = BTreeMap::<String, BTreeSet<DeclarationCategory>>::new();
            let mut inaccessible = false;
            for (root, origin) in &scope.lexical_globs {
                if *origin != rank { continue; }
                let path = format!("{}.{name}", root.select(self, owner));
                let candidates = self.source_export_candidates_in(&path, Some(owner), Some(DeclarationNamespace::Value));
                if candidates.unresolved { return Some(Err(invalid("unresolved"))); }
                inaccessible |= candidates.inaccessible;
                for (key, kinds) in candidates.declarations {
                    found.entry(key).or_default().extend(kinds);
                }
            }
            if found.len() > 1 {
                let names = found.keys().cloned().collect::<Vec<_>>().join(", ");
                return Some(Err(super::CodegenError::new(super::CodegenErrorKind::InvalidSourceMount(
                    vec![format!("ambiguous wildcard value `{name}` in `{owner}`: {names}")]))));
            }
            if let Some(selected) = found.into_iter().next() {
                return Some(Ok(selected));
            }
            if inaccessible { return Some(Err(invalid("inaccessible"))); }
        }
        None
    }
}
