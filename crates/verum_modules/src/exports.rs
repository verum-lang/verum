//! Export management for modules.
//!
//! Tracks what items are exported by each module and handles re-exports.
//! Re-exports make internal items available through a different path using
//! `public import internal.Item` or `public import internal.Item as PublicName`.
//! Re-exported types preserve their refinements across module boundaries.

use crate::error::{ModuleError, ModuleResult};
use crate::path::ModuleId;
use crate::refinement_info::{RefinementContract, RefinementInfo};
use serde::{Deserialize, Serialize};
use verum_ast::{Span, Visibility};
use verum_common::{List, Map, Maybe, Shared, Text};

/// An item exported by a module.
/// Includes refinement and contract information for cross-module verification.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ExportedItem {
    /// Name of the exported item
    pub name: Text,
    /// Kind of item (function, type, module, etc.)
    pub kind: ExportKind,
    /// Visibility level
    pub visibility: Visibility,
    /// Source module (might differ from exporting module for re-exports)
    pub source_module: ModuleId,
    /// Original name (before renaming, if any)
    pub original_name: Option<Text>,
    /// Span in the exporting module
    pub span: Span,
    /// Refinement type information (for refined types like Int{> 0}).
    /// When a type with refinements is exported, the refinement becomes
    /// part of the public API contract and is preserved across module
    /// boundaries including through re-exports.
    pub refinement: Maybe<RefinementInfo>,
    /// Visibility of the refinement predicate (can differ from type visibility).
    /// Public predicates are reusable, internal are crate-only, private are
    /// implementation details. Validation responsibility: exporting module
    /// validates refinements; importing module trusts them.
    pub predicate_visibility: Visibility,
    /// Design-by-Contract predicates for cross-module verification.
    /// Contains @requires, @ensures, @invariant clauses extracted from
    /// function/type declarations. Used for SMT-based verification at
    /// module boundaries.
    pub contract: Maybe<RefinementContract>,
}

impl ExportedItem {
    pub fn new(
        name: impl Into<Text>,
        kind: ExportKind,
        visibility: Visibility,
        source_module: ModuleId,
        span: Span,
    ) -> Self {
        Self {
            name: name.into(),
            kind,
            predicate_visibility: visibility.clone(),
            visibility,
            source_module,
            original_name: None,
            span,
            refinement: Maybe::None,
            contract: Maybe::None,
        }
    }

    /// Create a re-exported item with renaming
    pub fn with_rename(
        name: impl Into<Text>,
        original_name: impl Into<Text>,
        kind: ExportKind,
        visibility: Visibility,
        source_module: ModuleId,
        span: Span,
    ) -> Self {
        Self {
            name: name.into(),
            kind,
            predicate_visibility: visibility.clone(),
            visibility,
            source_module,
            original_name: Some(original_name.into()),
            span,
            refinement: Maybe::None,
            contract: Maybe::None,
        }
    }

    /// Check if this is a re-export
    pub fn is_reexport(&self) -> bool {
        self.original_name.is_some()
    }

    /// Get the effective name (used for lookups)
    pub fn effective_name(&self) -> &Text {
        &self.name
    }

    /// Create an exported item with refinement information.
    /// Refinements are preserved across module boundaries and re-exports.
    pub fn with_refinement(
        mut self,
        refinement: RefinementInfo,
        predicate_visibility: Visibility,
    ) -> Self {
        self.refinement = Maybe::Some(refinement);
        self.predicate_visibility = predicate_visibility;
        self
    }

    /// Check if this item has a refinement
    pub fn has_refinement(&self) -> bool {
        matches!(self.refinement, Maybe::Some(_))
    }

    /// Get the refinement info if present
    pub fn get_refinement(&self) -> Maybe<&RefinementInfo> {
        self.refinement.as_ref()
    }

    /// Check if the refinement predicate is accessible from a given module.
    /// Uses the standard five-level visibility system for predicate access.
    pub fn is_predicate_accessible(
        &self,
        from_module: &crate::path::ModulePath,
        module_path: &crate::path::ModulePath,
    ) -> bool {
        // Use the same visibility checking logic as for items
        match &self.predicate_visibility {
            Visibility::Public => true,
            Visibility::PublicCrate => {
                module_path.segments().first() == from_module.segments().first()
            }
            Visibility::PublicSuper => match module_path.parent() {
                Some(parent) => &parent == from_module,
                None => false,
            },
            Visibility::PublicIn(path) => {
                let path_str = path
                    .segments
                    .iter()
                    .filter_map(|seg| match seg {
                        verum_ast::ty::PathSegment::Name(ident) => Some(ident.name.as_str()),
                        _ => None,
                    })
                    .collect::<Vec<_>>()
                    .join(".");
                let target_path = crate::path::ModulePath::from_str(&path_str);
                target_path.is_prefix_of(from_module) || from_module == &target_path
            }
            Visibility::Private | Visibility::Internal | Visibility::Protected => {
                module_path == from_module
            }
        }
    }

    /// Add Design-by-Contract predicates (@requires/@ensures/@invariant)
    /// for cross-module SMT verification.
    pub fn with_contract(mut self, contract: RefinementContract) -> Self {
        self.contract = Maybe::Some(contract);
        self
    }

    /// Check if this item has a contract
    pub fn has_contract(&self) -> bool {
        matches!(self.contract, Maybe::Some(_))
    }

    /// Get the contract if present
    pub fn get_contract(&self) -> Maybe<&RefinementContract> {
        self.contract.as_ref()
    }

    /// Check if contract predicates need runtime verification
    pub fn needs_runtime_contract_check(&self) -> bool {
        match &self.contract {
            Maybe::Some(c) => c.status.needs_runtime_check(),
            Maybe::None => false,
        }
    }
}

/// The kind of exported item.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ExportKind {
    /// Function or method
    Function,
    /// Type definition
    Type,
    /// Protocol (trait)
    Protocol,
    /// Module
    Module,
    /// Constant
    Const,
    /// Static
    Static,
    /// Meta (macro)
    Meta,
    /// Predicate
    Predicate,
    /// Context
    Context,
    /// Context group
    ContextGroup,
}

/// Per-variant projection for [`ExportKind`].
///
/// `display_name` is the human-readable form used by `as_str` /
/// `Display` — note that `ContextGroup` renders as `"context group"`
/// (with a space) since it's a diagnostic label, not a parser token.
/// `parse_name` is the unambiguous snake_case form accepted by
/// `from_str` (`"context_group"`).
#[derive(Debug, Clone, Copy)]
pub struct ExportKindMeta {
    pub display_name: &'static str,
    pub parse_name: &'static str,
}

impl ExportKind {
    /// The canonical type declaration retains its injectable protocol facet.
    pub fn for_type_body(body: &verum_ast::TypeDeclBody) -> Self {
        match body {
            verum_ast::TypeDeclBody::Protocol(protocol) if protocol.is_context_protocol() => Self::Context,
            _ => Self::Type,
        }
    }

    pub const ALL: &'static [Self] = &[
        Self::Function,
        Self::Type,
        Self::Protocol,
        Self::Module,
        Self::Const,
        Self::Static,
        Self::Meta,
        Self::Predicate,
        Self::Context,
        Self::ContextGroup,
    ];

    pub const fn meta(self) -> ExportKindMeta {
        match self {
            Self::Function => ExportKindMeta {
                display_name: "function",
                parse_name: "function",
            },
            Self::Type => ExportKindMeta {
                display_name: "type",
                parse_name: "type",
            },
            Self::Protocol => ExportKindMeta {
                display_name: "protocol",
                parse_name: "protocol",
            },
            Self::Module => ExportKindMeta {
                display_name: "module",
                parse_name: "module",
            },
            Self::Const => ExportKindMeta {
                display_name: "const",
                parse_name: "const",
            },
            Self::Static => ExportKindMeta {
                display_name: "static",
                parse_name: "static",
            },
            Self::Meta => ExportKindMeta {
                display_name: "meta",
                parse_name: "meta",
            },
            Self::Predicate => ExportKindMeta {
                display_name: "predicate",
                parse_name: "predicate",
            },
            Self::Context => ExportKindMeta {
                display_name: "context",
                parse_name: "context",
            },
            Self::ContextGroup => ExportKindMeta {
                display_name: "context group",
                parse_name: "context_group",
            },
        }
    }

    /// Human-readable display form. `ContextGroup` returns
    /// `"context group"` with a space — preserved verbatim from the
    /// legacy `as_str` so existing diagnostic output stays
    /// byte-identical.
    #[inline]
    pub const fn as_str(&self) -> &'static str {
        self.meta().display_name
    }

    /// Parse an export-kind name. Accepts both the human-readable
    /// display form (`"context group"`) and the unambiguous
    /// snake_case form (`"context_group"`); for variants where they
    /// coincide the two paths are degenerate.
    pub fn from_str(s: &str) -> Option<Self> {
        for v in Self::ALL {
            let m = v.meta();
            if m.display_name == s || m.parse_name == s {
                return Some(*v);
            }
        }
        None
    }
}

impl std::fmt::Display for ExportKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.as_str())
    }
}

/// A binding can gain a name or replace a module at an existing name.
/// Only the first transition contributes to the public insertion count.
#[derive(Default)]
pub(super) struct ExportChanges {
    pub(super) added: usize,
    replaced_module: bool,
}

enum ExportAction<'a> {
    Insert,
    ReplaceModule,
    Keep,
    Conflict(&'a ExportedItem),
}

/// Detach only after a binding change has been established. Both named
/// imports and glob merges can have consumers holding an older snapshot.
fn writable_exports(slot: &mut Shared<crate::ModuleInfo>) -> &mut ExportTable {
    if Shared::get_mut(slot).is_none() {
        *slot = Shared::new((**slot).clone());
    }
    &mut Shared::get_mut(slot)
        .expect("detached module is uniquely owned")
        .exports
}

/// Table of all exports from a module.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ExportTable {
    /// All exported items by name
    exports: Map<Text, ExportedItem>,
    /// Immutable diagnostic surface, shared by errors from this exact table.
    /// Excluded from serialization and semantic equality.
    #[serde(skip)]
    public_names: std::sync::OnceLock<Shared<List<Text>>>,
    /// The module ID this table belongs to
    module_id: Option<ModuleId>,
    /// The module path this table belongs to (for visibility checks)
    module_path: Option<crate::path::ModulePath>,
}

impl PartialEq for ExportTable {
    fn eq(&self, other: &Self) -> bool {
        self.exports == other.exports
            && self.module_id == other.module_id
            && self.module_path == other.module_path
    }
}

impl ExportTable {
    pub fn new() -> Self {
        Self {
            exports: Map::new(),
            public_names: std::sync::OnceLock::new(),
            module_id: None,
            module_path: None,
        }
    }

    /// Set the module ID for this export table
    pub fn set_module_id(&mut self, id: ModuleId) {
        self.module_id = Some(id);
    }

    /// Set the module path for this export table (needed for visibility checks)
    pub fn set_module_path(&mut self, path: crate::path::ModulePath) {
        self.module_path = Some(path);
    }

    /// Get the module path for this export table
    pub fn module_path(&self) -> Option<&crate::path::ModulePath> {
        self.module_path.as_ref()
    }

    /// Add an exported item
    ///
    /// Re-exports with the same name as an existing export are allowed when:
    /// - They have the same kind and source module (deduplication)
    /// - The new export is a non-module kind and existing is a Module kind
    ///  (allows `panic` module and `panic` function to coexist)
    ///
    /// In the case of same-name different-kind exports, the non-module export
    /// takes precedence to maintain Rust-like namespace semantics where
    /// re-exported items shadow module names.
    pub fn add_export(&mut self, item: ExportedItem) -> ModuleResult<()> {
        let existing = match self.export_action(&item) {
            ExportAction::Insert | ExportAction::ReplaceModule => {
                self.insert_export(item);
                return Ok(());
            }
            ExportAction::Keep => return Ok(()),
            ExportAction::Conflict(existing) => existing,
        };
        let name = &item.name;
        // Diagnose the common domain-specific case first: a
        // variant constructor (registered as Function) clashes
        // with a Type declared in the same module. Variants
        // flatten into the parent module's namespace, so this
        // is a name-space collision, not a ModuleId bug.
        let same_module = existing.source_module == item.source_module;
        if same_module && existing.kind == ExportKind::Type && item.kind == ExportKind::Function {
            return Err(ModuleError::Other {
                message: Text::from(format!(
                    "variant constructor `{name}` clashes with the `type {name}` \
                     declared in the same module — variants flatten into the \
                     parent module's namespace; rename the variant or the type"
                )),
                span: Some(item.span),
            });
        }
        if same_module && existing.kind == ExportKind::Function && item.kind == ExportKind::Type {
            return Err(ModuleError::Other {
                message: Text::from(format!(
                    "type `{name}` clashes with the variant constructor `{name}` \
                     declared in the same module — variants flatten into the \
                     parent module's namespace; rename the variant or the type"
                )),
                span: Some(item.span),
            });
        }

        // Real conflict: same kind, different source.
        // At this point ModuleId dedupe (see ModuleRegistry::
        // register) guarantees `existing.source_module` is a
        // stable identifier for the original definition site.
        Err(ModuleError::Other {
            message: Text::from(format!(
                "conflicting export: `{name}` already exported as {kind} from {source:?}; \
                 both sides resolve to the same name in the importing scope — \
                 rename one or scope one behind a non-public re-export",
                name = name,
                kind = existing.kind,
                source = existing.source_module,
            )),
            span: Some(item.span),
        })
    }

    fn export_action(&self, item: &ExportedItem) -> ExportAction<'_> {
        let Some(existing) = self.exports.get(&item.name) else {
            return ExportAction::Insert;
        };
        if existing.kind == item.kind && existing.source_module == item.source_module {
            return ExportAction::Keep;
        }
        // A non-module shadows a bare module name, never the reverse.
        if existing.kind == ExportKind::Module && item.kind != ExportKind::Module {
            return ExportAction::ReplaceModule;
        }
        if item.kind == ExportKind::Module && existing.kind != ExportKind::Module {
            return ExportAction::Keep;
        }
        ExportAction::Conflict(existing)
    }

    pub(super) fn merge_into<'a>(
        items: impl Iterator<Item = &'a ExportedItem>,
        target: &mut Shared<crate::ModuleInfo>,
        changes: &mut ExportChanges,
    ) {
        for item in items {
            // Glob conflicts retain the existing declaration. Explicit
            // declarations use the same decision and diagnose the conflict.
            match target.exports.export_action(item) {
                ExportAction::Insert => changes.added += 1,
                ExportAction::ReplaceModule => changes.replaced_module = true,
                ExportAction::Keep | ExportAction::Conflict(_) => continue,
            }
            // Preserve aliases, visibility, predicates and contracts.
            writable_exports(target).insert_export(item.clone());
        }
    }

    fn insert_export(&mut self, item: ExportedItem) {
        self.exports.insert(item.name.clone(), item);
        self.public_names.take();
    }

    /// Get an exported item by name
    pub fn get(&self, name: &Text) -> Maybe<&ExportedItem> {
        match self.exports.get(name) {
            Some(v) => Maybe::Some(v),
            None => Maybe::None,
        }
    }

    /// Check if an item is exported
    pub fn contains(&self, name: &str) -> bool {
        self.exports.contains_key(&Text::from(name))
    }

    /// Get all exported items
    pub fn all_exports(&self) -> impl Iterator<Item = (&Text, &ExportedItem)> {
        self.exports.iter()
    }

    pub(super) fn items(&self) -> impl Iterator<Item = &ExportedItem> {
        self.exports.values()
    }

    /// Get exports of a specific kind
    pub fn exports_of_kind(&self, kind: ExportKind) -> impl Iterator<Item = &ExportedItem> {
        self.exports.values().filter(move |item| item.kind == kind)
    }

    /// Get public exports only
    pub fn public_exports(&self) -> impl Iterator<Item = &ExportedItem> {
        self.exports
            .values()
            .filter(|item| item.visibility == Visibility::Public)
    }

    /// Declarations accessible to this consumer, including restricted exports
    /// inside their declared scope. Public API enumeration remains separate.
    pub fn visible_exports<'a>(
        &'a self,
        from_module: &'a crate::path::ModulePath,
    ) -> impl Iterator<Item = &'a ExportedItem> {
        self.exports.values().filter(move |item| {
            self.is_visible_from_path(&item.name, from_module)
        })
    }

    /// Public binding names for diagnostics. Repeated errors share the same
    /// immutable surface; a later mutation leaves existing errors unchanged.
    pub fn public_export_names(&self) -> Shared<List<Text>> {
        self.public_names
            .get_or_init(|| {
                let mut names: List<Text> = self
                    .public_exports()
                    .map(|item| item.name.clone())
                    .collect();
                names.sort();
                Shared::new(names)
            })
            .clone()
    }

    /// Check if a name is visible from another module (by ModuleId - requires module_path to be set)
    ///
    /// Note: For proper visibility checking, prefer `is_visible_from_path` which takes a ModulePath.
    /// This method is maintained for backward compatibility but returns false for non-Public
    /// visibility if module_path is not set.
    pub fn is_visible_from(&self, name: &Text, _from_module: ModuleId) -> bool {
        if let Maybe::Some(item) = self.get(name) {
            match &item.visibility {
                Visibility::Public => true,
                // Without module path information, we cannot properly verify these
                // Return false to be safe (conservative approach)
                Visibility::PublicCrate | Visibility::PublicSuper | Visibility::PublicIn(_) => {
                    false
                }
                Visibility::Private => false,
                Visibility::Internal => false,
                Visibility::Protected => false,
            }
        } else {
            false
        }
    }

    /// Check if a name is visible from another module path.
    ///
    /// Implements proper five-level visibility checking (Private/Public/PublicCrate/PublicSuper/PublicIn)
    ///
    /// - `Public`: visible everywhere
    /// - `PublicCrate`: visible only within the same crate (first path segment)
    /// - `PublicSuper`: visible to parent module
    /// - `PublicIn(path)`: visible within specified module tree
    /// - `Private`: visible only within the same module
    pub fn is_visible_from_path(&self, name: &Text, from_module: &crate::path::ModulePath) -> bool {
        let item_module = match &self.module_path {
            Some(path) => path,
            None => return false, // Cannot check visibility without module path
        };

        self.get(name).is_some_and(|item| item.visibility.visible_from(
            item_module.segments().iter().map(Text::as_str),
            from_module.segments().iter().map(Text::as_str),
        ))
    }

    /// Merge another export table (for re-exports)
    ///
    /// Re-exported types preserve their refinements and contracts.
    pub fn merge(&mut self, other: &ExportTable, visibility: Visibility) -> ModuleResult<()> {
        for (_name, item) in other.all_exports() {
            // Only merge items that are at least as visible as requested
            // Public items can be re-exported at any visibility
            // PublicCrate items can only be re-exported at crate or lower visibility
            // PublicSuper and PublicIn items need special handling
            let should_merge = match (&item.visibility, &visibility) {
                (Visibility::Public, _) => true,
                (
                    Visibility::PublicCrate,
                    Visibility::PublicCrate | Visibility::PublicSuper | Visibility::Private,
                ) => true,
                (Visibility::PublicCrate, Visibility::PublicIn(_)) => true,
                (Visibility::PublicSuper, Visibility::PublicSuper | Visibility::Private) => true,
                (Visibility::PublicIn(_), Visibility::Private) => true,
                _ => false,
            };

            if should_merge {
                let mut reexport = item.clone();
                reexport.visibility = visibility.clone();

                // Preserve refinement information when re-exporting
                // Re-export preserves refinement and contract information
                // Refinement and predicate visibility are preserved from the original item

                self.add_export(reexport)?;
            }
        }
        Ok(())
    }

    /// Validate that refinement predicates are accessible when re-exporting
    ///
    /// Validates that all exported refinement predicates are accessible
    /// from the requesting module using the five-level visibility system.
    pub fn validate_refinement_accessibility(
        &self,
        from_module: &crate::path::ModulePath,
    ) -> ModuleResult<()> {
        let module_path = match &self.module_path {
            Some(path) => path,
            None => return Ok(()), // Cannot validate without module path
        };

        for (_name, item) in self.all_exports() {
            if item.refinement.is_some() {
                // Check if predicate is accessible
                if !item.is_predicate_accessible(from_module, module_path) {
                    return Err(ModuleError::Other {
                        message: Text::from(format!(
                            "Refinement predicate for '{}' is not accessible from module '{}'",
                            item.name, from_module
                        )),
                        span: Some(item.span),
                    });
                }
            }
        }
        Ok(())
    }

    /// Get the number of exports
    pub fn len(&self) -> usize {
        self.exports.len()
    }

    /// Check if empty
    pub fn is_empty(&self) -> bool {
        self.exports.is_empty()
    }

    /// Clear all exports
    pub fn clear(&mut self) {
        self.exports.clear();
        self.public_names.take();
    }
}

impl Default for ExportTable {
    fn default() -> Self {
        Self::new()
    }
}

/// Extract an ExportTable from a module's AST.
///
/// This function analyzes all items in the module and adds public items
/// to the export table. It handles:
/// - Functions (including meta functions)
/// - Types (structs, enums, type aliases)
/// - Protocols (traits)
/// - Constants and statics
/// - Nested modules
/// - Context declarations
///
/// Extracts exports from module AST items based on visibility modifiers.
/// Re-exports (public import) flatten module hierarchy for public API.
/// Whose visibility decides what a module exports.
///
/// A project's own files are compiled together and see each other's
/// surface whether or not each item said `public` — that is what a
/// compilation unit means. The standard library, loaded module by
/// module, exports exactly what it declared.
///
/// A POLICY rather than a second function, because the second function
/// is what this replaced: `extract_all_exports` in the compiler's
/// project loader was a copy of this walk with the visibility check
/// removed, and it had drifted — it knew nothing about `context`
/// declarations, so a `public context Clock` was silently absent from
/// the export table and `mount demo.lib.{Clock}` reported "cannot find
/// `Clock`" (T0892). One walk cannot drift from itself.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExportVisibilityPolicy {
    /// Export what the declaration says. The stdlib and any module
    /// loaded on its own.
    AsDeclared,
    /// Export everything the module declares. A project's own files,
    /// which are one unit.
    WholeSurface,
}

pub fn extract_exports_from_module(
    module: &verum_ast::Module,
    module_id: ModuleId,
    module_path: &crate::path::ModulePath,
) -> ModuleResult<ExportTable> {
    extract_exports_with_policy(
        module,
        module_id,
        module_path,
        ExportVisibilityPolicy::AsDeclared,
    )
}

pub fn extract_exports_with_policy(
    module: &verum_ast::Module,
    module_id: ModuleId,
    module_path: &crate::path::ModulePath,
    policy: ExportVisibilityPolicy,
) -> ModuleResult<ExportTable> {
    use verum_ast::ItemKind;
    use verum_ast::decl::Visibility as AstVisibility;

    // Under `WholeSurface` every declaration is exported, and exported
    // AS public — a unit-mate mounting a name must find it visible, not
    // merely present.
    // A restricted declaration still crosses a module boundary. Retain its
    // policy in the table; the importing module decides whether it can see it.
    let exports_it = |vis: &AstVisibility| -> bool {
        policy == ExportVisibilityPolicy::WholeSurface || *vis != AstVisibility::Private
    };
    let effective = |vis: &AstVisibility| -> ModuleResult<Visibility> {
        match policy {
            ExportVisibilityPolicy::WholeSurface => Ok(Visibility::Public),
            ExportVisibilityPolicy::AsDeclared => vis
                .resolve_declared_scope(&module_path.to_string())
                .map_err(|reason| ModuleError::InvalidPath {
                    path: module_path.to_string().into(), reason, span: None,
                }),
        }
    };

    let mut export_table = ExportTable::new();
    export_table.set_module_id(module_id);
    export_table.set_module_path(module_path.clone());

    for item in &module.items {
        match &item.kind {
            ItemKind::Function(func) => {
                if exports_it(&func.visibility) {
                    let kind = if func.is_meta {
                        ExportKind::Meta
                    } else {
                        ExportKind::Function
                    };
                    let exported = ExportedItem::new(
                        func.name.name.as_str(),
                        kind,
                        effective(&func.visibility)?,
                        module_id,
                        item.span,
                    );
                    export_table.add_export(exported)?;
                }
            }

            ItemKind::Type(type_decl) => {
                if exports_it(&type_decl.visibility) {
                    // Export the type itself
                    let exported = ExportedItem::new(
                        type_decl.name.name.as_str(),
                        ExportKind::for_type_body(&type_decl.body),
                        effective(&type_decl.visibility)?,
                        module_id,
                        item.span,
                    );
                    export_table.add_export(exported)?;

                    // For variant types, also export variant constructors as functions
                    // e.g., `type Maybe<T> is None | Some(T)` exports: Maybe (type), None (function), Some (function)
                    //

                    // BUT Verum's variant syntax is overloaded — the same `type X is A | B;`
                    // form is used both for fresh constructors (`type Maybe is None | Some(T)`)
                    // AND for type unions of pre-existing types (`type AccessMode is ReadOnly | WriteOnly`
                    // where `ReadOnly` and `WriteOnly` are already-declared unit types). Registering the
                    // union-case names as new constructors collides with the pre-existing Type
                    // exports, producing spurious "Conflicting export" warnings.
                    //

                    // Disambiguation heuristic: a variant is a fresh constructor only when it
                    // carries payload data (tuple fields `Some(T)` or record fields `Node { ... }`)
                    // OR when its name is NOT already exported as a Type in this same module.
                    // Payload-less, already-declared-as-Type names are type-union references,
                    // not new constructors, and must not be re-registered.
                    if let verum_ast::decl::TypeDeclBody::Variant(variants) = &type_decl.body {
                        for variant in variants {
                            let has_payload = match &variant.data {
                                Maybe::None => false,
                                Maybe::Some(verum_ast::decl::VariantData::Tuple(fields)) => {
                                    !fields.is_empty()
                                }
                                Maybe::Some(verum_ast::decl::VariantData::Record(fields)) => {
                                    !fields.is_empty()
                                }
                            };
                            let already_type_in_this_module =
                                match export_table.get(&Text::from(variant.name.name.as_str())) {
                                    Maybe::Some(existing) => {
                                        existing.kind == ExportKind::Type
                                            && existing.source_module == module_id
                                    }
                                    Maybe::None => false,
                                };
                            if !has_payload && already_type_in_this_module {
                                // Type-union reference, not a fresh constructor. Skip.
                                continue;
                            }
                            let variant_exported = ExportedItem::new(
                                variant.name.name.as_str(),
                                ExportKind::Function, // Constructors are functions
                                effective(&type_decl.visibility)?,
                                module_id,
                                variant.span,
                            );
                            export_table.add_export(variant_exported)?;
                        }
                    }
                }
            }

            ItemKind::Protocol(proto) => {
                if exports_it(&proto.visibility) {
                    // Context protocols (declared with `context protocol`) are exported
                    // as ExportKind::Context so they can be registered with the context
                    // resolver when imported via `using [...]` clauses.
                    //

                    // Context system integration: async contexts (using/provide)
                    // are exported with their type information for cross-module
                    // dependency injection. Contexts are NOT types; they use
                    // `context Logger { }` syntax and are accessed via vtable
                    // lookup in task-local storage (~5-30ns overhead).
                    let kind = if proto.is_context {
                        ExportKind::Context
                    } else {
                        ExportKind::Protocol
                    };
                    let exported = ExportedItem::new(
                        proto.name.name.as_str(),
                        kind,
                        effective(&proto.visibility)?,
                        module_id,
                        item.span,
                    );
                    export_table.add_export(exported)?;
                }
            }

            ItemKind::Const(const_decl) => {
                if exports_it(&const_decl.visibility) {
                    let exported = ExportedItem::new(
                        const_decl.name.name.as_str(),
                        ExportKind::Const,
                        effective(&const_decl.visibility)?,
                        module_id,
                        item.span,
                    );
                    export_table.add_export(exported)?;
                }
            }

            ItemKind::Static(static_decl) => {
                if exports_it(&static_decl.visibility) {
                    let exported = ExportedItem::new(
                        static_decl.name.name.as_str(),
                        ExportKind::Static,
                        effective(&static_decl.visibility)?,
                        module_id,
                        item.span,
                    );
                    export_table.add_export(exported)?;
                }
            }

            ItemKind::Module(mod_decl) => {
                if exports_it(&mod_decl.visibility) {
                    let exported = ExportedItem::new(
                        mod_decl.name.name.as_str(),
                        ExportKind::Module,
                        effective(&mod_decl.visibility)?,
                        module_id,
                        item.span,
                    );
                    export_table.add_export(exported)?;

                    // Public-submodule Path-style re-export propagation.
                    //
                    // When the submodule contains `public mount X.{Item}`
                    // or `public mount X.Item` re-exports, surface those
                    // items in the OUTER module's export table too.  This
                    // is the canonical "prelude" pattern at `core/mod.vr`:
                    //
                    //   public module prelude {
                    //       public mount super.collections.List;
                    //       public mount super.base.Maybe;
                    //   }
                    //
                    // Without this propagation, the outer `core` ExportTable
                    // shows only `prelude` (as ExportKind::Module) and never
                    // lists `List`/`Maybe`/etc. — making `mount core.*`
                    // (which iterates the outer table) silently miss every
                    // prelude-routed name.
                    //
                    // Glob-style submodule re-exports (`public mount super.X.*`)
                    // remain deferred to link-resolution time; we surface
                    // only the explicit names because those are the ones
                    // the static-time export table can record.
                    if let Maybe::Some(sub_items) = &mod_decl.items {
                        propagate_submodule_reexports(
                            sub_items,
                            &mut export_table,
                            module_id,
                        )?;
                    }
                }
            }

            ItemKind::Context(ctx_decl) => {
                if exports_it(&ctx_decl.visibility) {
                    let exported = ExportedItem::new(
                        ctx_decl.name.name.as_str(),
                        ExportKind::Context,
                        effective(&ctx_decl.visibility)?,
                        module_id,
                        item.span,
                    );
                    export_table.add_export(exported)?;
                }
            }

            ItemKind::ContextGroup(group_decl) => {
                if exports_it(&group_decl.visibility) {
                    let exported = ExportedItem::new(
                        group_decl.name.name.as_str(),
                        ExportKind::ContextGroup,
                        effective(&group_decl.visibility)?,
                        module_id,
                        item.span,
                    );
                    export_table.add_export(exported)?;
                }
            }

            // Meta declarations (macros) - export separately
            ItemKind::Meta(meta_decl) => {
                if exports_it(&meta_decl.visibility) {
                    let exported = ExportedItem::new(
                        meta_decl.name.name.as_str(),
                        ExportKind::Meta,
                        effective(&meta_decl.visibility)?,
                        module_id,
                        item.span,
                    );
                    export_table.add_export(exported)?;
                }
            }

            // Predicates
            ItemKind::Predicate(pred_decl) => {
                if exports_it(&pred_decl.visibility) {
                    let exported = ExportedItem::new(
                        pred_decl.name.name.as_str(),
                        ExportKind::Predicate,
                        effective(&pred_decl.visibility)?,
                        module_id,
                        item.span,
                    );
                    export_table.add_export(exported)?;
                }
            }

            // Public links (re-exports) - add linked items to export table
            // Re-export: make internal items public through different path
            ItemKind::Mount(mount_decl) => {
                if mount_decl.visibility != AstVisibility::Private {
                    // Preserve the re-export's own access boundary. Its source
                    // declaration must still authorize the importing module.
                    add_reexports_from_link(
                        &mount_decl.tree,
                        module_id,
                        effective(&mount_decl.visibility)?,
                        &mut export_table,
                    )?;
                }
            }

            // Axioms are trusted declarations that can be referenced by
            // name in both proof positions and (when they have parameters
            // + return type, like univalence `ua`) expression positions.
            // Export as Function so callers can resolve `mount …{ua}` the
            // same way as regular functions.
            ItemKind::Axiom(axiom_decl) => {
                if exports_it(&axiom_decl.visibility) {
                    let exported = ExportedItem::new(
                        axiom_decl.name.name.as_str(),
                        ExportKind::Function,
                        effective(&axiom_decl.visibility)?,
                        module_id,
                        item.span,
                    );
                    export_table.add_export(exported)?;
                }
            }

            // Theorems / Lemmas / Corollaries — proof-bearing items that
            // can be referenced by name from sibling modules (e.g.
            // `mount super.rules.k_var.{k_var_sound}`). Exported as
            // `Function` for parity with `ItemKind::Axiom` above so the
            // mount resolver can locate them via the same lookup path.
            //

            // Bug #187 (kernel_v0/rules silent symbol-export drop): prior
            // to this branch landing, `pub theorem` / `pub lemma` /
            // `pub corollary` were silently dropped from the export
            // table, leaving callers with `error<E401>: cannot find <T>
            // in module <M>; module exports: <only fn-shaped siblings>`
            // and no diagnostic explaining the silent loss.
            ItemKind::Theorem(theorem_decl)
            | ItemKind::Lemma(theorem_decl)
            | ItemKind::Corollary(theorem_decl) => {
                if exports_it(&theorem_decl.visibility) {
                    let exported = ExportedItem::new(
                        theorem_decl.name.name.as_str(),
                        ExportKind::Function,
                        effective(&theorem_decl.visibility)?,
                        module_id,
                        item.span,
                    );
                    export_table.add_export(exported)?;
                }
            }

            // Implementation blocks and other items don't export themselves
            ItemKind::Impl(_)
            | ItemKind::FFIBoundary(_)
            | ItemKind::Tactic(_)
            | ItemKind::View(_)
            | ItemKind::Pattern(_)
            | ItemKind::Layer(_) => {}

            // Extern blocks contain FFI function declarations that
            // should be exported so sibling modules can import them
            // via `mount core.sys.darwin.libsystem.{mach_absolute_time}`.
            ItemKind::ExternBlock(extern_block) => {
                for func in &extern_block.functions {
                    let visibility = match policy {
                        ExportVisibilityPolicy::WholeSurface => Visibility::Public,
                        ExportVisibilityPolicy::AsDeclared => match &func.visibility {
                            AstVisibility::Private | AstVisibility::Internal | AstVisibility::Protected => continue,
                            visibility => visibility.resolve_declared_scope(&module_path.to_string())
                                .map_err(|reason| ModuleError::InvalidPath {
                                    path: module_path.to_string().into(), reason, span: Some(func.span),
                                })?,
                        },
                    };
                    export_table.add_export(ExportedItem::new(
                        func.name.as_str(), ExportKind::Function, visibility, module_id, func.span,
                    ))?;
                }
            }
        }
    }

    Ok(export_table)
}

/// Add re-exported items from a public link to the export table.
///
/// This handles `pub link .path.{Item1, Item2}` statements, which re-export
/// linked items as part of the current module's public interface.
///
/// Extracts exports from module AST items based on visibility modifiers.
/// Re-exports (public import) flatten module hierarchy for public API.
fn add_reexports_from_link(
    tree: &verum_ast::decl::MountTree,
    module_id: ModuleId,
    visibility: Visibility,
    export_table: &mut ExportTable,
) -> ModuleResult<()> {
    use crate::mount_paths::{mount_paths, MountPathKind};
    use verum_ast::ty::PathSegment;

    for leaf in mount_paths(tree) {
        if leaf.kind != MountPathKind::Named {
            continue;
        }
        let Some(PathSegment::Name(original)) = leaf.path.segments.last() else {
            continue;
        };
        let binding = leaf.alias.unwrap_or(original);
        // This records a declaration pending source resolution. The ordinary
        // import pass still validates its existence, visibility and actual kind.
        let mut exported = ExportedItem::new(
            binding.name.clone(), ExportKind::Type, visibility.clone(),
            module_id, leaf.span,
        );
        exported.original_name = leaf.alias.map(|_| original.name.clone());
        export_table.add_export(exported)?;
    }
    Ok(())
}

/// Propagate explicit re-exports from a public submodule into the parent
/// module's `ExportTable`.
///
/// **Why this exists.**  `extract_exports_from_module` records each
/// public submodule only as a single `ExportKind::Module` entry — it
/// never inlines the submodule's own Mount re-exports.  Consumers that
/// iterate `module.public_exports()` (e.g. `mount core.*` glob expansion)
/// therefore miss every name the submodule re-exports under itself.
///
/// The canonical "prelude" pattern at `core/mod.vr`:
///
/// ```verum
/// public module prelude {
///     public mount super.collections.List;
///     public mount super.base.Maybe;
/// }
/// ```
///
/// Without this propagator, the outer `core` ExportTable shows only
/// `prelude` and never lists `List`/`Maybe`.  With propagation, the
/// outer table additionally records `List` and `Maybe` as Type
/// re-exports.
///
/// **Glob suppression.**  `public mount super.foo.*` cannot be
/// statically expanded at this stage — the target module's exports
/// are not yet known.  Such Glob mounts are intentionally skipped here
/// (they get resolved later via `resolve_glob_reexports`).  Only
/// explicit `Path` and `Nested` re-exports are surfaced.
///
/// **Recursion.**  A submodule may itself contain a public submodule
/// that re-exports — recurse to surface those names too.  Per the
/// type-system architectural rule (no hardcoded stdlib knowledge),
/// the walk is fully general.
fn propagate_submodule_reexports(
    sub_items: &List<verum_ast::Item>,
    export_table: &mut ExportTable,
    module_id: ModuleId,
) -> ModuleResult<()> {
    use verum_ast::ItemKind;

    for sub_item in sub_items.iter() {
        match &sub_item.kind {
            ItemKind::Mount(mount_decl) => {
                if mount_decl.visibility == verum_ast::decl::Visibility::Public {
                    add_reexports_from_link(
                        &mount_decl.tree,
                        module_id,
                        Visibility::Public,
                        export_table,
                    )?;
                }
            }
            ItemKind::Module(nested) => {
                if nested.visibility == verum_ast::decl::Visibility::Public {
                    if let Maybe::Some(deeper_items) = &nested.items {
                        propagate_submodule_reexports(deeper_items, export_table, module_id)?;
                    }
                }
            }
            _ => {}
        }
    }
    Ok(())
}

/// Resolve glob re-exports after all modules are loaded.
///
/// This function processes `public import path.*` statements and copies
/// all exports from the source module to the current module's export table.
///
/// This must be called after all modules are initially loaded since it needs
/// access to the source modules' export tables.
///
/// Returns the number of new names. A non-module replacing a module also
/// requires another pass because downstream imports saw the old binding.
/// All names come from the initial export tables. Each (module, name) can
/// be inserted once and lose its module kind once. Duplicate or conflicting
/// imports in a cycle cause neither transition, so no depth cap is needed.
pub fn resolve_glob_reexports(module_registry: &mut crate::ModuleRegistry) -> ModuleResult<usize> {
    let (mut globs, mut inline) = reexport_queues(module_registry);
    let mut added = 0;
    while globs.has_work() || inline.has_work() {
        let local_count = module_registry.data.modules.len();

        // All globs read the same snapshot. Inline surfaces see the result
        // of that entire wave, then publish their own changes together.
        let mut glob_changes = List::new();
        for (target, source) in globs.take_wave(module_registry) {
            added += merge_and_track(
                module_registry,
                target,
                source.exports.items(),
                &mut glob_changes,
            );
        }
        inline.wake(&glob_changes);
        let mut inline_changes = List::new();
        for (target, child) in inline.take_wave(module_registry) {
            // An empty surface is not a write. Peek without consuming
            // the first declaration or scanning the child twice.
            let mut items = inline_surface(&child).peekable();
            if items.peek().is_none() {
                continue;
            }
            added += merge_and_track(module_registry, target, items, &mut inline_changes);
        }

        // Lifting a child onto an inherited parent can promote that parent
        // even on a duplicate. Its own globs become eligible next wave.
        // Check this before declaring stability. Each ID can move only once.
        if module_registry.data.modules.len() != local_count {
            (globs, inline) = reexport_queues(module_registry);
            continue;
        }

        // A rejected candidate cannot later win without its source changing:
        // existing names never disappear and a non-module cannot be displaced.
        globs.wake(&glob_changes);
        globs.wake(&inline_changes);
        inline.wake(&inline_changes);
    }
    Ok(added)
}

fn merge_and_track<'a>(
    registry: &mut crate::ModuleRegistry,
    target: ModuleId,
    items: impl Iterator<Item = &'a ExportedItem>,
    changed: &mut List<ModuleId>,
) -> usize {
    let mut changes = ExportChanges::default();
    registry.merge_exports_to_module(target, items, &mut changes);
    // Edges with the same target are contiguous in declaration order.
    if (changes.added != 0 || changes.replaced_module) && changed.last() != Some(&target) {
        changed.push(target);
    }
    changes.added
}

/// Edges keep their declaration order within each importing module. That
/// order decides conflicts when two sources acquire the same name at once.
#[derive(Default)]
struct ReexportQueue {
    edges: List<(ModuleId, ModuleId)>,
    dependents: Map<ModuleId, List<usize>>,
    pending: List<usize>,
    started: bool,
    needs_sort: bool,
}

impl ReexportQueue {
    fn link(&mut self, source: ModuleId, target: ModuleId) {
        self.edges.push((source, target));
    }

    fn has_work(&self) -> bool {
        (!self.started && !self.edges.is_empty()) || !self.pending.is_empty()
    }

    fn wake(&mut self, sources: &[ModuleId]) {
        // The first wave already includes every edge in declaration order.
        // A stable registry never needs a reverse index or a pending list.
        if !self.started || sources.is_empty() || self.edges.is_empty() {
            return;
        }
        if self.dependents.is_empty() {
            for (index, &(source, _)) in self.edges.iter().enumerate() {
                self.dependents.entry(source).or_default().push(index);
            }
        }
        for source in sources {
            if let Some(indices) = self.dependents.get(source) {
                // Each source owns a strictly increasing run of indices.
                // Only overlapping runs can require a sort.
                let mut run: &[usize] = indices;
                if let Some(&last) = self.pending.last() {
                    if last > run[0] {
                        self.needs_sort = true;
                    } else if last == run[0] {
                        run = &run[1..];
                    }
                }
                self.pending.extend(run.iter().copied());
            }
        }
    }

    fn take_wave(
        &mut self,
        registry: &crate::ModuleRegistry,
    ) -> List<(ModuleId, Shared<crate::ModuleInfo>)> {
        let mut updates = List::new();
        let mut snapshot = |(source, target)| {
            // Queue construction already observed the catalog and the
            // original path or alias. An extra ID read here would report
            // an alias target as a direct owner in observed_module_paths.
            if let Some(module) = registry.lookup_module_by_id_raw(source)
                && !module.exports.is_empty()
            {
                updates.push((target, module));
            }
        };
        if !self.started {
            self.started = true;
            for &edge in &self.edges {
                snapshot(edge);
            }
        } else {
            if self.needs_sort {
                self.pending.sort_unstable();
                self.pending.dedup();
                self.needs_sort = false;
            }
            for &index in &self.pending {
                snapshot(self.edges[index]);
            }
            self.pending.clear();
        }
        updates
    }
}

fn reexport_queues(registry: &crate::ModuleRegistry) -> (ReexportQueue, ReexportQueue) {
    use verum_ast::ItemKind;
    use verum_ast::decl::Visibility as AstVisibility;

    // Look up even empty sources so their first insertion wakes consumers.
    let mut globs = ReexportQueue::default();
    for (_, module) in registry.all_local_modules() {
        for item in &module.ast.items {
            if let ItemKind::Mount(mount) = &item.kind
                && mount.visibility == AstVisibility::Public
            {
                let mut links = List::new();
                collect_glob_links(&mount.tree, module.id, &module.path, &mut links);
                for (target, path, _) in links {
                    if let Some(source) = registry.get_by_path_aliased(path.as_str()) {
                        globs.link(source.id, target);
                    }
                }
            }
        }
    }

    // Only public inline children lift names. File-backed declarations
    // have no such surface, even if another module shares their prefix.
    let mut inline = ReexportQueue::default();
    for (parent_id, parent) in registry.all_modules() {
        for item in &parent.ast.items {
            if let ItemKind::Module(decl) = &item.kind
                && decl.visibility == AstVisibility::Public
                && decl.items.is_some()
            {
                let path = parent.path.join(decl.name.name.as_str());
                if let Some(child) = registry.get_by_path(&path.to_string()) {
                    inline.link(child.id, *parent_id);
                }
            }
        }
    }
    (globs, inline)
}

/// The AST pass in [`propagate_submodule_reexports`] handles explicit
/// imports. Glob imports only become available in the child's table here.
/// Lift genuine re-exports only. The child's own declarations and bare
/// module names stay in the child. Preserve visibility and contracts.
fn inline_surface(child: &crate::ModuleInfo) -> impl Iterator<Item = &ExportedItem> {
    child
        .exports
        .items()
        .filter(move |item| item.kind != ExportKind::Module && item.source_module != child.id)
}

/// Resolve the ExportKind for specific item re-exports after all modules are loaded.
///
/// This handles `public import path.{Item1, Item2}` statements where the default
/// ExportKind::Type was assigned during initial extraction. Now that all modules
/// are loaded, we can look up the actual kind from the source module.
///
/// This is critical for variant constructors: when `std.core` does
/// `public import .maybe.{None, Some}`, we need to look up that `Some` is
/// actually a Function (variant constructor), not a Type.
///
/// Returns the number of re-exports updated.
///
/// Extracts exports from module AST items based on visibility modifiers.
/// Re-exports (public import) flatten module hierarchy for public API.
pub fn resolve_specific_reexport_kinds(
    module_registry: &mut crate::ModuleRegistry,
) -> ModuleResult<usize> {
    use verum_ast::ItemKind;
    use verum_ast::decl::Visibility as AstVisibility;

    let mut total_updated = 0;

    // Collect updates: (target_module_id, item_name, correct_kind, source_module_id)
    let mut updates: verum_common::List<(
        crate::path::ModuleId,
        Text,
        ExportKind,
        crate::path::ModuleId,
    )> = verum_common::List::new();

    // First pass: collect all specific item re-exports and their correct kinds.
    // Skip immutable parent base-layer modules whose exports are already final.
    for (_, module_info) in module_registry.all_local_modules() {
        let current_module_path = &module_info.path;

        for item in &module_info.ast.items {
            if let ItemKind::Mount(mount_decl) = &item.kind {
                if mount_decl.visibility == AstVisibility::Private {
                    continue;
                }

                // Collect specific item links from this declaration
                collect_specific_links_for_kind_resolution(
                    &mount_decl.tree,
                    module_info.id,
                    current_module_path,
                    module_registry,
                    &mut updates,
                );
            }
        }
    }

    // Second pass: apply the updates
    for (target_id, item_name, correct_kind, source_module) in updates {
        // Invalidate observations and advance the generation for every
        // attempted update, including a repeated pass over resolved names.
        let Some(slot) = module_registry.data_mut().modules.get_mut(&target_id) else {
            continue;
        };
        let Some(item) = slot.exports.exports.get(&item_name) else {
            continue;
        };
        // Type is also the placeholder kind. A resolved type may still
        // need its source edge even when the kind itself is unchanged.
        if item.kind != ExportKind::Type
            || (item.kind == correct_kind && item.source_module == source_module)
        {
            continue;
        }

        let item = writable_exports(slot)
            .exports
            .get_mut(&item_name)
            .expect("checked export remains present");
        item.kind = correct_kind;
        item.source_module = source_module;
        total_updated += 1;
    }

    Ok(total_updated)
}

/// Helper to collect specific item links for kind resolution.
fn collect_specific_links_for_kind_resolution(
    tree: &verum_ast::decl::MountTree,
    target_module_id: crate::path::ModuleId,
    current_module_path: &crate::path::ModulePath,
    module_registry: &crate::ModuleRegistry,
    result: &mut verum_common::List<(
        crate::path::ModuleId,
        Text,
        ExportKind,
        crate::path::ModuleId,
    )>,
) {
    use crate::mount_paths::{mount_paths, MountPathKind};
    use verum_ast::ty::PathSegment;

    for leaf in mount_paths(tree) {
        if leaf.kind != MountPathKind::Named || leaf.path.segments.len() < 2 {
            continue;
        }
        let Some(PathSegment::Name(original)) = leaf.path.segments.last() else {
            continue;
        };
        let module_path = verum_ast::Path::new(
            leaf.path.segments[..leaf.path.segments.len() - 1].iter().cloned().collect(),
            leaf.path.span,
        );
        if let Some(path) = resolve_link_path(&module_path, current_module_path)
            && let Some(source) = module_registry.get_by_path_aliased(&path)
            && let Some(exported) = source.exports.get(&original.name)
        {
            result.push((
                target_module_id,
                leaf.alias.unwrap_or(original).name.clone(),
                exported.kind,
                source.id,
            ));
        }
    }
}

/// Collect complete glob paths, retaining every enclosing group prefix.
fn collect_glob_links(
    tree: &verum_ast::decl::MountTree,
    module_id: crate::path::ModuleId,
    current_module_path: &crate::path::ModulePath,
    result: &mut verum_common::List<(crate::path::ModuleId, Text, Span)>,
) {
    use crate::mount_paths::{mount_paths, MountPathKind};
    for leaf in mount_paths(tree) {
        if leaf.kind == MountPathKind::Glob
            && let Some(path) = resolve_link_path(&leaf.path, current_module_path)
        {
            result.push((module_id, path, leaf.span));
        }
    }
}

/// Resolve re-export paths through the same authority as ordinary imports.
/// Bare paths are absolute; only explicit relative markers change the owner.
fn resolve_link_path(
    path: &verum_ast::Path,
    current_module: &crate::path::ModulePath,
) -> Option<Text> {
    if path.segments.is_empty() {
        return None;
    }
    Some(crate::imports::path_to_module_path_resolved(path, current_module).to_string().into())
}

/// Information about an exported context type.
///
/// Contexts can be explicit `context` declarations or protocols that can be
/// used in `using [Context]` clauses for dependency injection.
///
/// Extracts context declarations from a module's AST. Contexts are the
/// Level 2 (Dynamic) dependency injection system: `context Logger { fn log(...) }`.
/// Functions declare required contexts with `using [Context]` after return type.
/// Contexts are provided with `provide Context = impl` for lexically-scoped DI.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ExportedContext {
    /// Name of the context
    pub name: Text,
    /// Kind of context source (explicit context or protocol)
    pub kind: ContextSourceKind,
    /// Source module
    pub source_module: ModuleId,
    /// Span in the source
    pub span: Span,
}

/// The kind of source for a context type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ContextSourceKind {
    /// Explicit `context` declaration
    Context,
    /// Protocol that can be used as a context (DI pattern)
    Protocol,
    /// Context group declaration
    ContextGroup,
}

/// Per-variant projection for [`ContextSourceKind`]. Same shape as
/// [`ExportKindMeta`]: `display_name` for diagnostic output (with the
/// space-separated `"context group"` form preserved), `parse_name`
/// for the unambiguous snake_case form accepted by `from_str`.
#[derive(Debug, Clone, Copy)]
pub struct ContextSourceKindMeta {
    pub display_name: &'static str,
    pub parse_name: &'static str,
}

impl ContextSourceKind {
    pub const ALL: &'static [Self] =
        &[Self::Context, Self::Protocol, Self::ContextGroup];

    pub const fn meta(self) -> ContextSourceKindMeta {
        match self {
            Self::Context => ContextSourceKindMeta {
                display_name: "context",
                parse_name: "context",
            },
            Self::Protocol => ContextSourceKindMeta {
                display_name: "protocol",
                parse_name: "protocol",
            },
            Self::ContextGroup => ContextSourceKindMeta {
                display_name: "context group",
                parse_name: "context_group",
            },
        }
    }

    #[inline]
    pub const fn as_str(&self) -> &'static str {
        self.meta().display_name
    }

    pub fn from_str(s: &str) -> Option<Self> {
        for v in Self::ALL {
            let m = v.meta();
            if m.display_name == s || m.parse_name == s {
                return Some(*v);
            }
        }
        None
    }
}

/// Extract all context-capable types from a module.
///
/// This function extracts:
/// - Explicit `context` declarations
/// - Protocols (which can serve as context types in `using` clauses)
/// - Context groups
///
/// These are needed for cross-file context resolution when a function uses
/// `using [Database, Auth]` where these types are defined in other modules.
///
/// Extracts context declarations from a module's AST. Contexts are the
/// Level 2 (Dynamic) dependency injection system: `context Logger { fn log(...) }`.
/// Functions declare required contexts with `using [Context]` after return type.
/// Contexts are provided with `provide Context = impl` for lexically-scoped DI. Section 2.5 - Type System Integration
pub fn extract_contexts_from_module(
    module: &verum_ast::Module,
    module_id: ModuleId,
) -> verum_common::List<ExportedContext> {
    use verum_ast::ItemKind;
    use verum_ast::decl::Visibility as AstVisibility;

    let mut contexts = verum_common::List::new();

    for item in &module.items {
        match &item.kind {
            // Explicit context declarations
            ItemKind::Context(ctx_decl) => {
                // Only export public contexts
                if ctx_decl.visibility == AstVisibility::Public {
                    contexts.push(ExportedContext {
                        name: Text::from(ctx_decl.name.name.as_str()),
                        kind: ContextSourceKind::Context,
                        source_module: module_id,
                        span: item.span,
                    });
                }
            }

            // Context protocols (declared with `context protocol`) can be used as contexts
            // for dependency injection via `using [...]` clauses.
            //

            // Regular protocols (without `context` modifier) are NOT included here as they
            // cannot be used in `using [...]` clauses.
            // Context protocols are interface-based DI with ~5-30ns overhead
            // per context call via vtable lookup in task-local storage.
            ItemKind::Protocol(proto) => {
                // Only export public context protocols
                if proto.visibility == AstVisibility::Public && proto.is_context {
                    contexts.push(ExportedContext {
                        name: Text::from(proto.name.name.as_str()),
                        kind: ContextSourceKind::Protocol,
                        source_module: module_id,
                        span: item.span,
                    });
                }
            }

            // Context groups
            ItemKind::ContextGroup(group_decl) => {
                if group_decl.visibility == AstVisibility::Public {
                    contexts.push(ExportedContext {
                        name: Text::from(group_decl.name.name.as_str()),
                        kind: ContextSourceKind::ContextGroup,
                        source_module: module_id,
                        span: item.span,
                    });
                }
            }

            // Types declared with `context type X is protocol { ... }` pattern
            // This is another way to define context protocols in Verum.
            //

            // Only context protocols (with `is_context = true`) are included here.
            // Context protocol types use `context type X is protocol { ... }` pattern.
            ItemKind::Type(type_decl) => {
                if type_decl.visibility == AstVisibility::Public {
                    // Check if this is a context protocol type definition
                    if ExportKind::for_type_body(&type_decl.body) == ExportKind::Context {
                        contexts.push(ExportedContext {
                            name: Text::from(type_decl.name.name.as_str()),
                            kind: ContextSourceKind::Protocol,
                            source_module: module_id,
                            span: item.span,
                        });
                    }
                }
            }

            _ => {}
        }
    }

    contexts
}

#[cfg(test)]
mod meta_consolidation_pins {
    use super::*;

    #[test]
    fn export_kind_round_trip_unique_and_dual_form_parsing() {
        assert_eq!(ExportKind::ALL.len(), 10);
        // Display form round-trip — `ContextGroup` uses
        // `"context group"` (with space) as its diagnostic label;
        // legacy as_str preserved verbatim.
        let mut display_seen = Vec::new();
        for v in ExportKind::ALL {
            let d = v.as_str();
            assert_eq!(
                ExportKind::from_str(d),
                Some(*v),
                "ExportKind::{:?}: display form '{}' must round-trip",
                v,
                d
            );
            assert!(
                !display_seen.contains(&d),
                "duplicate display name '{}'",
                d
            );
            display_seen.push(d);
        }
        // snake_case parse form — `"context_group"` is the
        // unambiguous parse alias for `ContextGroup`. For all other
        // variants the parse form coincides with the display form.
        for v in ExportKind::ALL {
            let p = v.meta().parse_name;
            assert_eq!(
                ExportKind::from_str(p),
                Some(*v),
                "ExportKind::{:?}: parse form '{}' must round-trip",
                v,
                p
            );
        }
        // Specific spot pins.
        assert_eq!(ExportKind::ContextGroup.as_str(), "context group");
        assert_eq!(
            ExportKind::ContextGroup.meta().parse_name,
            "context_group"
        );
        assert_eq!(
            ExportKind::from_str("context_group"),
            Some(ExportKind::ContextGroup)
        );
        assert_eq!(
            ExportKind::from_str("context group"),
            Some(ExportKind::ContextGroup)
        );
        assert!(ExportKind::from_str("__not_an_export_kind__").is_none());
    }

    #[test]
    fn context_source_kind_round_trip_unique_and_dual_form_parsing() {
        assert_eq!(ContextSourceKind::ALL.len(), 3);
        for v in ContextSourceKind::ALL {
            let d = v.as_str();
            assert_eq!(
                ContextSourceKind::from_str(d),
                Some(*v),
                "ContextSourceKind::{:?}: display '{}' round-trip",
                v,
                d
            );
            let p = v.meta().parse_name;
            assert_eq!(
                ContextSourceKind::from_str(p),
                Some(*v),
                "ContextSourceKind::{:?}: parse '{}' round-trip",
                v,
                p
            );
        }
        // Same `ContextGroup` "space vs underscore" duality as
        // ExportKind — pinned independently here so the two enums
        // stay in lockstep on the wire form.
        assert_eq!(
            ContextSourceKind::ContextGroup.as_str(),
            "context group"
        );
        assert_eq!(
            ContextSourceKind::from_str("context_group"),
            Some(ContextSourceKind::ContextGroup)
        );
    }
}
