//! Document state management for the LSP server
//!
//! Tracks the content, AST, type information, and diagnostics for each open document.
//!
//! This module provides comprehensive document tracking with:
//! - Real-time parsing and type checking
//! - Symbol table management for completion and navigation
//! - CBGR cost analysis for hover information

use dashmap::DashMap;
use parking_lot::RwLock;
use std::collections::HashMap;
use tower_lsp::lsp_types::*;
use verum_ast::{Attribute, FileId, ItemKind, LiteralKind, Module};
use verum_cbgr::{ReferenceTier, Tier0Reason};
use verum_common::{List, Map, Text};
use verum_diagnostics::Diagnostic;
use verum_types::{Type, TypeChecker};

/// A refused edit leaves both the source and its analyzed revision unchanged.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum DocumentUpdateError {
    #[error("document is not open")]
    NotOpen,
    #[error("document version {incoming} does not follow current version {current}")]
    StaleVersion { current: i32, incoming: i32 },
    #[error("change {index} has an invalid UTF-16 range")]
    InvalidRange { index: usize },
    #[error("change {index} range length {declared} differs from its UTF-16 length {actual}")]
    InvalidRangeLength {
        index: usize,
        declared: u32,
        actual: usize,
    },
}

/// One accepted change, measured only when the latency trace is enabled.
/// Keep this off the document so an old revision's phases cannot leak into
/// the next one. Parsing here is separate from the lossless token tree.
pub(crate) struct UpdateTimings {
    pub acquired: std::time::Instant,
    pub apply_us: u64,
    pub retire_us: u64,
    pub document_parse_us: u64,
    pub symbols_us: u64,
    pub typecheck_us: u64,
    pub diagnostics_us: u64,
    pub parsed: bool,
}

impl UpdateTimings {
    pub fn new(acquired: std::time::Instant) -> Self {
        Self {
            acquired, apply_us: 0, retire_us: 0, document_parse_us: 0, symbols_us: 0,
            typecheck_us: 0, diagnostics_us: 0, parsed: false,
        }
    }
}

/// Diagnostics and source captured under one document lock.
#[derive(Debug, Clone)]
pub struct DiagnosticSnapshot {
    pub analysis_revision: Option<Text>,
    pub text: String,
    pub diagnostics: List<Diagnostic>,
    pub sources: crate::diagnostics::DiagnosticSources,
    pub version: i32,
    /// Distinguishes a reopened document even when its version starts over.
    pub file_id: FileId,
}

/// Information about a symbol in the document
#[derive(Debug, Clone)]
pub struct SymbolInfo {
    /// The name of the symbol
    pub name: String,
    /// The type of the symbol (if resolved)
    pub ty: Option<Type>,
    /// The span where the symbol is defined
    pub def_span: verum_ast::Span,
    /// The kind of symbol (function, type, variable, etc.)
    pub kind: SymbolKind,
    /// Documentation string (if any)
    pub docs: Option<String>,
    /// CBGR cost estimate for this symbol (if applicable)
    pub cbgr_cost: Option<CbgrCostInfo>,
}

/// Kind of symbol in the document
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SymbolKind {
    Function,
    Type,
    Variable,
    Parameter,
    Field,
    Variant,
    Protocol,
    Module,
    Constant,
}

/// Per-variant projection for [`SymbolKind`] — classifier flags
/// partition the nine declaration categories along orthogonal
/// axes (callable / type-defining / value-bearing / member /
/// namespace).  Used by the LSP outline / completion / rename
/// surfaces to filter symbols by structural role rather than
/// per-variant matching.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SymbolKindMeta {
    /// Lower-snake-case wire form for telemetry surfaces.
    pub name: &'static str,
    /// The symbol can be *invoked* — Function singleton.  IDE
    /// completion uses this to gate `()` post-fix insertion.
    pub is_callable: bool,
    /// The symbol *introduces a type* — Type / Protocol /
    /// Variant.  Type-introducing symbols light up the
    /// type-search / "go to type definition" surface.
    pub is_type_introducing: bool,
    /// The symbol *binds a value* — Variable / Parameter /
    /// Constant.  Value bindings are the targets of
    /// assignment / dereference / reference operations.
    pub is_value_binding: bool,
    /// The symbol is a *member* of a containing declaration —
    /// Field (record member) + Variant (sum-type alternative).
    /// Members surface in the outline as nested children
    /// rather than top-level entries.
    pub is_member: bool,
    /// The symbol is a *namespace* — Module singleton.
    /// Modules are the only kind that contain other symbols
    /// recursively.
    pub is_namespace: bool,
    /// The symbol is *immutable* by language definition —
    /// Constant + Parameter (parameter immutability is
    /// enforced unless the function takes self/`&mut`).
    pub is_immutable: bool,
}

impl SymbolKind {
    /// All variants in declaration order — drives the LSP
    /// outline ordering and drift-pin tests.
    pub const ALL: &'static [Self] = &[
        Self::Function,
        Self::Type,
        Self::Variable,
        Self::Parameter,
        Self::Field,
        Self::Variant,
        Self::Protocol,
        Self::Module,
        Self::Constant,
    ];

    /// Static fact-pack.
    pub const fn meta(self) -> SymbolKindMeta {
        match self {
            SymbolKind::Function => SymbolKindMeta {
                name: "function",
                is_callable: true,
                is_type_introducing: false,
                is_value_binding: false,
                is_member: false,
                is_namespace: false,
                is_immutable: false,
            },
            SymbolKind::Type => SymbolKindMeta {
                name: "type",
                is_callable: false,
                is_type_introducing: true,
                is_value_binding: false,
                is_member: false,
                is_namespace: false,
                is_immutable: false,
            },
            SymbolKind::Variable => SymbolKindMeta {
                name: "variable",
                is_callable: false,
                is_type_introducing: false,
                is_value_binding: true,
                is_member: false,
                is_namespace: false,
                is_immutable: false,
            },
            SymbolKind::Parameter => SymbolKindMeta {
                name: "parameter",
                is_callable: false,
                is_type_introducing: false,
                is_value_binding: true,
                is_member: false,
                is_namespace: false,
                is_immutable: true,
            },
            SymbolKind::Field => SymbolKindMeta {
                name: "field",
                is_callable: false,
                is_type_introducing: false,
                is_value_binding: false,
                is_member: true,
                is_namespace: false,
                is_immutable: false,
            },
            SymbolKind::Variant => SymbolKindMeta {
                name: "variant",
                is_callable: false,
                is_type_introducing: true,
                is_value_binding: false,
                is_member: true,
                is_namespace: false,
                is_immutable: false,
            },
            SymbolKind::Protocol => SymbolKindMeta {
                name: "protocol",
                is_callable: false,
                is_type_introducing: true,
                is_value_binding: false,
                is_member: false,
                is_namespace: false,
                is_immutable: false,
            },
            SymbolKind::Module => SymbolKindMeta {
                name: "module",
                is_callable: false,
                is_type_introducing: false,
                is_value_binding: false,
                is_member: false,
                is_namespace: true,
                is_immutable: false,
            },
            SymbolKind::Constant => SymbolKindMeta {
                name: "constant",
                is_callable: false,
                is_type_introducing: false,
                is_value_binding: true,
                is_member: false,
                is_namespace: false,
                is_immutable: true,
            },
        }
    }

    /// Wire-form snake_case name via meta().
    #[inline]
    pub const fn as_str(self) -> &'static str {
        self.meta().name
    }

    /// Inverse of `as_str` — recover the kind from wire form.
    pub fn from_str(s: &str) -> Option<Self> {
        let mut i = 0;
        while i < Self::ALL.len() {
            let v = Self::ALL[i];
            if v.meta().name.as_bytes() == s.as_bytes() {
                return Some(v);
            }
            i += 1;
        }
        None
    }
}

/// CBGR cost information for a reference or operation
#[derive(Debug, Clone)]
pub struct CbgrCostInfo {
    /// Tier supplying the cost estimate. A mixed signature can also
    /// have zero-cost parameters, described separately below.
    pub tier: u8,
    /// Estimated cost per dereference in nanoseconds
    pub deref_cost_ns: u64,
    /// Description of the cost
    pub description: String,
}

/// Collect presence, not frequency. A signature cannot tell us how many
/// times a reference will be dereferenced at runtime.
#[derive(Default)]
struct SignatureTiers {
    managed: bool,
    checked: bool,
    manual: bool,
}

impl SignatureTiers {
    fn inspect(&mut self, ty: &verum_ast::Type) {
        use verum_ast::ty::{GenericArg, PathSegment, TypeKind};

        // Walk unary wrappers in place. Only branching types need storage,
        // bounded by the number of nodes in the parsed signature.
        let mut pending = List::<&verum_ast::Type>::new();
        let mut next = Some(ty);
        while let Some(ty) = next.take().or_else(|| pending.pop()) {
            match &ty.kind {
                TypeKind::Reference { inner, .. } => {
                    self.managed = true;
                    next = Some(inner);
                }
                TypeKind::CheckedReference { inner, .. } => {
                    self.checked = true;
                    next = Some(inner);
                }
                TypeKind::UnsafeReference { inner, .. } => {
                    self.manual = true;
                    next = Some(inner);
                }
                TypeKind::Path(path) => {
                    if let Some(PathSegment::Name(ident)) = path.segments.first()
                        && matches!(ident.as_str(), "Heap" | "Shared")
                    {
                        self.managed = true;
                    }
                }
                TypeKind::Generic { base, args } => {
                    next = Some(base);
                    for arg in args.iter() {
                        if let GenericArg::Type(inner) = arg {
                            pending.push(inner);
                        }
                    }
                }
                TypeKind::Tuple(elems) => pending.extend(elems.iter()),
                TypeKind::Slice(inner)
                | TypeKind::Array { element: inner, .. }
                | TypeKind::Refined { base: inner, .. } => next = Some(inner),
                _ => {}
            }
        }
    }

    fn cost(self) -> Option<CbgrCostInfo> {
        // Managed references carry the check. With only zero-cost references,
        // surface the manual proof obligation first if one exists.
        let mut cost = if self.managed {
            CbgrCostInfo::tier0()
        } else if self.manual {
            CbgrCostInfo::tier2()
        } else if self.checked {
            CbgrCostInfo::tier1()
        } else {
            return None;
        };
        if self.checked && cost.tier != 1 {
            cost.description
                .push_str(". Tier 1 (`&checked`) references are statically verified");
        }
        if self.manual && cost.tier != 2 {
            cost.description
                .push_str(". Tier 2 (`&unsafe`) references require a manual safety proof");
        }
        Some(cost)
    }
}

impl CbgrCostInfo {
    /// Create cost info for Tier 0 (CBGR-managed) references
    pub fn tier0() -> Self {
        Self {
            tier: 0,
            deref_cost_ns: ReferenceTier::tier0(Tier0Reason::NotAnalyzed).overhead_ns(),
            description: "CBGR-managed reference with an estimated runtime check cost".to_string(),
        }
    }

    /// Create cost info for Tier 1 (checked) references
    pub fn tier1() -> Self {
        Self {
            tier: 1,
            deref_cost_ns: ReferenceTier::Tier1.overhead_ns(),
            description: "Statically-verified reference (0ns overhead)".to_string(),
        }
    }

    /// Create cost info for Tier 2 (unsafe) references
    pub fn tier2() -> Self {
        Self {
            tier: 2,
            deref_cost_ns: ReferenceTier::Tier2.overhead_ns(),
            description: "Unsafe reference (0ns overhead, manual safety)".to_string(),
        }
    }
}

/// Metadata for a method or associated function on a type, populated from
/// parsed `implement` blocks and `TypeChecker::get_inherent_methods()`.
#[derive(Debug, Clone)]
pub struct MethodInfo {
    pub name: Text,
    pub owner_type: Text,
    pub protocol: Option<Text>,
    pub signature: Text,
    pub return_type: Option<Text>,
    pub is_static: bool,
    pub has_non_self_params: bool,
    pub contexts: List<Text>,
    pub requires: List<Text>,
    pub ensures: List<Text>,
    pub docs: Option<Text>,
    pub def_span: Option<verum_ast::Span>,
}

/// A local variable or function parameter with its inferred type and lexical scope.
#[derive(Debug, Clone)]
pub struct LocalBinding {
    pub name: Text,
    pub ty: Type,
    pub def_span: verum_ast::Span,
    pub scope_span: verum_ast::Span,
    pub is_param: bool,
}

/// Stores the parsed and analyzed state of a document
pub struct DocumentState {
    // Keep the Markdown parser off the keystroke path. Discard this index
    // together with its AST even if the source length did not change.
    api_docs: std::sync::OnceLock<verum_modules::documentation::Documentation>,
    pub source_mode: verum_common::source_mode::SourceMode,
    pub analysis_revision: Option<Text>,
    /// Exact module namespace used by the checker to qualify inferred types.
    pub(crate) project_module_path: Option<Text>,
    pub library_metadata: Option<crate::library_metadata::LibraryIdentity>,
    pub project_bindings: List<crate::project_context::ProjectBinding>,
    pub mount_resolutions: std::collections::BTreeMap<u32, crate::project_context::MountResolution>,
    /// The full text content of the document
    pub text: String,
    /// The parsed AST (if parsing succeeded)
    pub module: Option<Module>,
    /// Parsed diagnostics (syntax and type errors)
    pub diagnostics: List<Diagnostic>,
    pub diagnostic_sources: crate::diagnostics::DiagnosticSources,
    /// Version number (incremented on each edit)
    pub version: i32,
    /// The file ID assigned to this document
    pub file_id: FileId,
    /// Symbol table: maps symbol names to their info
    pub symbols: HashMap<String, SymbolInfo>,
    /// Type information for expressions (maps byte offset to type)
    pub type_info: HashMap<usize, Type>,
    /// Span-accurate expression/pattern types sorted from innermost (shortest span) outward.
    pub expr_types: List<(verum_ast::Span, Type)>,
    /// Scoped local variable and parameter bindings with their resolved types.
    pub local_bindings: List<LocalBinding>,
    /// Methods and associated functions indexed by owner type name (from AST `implement`
    /// blocks and `TypeChecker::get_inherent_methods()`).
    pub type_methods: Map<Text, List<MethodInfo>>,
    /// Wall time of the most recent lex+parse, in microseconds.
    ///
    /// Measured, not estimated: `verum/getProfile` reports this figure
    /// directly, and a profile panel must never show a number that was
    /// derived from document size instead of a clock (T1137).
    pub last_parse_us: u64,
    /// Wall time of the most recent type-check pass, in microseconds.
    /// Measured on the same terms as `last_parse_us`.
    pub last_type_check_us: u64,
    /// Completed project checks in this document incarnation (not cache hits).
    pub project_check_count: u64,
}

// Implement Debug manually since Type doesn't implement Debug
impl std::fmt::Debug for DocumentState {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("DocumentState")
            .field(
                "text",
                &format!("{}...", &self.text.chars().take(50).collect::<String>()),
            )
            .field("module", &self.module.is_some())
            .field("diagnostics", &self.diagnostics.len())
            .field("version", &self.version)
            .field("file_id", &self.file_id)
            .field("symbols", &self.symbols.len())
            .field("type_info", &self.type_info.len())
            .finish()
    }
}

impl DocumentState {
    /// Create a new document state from text
    pub fn new(text: String, version: i32, file_id: FileId) -> Self {
        Self::with_source_mode(text, version, file_id, Default::default())
    }

    pub fn with_source_mode(
        text: String,
        version: i32,
        file_id: FileId,
        source_mode: verum_common::source_mode::SourceMode,
    ) -> Self {
        Self::with_source_mode_checked(text, version, file_id, source_mode, true)
    }

    /// Create a document state that parses and builds its symbol table without
    /// running the standalone type checker — used when project-level refresh
    /// runs immediately afterwards (T5584 / M4A Stage 4).
    pub(crate) fn with_source_mode_parsed_only(
        text: String,
        version: i32,
        file_id: FileId,
        source_mode: verum_common::source_mode::SourceMode,
    ) -> Self {
        Self::with_source_mode_checked(text, version, file_id, source_mode, false)
    }

    fn with_source_mode_checked(
        text: String,
        version: i32,
        file_id: FileId,
        source_mode: verum_common::source_mode::SourceMode,
        run_typecheck: bool,
    ) -> Self {
        let mut state = Self::empty(text, version, file_id, source_mode);
        state.reparse_with_check(run_typecheck, None);
        state
    }

    fn empty(
        text: String,
        version: i32,
        file_id: FileId,
        source_mode: verum_common::source_mode::SourceMode,
    ) -> Self {
        Self {
            source_mode,
            analysis_revision: None,
            project_module_path: None,
            library_metadata: None,
            api_docs: Default::default(),
            project_bindings: List::new(),
            mount_resolutions: Default::default(),
            text,
            module: None,
            diagnostics: List::new(),
            diagnostic_sources: verum_common::Shared::new(verum_common::Map::new()),
            version,
            file_id,
            symbols: HashMap::new(),
            type_info: HashMap::new(),
            expr_types: List::new(),
            local_bindings: List::new(),
            type_methods: Map::new(),
            last_parse_us: 0,
            last_type_check_us: 0,
            project_check_count: 0,
        }
    }

    /// Update the document text and reparse
    pub fn update(&mut self, text: String, version: i32) {
        if let Err(error) = self.try_update(text, version) {
            tracing::warn!(%error, "Refused document update");
        }
    }

    pub fn try_update(&mut self, text: String, version: i32) -> Result<(), DocumentUpdateError> {
        self.try_apply_changes(
            vec![TextDocumentContentChangeEvent {
                range: None,
                range_length: None,
                text,
            }],
            version,
        )
    }

    /// Apply incremental changes to the document
    pub fn apply_changes(&mut self, changes: Vec<TextDocumentContentChangeEvent>, version: i32) {
        if let Err(error) = self.try_apply_changes(changes, version) {
            tracing::warn!(%error, "Refused document changes");
        }
    }

    /// Validate the complete batch before committing it. Ranges in a batch
    /// refer to the document produced by the preceding change, as LSP requires.
    pub fn try_apply_changes(
        &mut self,
        changes: Vec<TextDocumentContentChangeEvent>,
        version: i32,
    ) -> Result<(), DocumentUpdateError> {
        self.try_apply_changes_with_check(changes, version, true, None)
    }

    fn try_apply_changes_with_check(
        &mut self,
        changes: Vec<TextDocumentContentChangeEvent>,
        version: i32,
        run_typecheck: bool,
        timings: Option<&mut UpdateTimings>,
    ) -> Result<(), DocumentUpdateError> {
        if version <= self.version {
            return Err(DocumentUpdateError::StaleVersion {
                current: self.version,
                incoming: version,
            });
        }
        let mut text = self.text.clone();
        for (index, change) in changes.into_iter().enumerate() {
            if let Some(range) = change.range {
                let span =
                    verum_common::span_utils::lsp::lsp_range_to_span(range, &text, self.file_id)
                        .ok_or(DocumentUpdateError::InvalidRange { index })?;
                let range = span.start as usize..span.end as usize;
                if let Some(declared) = change.range_length {
                    let actual = text[range.clone()].encode_utf16().count();
                    if declared as usize != actual {
                        return Err(DocumentUpdateError::InvalidRangeLength {
                            index,
                            declared,
                            actual,
                        });
                    }
                }
                text.replace_range(range, &change.text);
            } else {
                text = change.text;
            }
        }
        self.text = text;
        self.version = version;
        self.reparse_with_check(run_typecheck, timings);
        Ok(())
    }

    /// Convert LSP Position to byte offset
    pub fn position_to_offset(&self, position: Position) -> u32 {
        verum_common::span_utils::lsp::lsp_position_to_offset(position, &self.text)
            .unwrap_or(self.text.len()) as u32
    }

    /// Reparse the document and update diagnostics
    #[allow(dead_code)]
    fn reparse(&mut self) {
        self.reparse_with_check(true, None);
    }

    fn reparse_with_check(&mut self, run_typecheck: bool, mut timings: Option<&mut UpdateTimings>) {
        let retiring = timings.as_ref().map(|_| std::time::Instant::now());
        self.module = None;
        self.api_docs.take();
        self.analysis_revision = None;
        self.project_module_path = None;
        self.library_metadata = None;
        self.project_bindings.clear();
        self.mount_resolutions.clear();
        self.diagnostics.clear();
        self.diagnostic_sources = verum_common::Shared::new(verum_common::Map::new());
        self.symbols.clear();
        self.type_info.clear();
        self.expr_types.clear();
        self.local_bindings.clear();
        self.type_methods.clear();

        // Parse the document
        let parse_started = std::time::Instant::now();
        let parse_result = crate::source_parsing::parse_with_mode(&self.text, self.file_id, self.source_mode);
        let parsed = std::time::Instant::now();
        self.last_parse_us = (parsed - parse_started).as_micros() as u64;

        if let (Some(t), Some(retiring)) = (timings.as_mut(), retiring) {
            t.apply_us = (retiring - t.acquired).as_micros() as u64;
            t.retire_us = (parse_started - retiring).as_micros() as u64;
            t.document_parse_us = self.last_parse_us;
            t.parsed = parse_result.is_ok();
        }

        match parse_result {
            Ok(module) => {
                // Both passes borrow this revision. Move it into the
                // document once instead of cloning the AST on every edit.
                self.build_symbol_table(&module);
                if let Some(t) = timings.as_mut() {
                    t.symbols_us = parsed.elapsed().as_micros() as u64;
                }

                // Perform standalone type checking only when project refresh will
                // not immediately supersede it (T5584 / M4A Stage 4).
                if run_typecheck {
                    let type_check_started = std::time::Instant::now();
                    self.run_type_checker(&module);
                    self.last_type_check_us = type_check_started.elapsed().as_micros() as u64;
                    if let Some(t) = timings {
                        t.typecheck_us = self.last_type_check_us;
                    }
                } else {
                    self.last_type_check_us = 0;
                }
                self.module = Some(module);
            }
            Err(parse_errors) => {
                // No type-check ran this round. Leaving the previous
                // round's figure in place would report a stale duration
                // as if it were current (T1137).
                self.last_type_check_us = 0;

                // Convert parse errors to diagnostics
                for error in parse_errors {
                    self.diagnostics
                        .push(crate::source_parsing::diagnostic(error, &self.text));
                }
                if let Some(t) = timings {
                    t.diagnostics_us = parsed.elapsed().as_micros() as u64;
                }
            }
        }
    }

    /// Build symbol table from parsed AST
    pub(crate) fn api_docs(&self) -> Option<&verum_modules::documentation::Documentation> {
        let module = self.module.as_ref()?;
        Some(self.api_docs.get_or_init(|| verum_modules::documentation::collect(module, &self.text)))
    }

    fn build_symbol_table(&mut self, module: &Module) {
        use verum_ast::decl::TypeDeclBody;

        for item in module.items.iter() {
            match &item.kind {
                ItemKind::Function(func) => {
                    // Determine CBGR cost based on reference types in signature
                    let cbgr_cost = self.analyze_function_cbgr_cost(func);

                    // Extract documentation from attributes
                    let docs = self.extract_doc_from_attributes(&item.attributes);

                    let symbol = SymbolInfo {
                        name: func.name.as_str().to_string(),
                        ty: None, // Will be filled by type checker
                        def_span: func.span,
                        kind: SymbolKind::Function,
                        docs,
                        cbgr_cost,
                    };
                    self.symbols.insert(func.name.as_str().to_string(), symbol);

                    // Add parameters to symbol table
                    for param in func.params.iter() {
                        if let verum_ast::decl::FunctionParamKind::Regular { pattern, .. } =
                            &param.kind
                            && let verum_ast::PatternKind::Ident { name, .. } = &pattern.kind
                        {
                            let param_symbol = SymbolInfo {
                                name: name.as_str().to_string(),
                                ty: None,
                                def_span: pattern.span,
                                kind: SymbolKind::Parameter,
                                docs: None,
                                cbgr_cost: None,
                            };
                            self.symbols.insert(name.as_str().to_string(), param_symbol);
                        }
                    }
                }
                ItemKind::Type(type_decl) => {
                    // Extract documentation from attributes
                    let docs = self.extract_doc_from_attributes(&item.attributes);

                    let symbol = SymbolInfo {
                        name: type_decl.name.as_str().to_string(),
                        ty: None,
                        def_span: type_decl.span,
                        kind: if type_decl.body.is_protocol() {
                            SymbolKind::Protocol
                        } else {
                            SymbolKind::Type
                        },
                        docs,
                        cbgr_cost: None,
                    };
                    self.symbols
                        .insert(type_decl.name.as_str().to_string(), symbol);

                    // Add variant constructors and record fields
                    match &type_decl.body {
                        TypeDeclBody::Variant(variants) => {
                            for variant in variants {
                                let variant_symbol = SymbolInfo {
                                    name: variant.name.as_str().to_string(),
                                    ty: None,
                                    def_span: variant.span,
                                    kind: SymbolKind::Variant,
                                    docs: None,
                                    cbgr_cost: None,
                                };
                                let full_name = format!(
                                    "{}.{}",
                                    type_decl.name.as_str(),
                                    variant.name.as_str()
                                );
                                self.symbols.insert(full_name, variant_symbol);
                            }
                        }
                        TypeDeclBody::Record(fields) => {
                            for field in fields {
                                let field_symbol = SymbolInfo {
                                    name: field.name.as_str().to_string(),
                                    ty: None,
                                    def_span: field.span,
                                    kind: SymbolKind::Field,
                                    docs: None,
                                    cbgr_cost: None,
                                };
                                let full_name =
                                    format!("{}.{}", type_decl.name.as_str(), field.name.as_str());
                                self.symbols.insert(full_name, field_symbol);
                            }
                        }
                        _ => {}
                    }
                }
                ItemKind::Protocol(protocol) => {
                    // Extract documentation from attributes
                    let docs = self.extract_doc_from_attributes(&item.attributes);

                    let symbol = SymbolInfo {
                        name: protocol.name.as_str().to_string(),
                        ty: None,
                        def_span: protocol.span,
                        kind: SymbolKind::Protocol,
                        docs,
                        cbgr_cost: None,
                    };
                    self.symbols
                        .insert(protocol.name.as_str().to_string(), symbol);
                }
                ItemKind::Const(const_decl) => {
                    // Extract documentation from attributes
                    let docs = self.extract_doc_from_attributes(&item.attributes);

                    let symbol = SymbolInfo {
                        name: const_decl.name.as_str().to_string(),
                        ty: None,
                        def_span: const_decl.span,
                        kind: SymbolKind::Constant,
                        docs,
                        cbgr_cost: None,
                    };
                    self.symbols
                        .insert(const_decl.name.as_str().to_string(), symbol);
                }
                ItemKind::Module(mod_decl) => {
                    // Extract documentation from attributes
                    let docs = self.extract_doc_from_attributes(&item.attributes);

                    let symbol = SymbolInfo {
                        name: mod_decl.name.as_str().to_string(),
                        ty: None,
                        def_span: mod_decl.span,
                        kind: SymbolKind::Module,
                        docs,
                        cbgr_cost: None,
                    };
                    self.symbols
                        .insert(mod_decl.name.as_str().to_string(), symbol);
                }
                ItemKind::Impl(impl_decl) => {
                    use verum_ast::decl::ImplItemKind;
                    if let Some((owner_type, protocol_name)) =
                        extract_impl_target_name(&impl_decl.kind)
                    {
                        for impl_item in impl_decl.items.iter() {
                            match &impl_item.kind {
                                ImplItemKind::Function(func) => {
                                    let docs = self
                                        .extract_doc_from_attributes(&impl_item.attributes)
                                        .or_else(|| {
                                            self.extract_doc_from_attributes(&func.attributes)
                                        });
                                    let cbgr_cost = self.analyze_function_cbgr_cost(func);
                                    let method_name = func.name.as_str();
                                    let qualified = format!("{}.{}", owner_type, method_name);
                                    self.symbols.insert(
                                        qualified,
                                        SymbolInfo {
                                            name: method_name.to_string(),
                                            ty: None,
                                            def_span: func.span,
                                            kind: SymbolKind::Function,
                                            docs: docs.clone(),
                                            cbgr_cost,
                                        },
                                    );
                                    let signature =
                                        crate::ast_format::format_function_signature(func);
                                    let return_type = func
                                        .return_type
                                        .as_ref()
                                        .map(|ty| Text::from(crate::ast_format::format_type(ty)));
                                    let is_static = !func.is_method();
                                    let has_non_self_params = func.params.iter().any(|p| {
                                        matches!(
                                            p.kind,
                                            verum_ast::decl::FunctionParamKind::Regular { .. }
                                        )
                                    });
                                    let contexts: List<Text> = func
                                        .contexts
                                        .iter()
                                        .map(|c| {
                                            Text::from(
                                                crate::ast_format::format_context_requirement(c),
                                            )
                                        })
                                        .collect();
                                    let requires: List<Text> = func
                                        .requires
                                        .iter()
                                        .map(|e| Text::from(crate::ast_format::format_expr(e)))
                                        .collect();
                                    let ensures: List<Text> = func
                                        .ensures
                                        .iter()
                                        .map(|e| Text::from(crate::ast_format::format_expr(e)))
                                        .collect();
                                    self.type_methods
                                        .entry(owner_type.clone())
                                        .or_default()
                                        .push(MethodInfo {
                                            name: Text::from(method_name),
                                            owner_type: owner_type.clone(),
                                            protocol: protocol_name.clone(),
                                            signature: Text::from(signature),
                                            return_type,
                                            is_static,
                                            has_non_self_params,
                                            contexts,
                                            requires,
                                            ensures,
                                            docs: docs.map(Text::from),
                                            def_span: Some(func.span),
                                        });
                                }
                                ImplItemKind::Const { name, .. } => {
                                    let qualified = format!("{}.{}", owner_type, name.as_str());
                                    self.symbols.insert(
                                        qualified,
                                        SymbolInfo {
                                            name: name.as_str().to_string(),
                                            ty: None,
                                            def_span: impl_item.span,
                                            kind: SymbolKind::Constant,
                                            docs: self
                                                .extract_doc_from_attributes(&impl_item.attributes),
                                            cbgr_cost: None,
                                        },
                                    );
                                }
                                ImplItemKind::Type { name, .. } => {
                                    let qualified = format!("{}.{}", owner_type, name.as_str());
                                    self.symbols.insert(
                                        qualified,
                                        SymbolInfo {
                                            name: name.as_str().to_string(),
                                            ty: None,
                                            def_span: impl_item.span,
                                            kind: SymbolKind::Type,
                                            docs: self
                                                .extract_doc_from_attributes(&impl_item.attributes),
                                            cbgr_cost: None,
                                        },
                                    );
                                }
                                _ => {}
                            }
                        }
                    }
                }
                ItemKind::Context(ctx_decl) => {
                    let docs = self.extract_doc_from_attributes(&item.attributes);
                    self.symbols.insert(
                        ctx_decl.name.as_str().to_string(),
                        SymbolInfo {
                            name: ctx_decl.name.as_str().to_string(),
                            ty: None,
                            def_span: ctx_decl.span,
                            kind: SymbolKind::Protocol,
                            docs,
                            cbgr_cost: None,
                        },
                    );
                }
                ItemKind::Static(static_decl) => {
                    let docs = self.extract_doc_from_attributes(&item.attributes);
                    self.symbols.insert(
                        static_decl.name.as_str().to_string(),
                        SymbolInfo {
                            name: static_decl.name.as_str().to_string(),
                            ty: None,
                            def_span: static_decl.span,
                            kind: SymbolKind::Constant,
                            docs,
                            cbgr_cost: None,
                        },
                    );
                }
                ItemKind::Theorem(decl) => {
                    let docs = self.extract_doc_from_attributes(&item.attributes);
                    self.symbols.insert(
                        decl.name.as_str().to_string(),
                        SymbolInfo {
                            name: decl.name.as_str().to_string(),
                            ty: None,
                            def_span: decl.span,
                            kind: SymbolKind::Function,
                            docs,
                            cbgr_cost: None,
                        },
                    );
                }
                ItemKind::Lemma(decl) => {
                    let docs = self.extract_doc_from_attributes(&item.attributes);
                    self.symbols.insert(
                        decl.name.as_str().to_string(),
                        SymbolInfo {
                            name: decl.name.as_str().to_string(),
                            ty: None,
                            def_span: decl.span,
                            kind: SymbolKind::Function,
                            docs,
                            cbgr_cost: None,
                        },
                    );
                }
                ItemKind::Corollary(decl) => {
                    let docs = self.extract_doc_from_attributes(&item.attributes);
                    self.symbols.insert(
                        decl.name.as_str().to_string(),
                        SymbolInfo {
                            name: decl.name.as_str().to_string(),
                            ty: None,
                            def_span: decl.span,
                            kind: SymbolKind::Function,
                            docs,
                            cbgr_cost: None,
                        },
                    );
                }
                ItemKind::Axiom(decl) => {
                    let docs = self.extract_doc_from_attributes(&item.attributes);
                    self.symbols.insert(
                        decl.name.as_str().to_string(),
                        SymbolInfo {
                            name: decl.name.as_str().to_string(),
                            ty: None,
                            def_span: decl.span,
                            kind: SymbolKind::Function,
                            docs,
                            cbgr_cost: None,
                        },
                    );
                }
                _ => {}
            }
        }
    }

    /// Analyze CBGR cost for a function based on its reference types
    fn analyze_function_cbgr_cost(&self, func: &verum_ast::FunctionDecl) -> Option<CbgrCostInfo> {
        use verum_ast::decl::FunctionParamKind;

        let mut tiers = SignatureTiers::default();
        for param in func.params.iter() {
            match &param.kind {
                FunctionParamKind::Regular { ty, .. } => tiers.inspect(ty),
                FunctionParamKind::SelfRef | FunctionParamKind::SelfRefMut => tiers.managed = true,
                FunctionParamKind::SelfRefChecked | FunctionParamKind::SelfRefCheckedMut => {
                    tiers.checked = true;
                }
                FunctionParamKind::SelfRefUnsafe | FunctionParamKind::SelfRefUnsafeMut => {
                    tiers.manual = true;
                }
                FunctionParamKind::SelfValue
                | FunctionParamKind::SelfValueMut
                | FunctionParamKind::SelfOwn
                | FunctionParamKind::SelfOwnMut => {}
            }
        }
        if let Some(ret_ty) = &func.return_type {
            tiers.inspect(ret_ty);
        }
        tiers.cost()
    }

    /// Extract documentation from item attributes
    ///
    /// Searches for doc comment attributes (/// or //!) and combines them into
    /// a single documentation string.
    fn extract_doc_from_attributes(&self, attributes: &[Attribute]) -> Option<String> {
        let mut doc_lines = Vec::new();

        for attr in attributes.iter() {
            // Check for doc attribute
            if attr.is_named("doc") {
                // Extract doc comment text from attribute args
                if let Some(ref args) = attr.args {
                    for arg in args.iter() {
                        // Doc comments are typically stored as string literal expressions
                        if let verum_ast::expr::ExprKind::Literal(lit) = &arg.kind
                            && let LiteralKind::Text(text) = &lit.kind
                        {
                            doc_lines.push(text.to_string());
                        }
                    }
                }
            }
        }

        if doc_lines.is_empty() {
            None
        } else {
            Some(doc_lines.join("\n"))
        }
    }

    /// Run type checker on the module
    fn run_type_checker(&mut self, module: &Module) {
        let mut type_checker = TypeChecker::new();

        // Register builtins (primitives like Int, Float, Bool, Text, etc.)
        // and built-in functions like print, assert, panic
        type_checker.register_builtins();

        self.check_module_types(module, &mut type_checker);
    }

    pub(crate) fn check_project(
        &mut self,
        checker: &mut TypeChecker,
        module: &Module,
        revision: Text,
    ) -> verum_types::Result<()> {
        let started = std::time::Instant::now();
        self.check_module_types(module, checker);
        self.last_type_check_us = started.elapsed().as_micros() as u64;
        checker.check_analysis_control()?;
        self.analysis_revision = Some(revision);
        Ok(())
    }

    fn check_module_types(&mut self, module: &Module, type_checker: &mut TypeChecker) {
        let sources = self.diagnostic_sources.clone();
        let current_text = &self.text;
        let current_id = self.file_id;
        let convert = |span: verum_ast::Span| {
            if let Some(source) = sources.get(&span.file_id) {
                verum_common::span_utils::span_to_line_col_span(span, &source.text, source.uri.as_str())
            } else if span.file_id == current_id {
                verum_common::span_utils::span_to_line_col_span(span, current_text, "")
            } else {
                verum_common::span::LineColSpan::new("<generated>", 0, 0, 0)
            }
        };
        let diagnostic = |error: &verum_types::TypeError| {
            error.source_diagnostic(module, |error| error.to_diagnostic_with_span(Some(convert)))
        };
        let declarations = type_checker.prepare_module_declarations(module);
        for error in &declarations {
            self.diagnostics.push(diagnostic(error));
        }
        // Unsaved buffers retain their own imports while checking bodies.
        let header = module.file_header_index();
        let completed = type_checker.with_module_declarations(module, |type_checker| {
            for (index, item) in module.items.iter().enumerate() {
                if Some(index) == header { continue; }
                if type_checker.check_analysis_control().is_err() {
                    return false;
                }
                if let Some(type_error) = type_checker.body_diagnostic(item, &declarations) {
                    self.diagnostics.push(diagnostic(&type_error));
                }
            }
            true
        });
        if !completed { return; }

        // Statement recovery, exhaustiveness and ambiguity checks report via
        // the checker's diagnostic channel even when check_item returns Ok.
        // Render its source errors with this revision, as the compiler does.
        for error in type_checker.take_deferred_errors() {
            self.diagnostics.push(diagnostic(&error));
        }
        for (name, symbol) in &mut self.symbols {
            if matches!(symbol.kind, SymbolKind::Field) {
                symbol.ty = name.rsplit_once('.').and_then(|(owner, field)|
                    type_checker.local_record_field(owner, field)).cloned();
                continue;
            }
            symbol.ty = if symbol.kind.meta().is_type_introducing {
                type_checker.resolved_type(name).cloned()
            } else {
                None
            }
            .or_else(|| {
                type_checker
                    .ctx_env_lookup(name)
                    .map(|scheme| scheme.ty.clone())
            });
        }
        self.diagnostics.extend(type_checker.render_diagnostics(diagnostic));
        let mut seen = std::collections::HashSet::new();
        self.diagnostics
            .retain(|diagnostic| seen.insert(diagnostic.compute_dedup_key()));

        // Merge inherent methods discovered by the type checker (both user impls
        // and loaded stdlib/builtin types) and populate expression/binding types
        // using read-only inspection so `type_checker` state is never mutated.
        self.merge_type_checker_methods(type_checker);
        self.populate_expression_types(module, Some(&*type_checker));
    }

    /// Populate symbols, methods, and AST-derived expression/binding types from
    /// an already-parsed `self.module` without running the parser again.
    pub fn populate_ast_metadata(&mut self) {
        let Some(module) = self.module.clone() else {
            return;
        };
        if self.symbols.is_empty() {
            self.build_symbol_table(&module);
        }
        if self.expr_types.is_empty() && self.local_bindings.is_empty() {
            self.populate_expression_types(&module, None);
        }
    }

    /// Merge inherent methods from `TypeChecker::get_inherent_methods()` into
    /// `self.type_methods` and attach resolved method types to `self.symbols`.
    fn merge_type_checker_methods(&mut self, type_checker: &TypeChecker) {
        let inherent = type_checker.get_inherent_methods();
        let guard = inherent.read();
        for (owner_type, methods) in guard.iter() {
            if owner_type.starts_with("__") {
                continue;
            }
            let entry = self.type_methods.entry(owner_type.clone()).or_default();
            for (method_key, scheme) in methods.iter() {
                let (is_static, raw_name) =
                    if let Some(stripped) = method_key.as_str().strip_prefix("$static$") {
                        (true, stripped)
                    } else {
                        (false, method_key.as_str())
                    };
                if raw_name.is_empty() || raw_name.starts_with("__") {
                    continue;
                }
                let qualified = format!("{}.{}", owner_type, raw_name);
                if let Some(sym) = self.symbols.get_mut(&qualified)
                    && sym.ty.is_none()
                {
                    sym.ty = Some(scheme.ty.clone());
                }
                if entry.iter().any(|m| m.name.as_str() == raw_name && m.is_static == is_static) {
                    continue;
                }
                let (signature, return_type, has_non_self_params) =
                    format_scheme_method_signature(raw_name, &scheme.ty, is_static);
                entry.push(MethodInfo {
                    name: Text::from(raw_name),
                    owner_type: owner_type.clone(),
                    protocol: None,
                    signature,
                    return_type,
                    is_static,
                    has_non_self_params,
                    contexts: List::new(),
                    requires: List::new(),
                    ensures: List::new(),
                    docs: None,
                    def_span: None,
                });
            }
        }
    }

    /// Populate `self.type_info`, `self.expr_types`, and `self.local_bindings`
    /// by walking the parsed module with a bounded depth limit (read-only over `TypeChecker`).
    fn populate_expression_types(
        &mut self,
        module: &Module,
        type_checker: Option<&TypeChecker>,
    ) {
        self.type_info.clear();
        self.expr_types.clear();
        self.local_bindings.clear();

        let mut collector = ExprTypeCollector {
            module,
            symbols: &self.symbols,
            type_methods: &self.type_methods,
            type_checker,
            scopes: Vec::new(),
            expr_types: List::new(),
            local_bindings: List::new(),
            param_types: Map::new(),
        };
        collector.collect_module();

        let ExprTypeCollector {
            mut expr_types,
            local_bindings,
            param_types,
            ..
        } = collector;

        // Sort shortest spans first so offset lookup naturally picks the innermost expression.
        expr_types.sort_by_key(|(span, _)| span.end.saturating_sub(span.start));

        for (span, ty) in &expr_types {
            // Preserve the innermost (first after sort) type at each start offset.
            self.type_info
                .entry(span.start as usize)
                .or_insert_with(|| ty.clone());
        }
        for (param_name, ty) in param_types {
            if let Some(sym) = self.symbols.get_mut(param_name.as_str())
                && sym.ty.is_none()
            {
                sym.ty = Some(ty);
            }
        }
        self.expr_types = expr_types;
        self.local_bindings = local_bindings;
    }

    /// Get symbol info by name
    pub fn get_symbol(&self, name: &str) -> Option<&SymbolInfo> {
        self.symbols.get(name)
    }

    /// Get type at a specific byte offset (checks innermost expression span first).
    pub fn get_type_at_offset(&self, offset: usize) -> Option<&Type> {
        self.get_type_span_at_offset(offset)
            .map(|(_, ty)| ty)
            .or_else(|| self.type_info.get(&offset))
    }

    /// Get the innermost expression span and inferred type covering `offset`.
    pub fn get_type_span_at_offset(&self, offset: usize) -> Option<(verum_ast::Span, &Type)> {
        let offset_u32 = u32::try_from(offset).ok()?;
        // `expr_types` is sorted by span length ascending, so the first match is innermost.
        for (span, ty) in &self.expr_types {
            if span.start <= offset_u32 && offset_u32 <= span.end && span.start < span.end {
                return Some((*span, ty));
            }
        }
        None
    }

    /// Resolve the type of a local variable, parameter, or top-level symbol at `offset`.
    pub fn resolve_binding_type_at(&self, name: &str, offset: usize) -> Option<Type> {
        if let Some(binding) = self.local_binding_at(name, u32::try_from(offset).ok()?) {
            return Some(binding.ty.clone());
        }
        self.symbols.get(name)?.ty.clone()
    }

    pub(crate) fn local_binding_at(&self, name: &str, offset_u32: u32) -> Option<&LocalBinding> {
        // Choose the innermost lexical scope containing `offset` where `name` is in scope.
        let mut best: Option<&LocalBinding> = None;
        for binding in &self.local_bindings {
            if binding.name.as_str() != name {
                continue;
            }
            let in_scope = binding.scope_span.start <= offset_u32
                && offset_u32 <= binding.scope_span.end
                && (binding.is_param || binding.def_span.start <= offset_u32);
            if !in_scope {
                continue;
            }
            let replace = match best {
                None => true,
                Some(prev) => {
                    let prev_len = prev.scope_span.end.saturating_sub(prev.scope_span.start);
                    let cur_len = binding.scope_span.end.saturating_sub(binding.scope_span.start);
                    cur_len < prev_len
                        || (cur_len == prev_len && binding.def_span.start >= prev.def_span.start)
                }
            };
            if replace {
                best = Some(binding);
            }
        }
        best
    }

    /// If `offset` is inside an `implement` block, return its target type name.
    pub fn enclosing_impl_type_at(&self, offset: usize) -> Option<Text> {
        let offset_u32 = u32::try_from(offset).ok()?;
        let module = self.module.as_ref()?;
        for item in &module.items {
            if let ItemKind::Impl(impl_decl) = &item.kind
                && item.span.start <= offset_u32
                && offset_u32 <= item.span.end
            {
                return extract_impl_target_name(&impl_decl.kind).map(|(owner, _)| owner);
            }
        }
        None
    }

    /// Return all known methods and associated functions for `type_name`
    /// (combining local `implement` blocks, `TypeChecker::get_inherent_methods()`,
    /// and canonical Verum stdlib methods for built-in types).
    pub fn methods_for_type(&self, type_name: &str) -> List<MethodInfo> {
        let mut result: List<MethodInfo> = self
            .type_methods
            .get(&Text::from(type_name))
            .cloned()
            .unwrap_or_default();
        for builtin in builtin_stdlib_methods(type_name) {
            if !result
                .iter()
                .any(|m| m.name == builtin.name && m.is_static == builtin.is_static)
            {
                result.push(builtin);
            }
        }
        result
    }

    /// Find an AST method declaration inside an `implement` block.
    pub fn find_method_decl(
        &self,
        type_name: Option<&str>,
        method_name: &str,
    ) -> Option<(&verum_ast::FunctionDecl, Text, Option<Text>, Option<String>)> {
        use verum_ast::decl::ImplItemKind;
        let module = self.module.as_ref()?;
        for item in &module.items {
            if let ItemKind::Impl(impl_decl) = &item.kind
                && let Some((owner, protocol)) = extract_impl_target_name(&impl_decl.kind)
            {
                if let Some(expected) = type_name
                    && owner.as_str() != expected
                {
                    continue;
                }
                for impl_item in &impl_decl.items {
                    if let ImplItemKind::Function(func) = &impl_item.kind
                        && func.name.as_str() == method_name
                    {
                        let docs = self
                            .extract_doc_from_attributes(&impl_item.attributes)
                            .or_else(|| self.extract_doc_from_attributes(&func.attributes));
                        return Some((func, owner, protocol, docs));
                    }
                }
            }
        }
        None
    }

    /// Find the AST method declaration whose name span contains `offset`.
    pub fn find_method_at_offset(
        &self,
        offset: usize,
    ) -> Option<(&verum_ast::FunctionDecl, Text, Option<Text>, Option<String>)> {
        use verum_ast::decl::ImplItemKind;
        let offset_u32 = u32::try_from(offset).ok()?;
        let module = self.module.as_ref()?;
        for item in &module.items {
            if let ItemKind::Impl(impl_decl) = &item.kind
                && item.span.start <= offset_u32
                && offset_u32 <= item.span.end
                && let Some((owner, protocol)) = extract_impl_target_name(&impl_decl.kind)
            {
                for impl_item in &impl_decl.items {
                    if let ImplItemKind::Function(func) = &impl_item.kind
                        && func.name.span.start <= offset_u32
                        && offset_u32 <= func.name.span.end
                    {
                        let docs = self
                            .extract_doc_from_attributes(&impl_item.attributes)
                            .or_else(|| self.extract_doc_from_attributes(&func.attributes));
                        return Some((func, owner, protocol, docs));
                    }
                }
            }
        }
        None
    }

    /// Find all symbols matching a prefix
    pub fn find_symbols_with_prefix(&self, prefix: &str) -> Vec<&SymbolInfo> {
        self.symbols
            .iter()
            .filter(|(name, _)| name.starts_with(prefix))
            .map(|(_, info)| info)
            .collect()
    }

    /// Get all symbols of a specific kind
    pub fn get_symbols_by_kind(&self, kind: SymbolKind) -> Vec<&SymbolInfo> {
        self.symbols
            .values()
            .filter(|info| info.kind == kind)
            .collect()
    }

    /// Get the word at a given position.
    ///
    /// Uses `verum_common::text_utf8::find_word_bounds` for the
    /// UTF-8-safe walk. `position_to_offset` returns a byte offset;
    /// the helper handles multi-byte clamping and identifier
    /// boundary detection.
    pub fn word_at_position(&self, position: Position) -> Option<String> {
        let offset = self.position_to_offset(position) as usize;
        let (start, end) = verum_common::text_utf8::find_word_bounds(
            self.text.as_str(),
            offset,
            is_identifier_char,
        )?;
        Some(self.text[start..end].to_string())
    }

    /// Get the line at a given line number
    pub fn get_line(&self, line_number: u32) -> Option<&str> {
        self.text.lines().nth(line_number as usize)
    }
}

/// Check if a character can be part of an identifier
fn is_identifier_char(ch: char) -> bool {
    ch.is_alphanumeric() || ch == '_'
}

/// Maximum recursion depth for AST expression-type collection (no stack growth).
const MAX_EXPR_TYPE_DEPTH: usize = 64;

/// Extract the owner type base name and optional protocol name from an `ImplKind`.
pub fn extract_impl_target_name(kind: &verum_ast::decl::ImplKind) -> Option<(Text, Option<Text>)> {
    match kind {
        verum_ast::decl::ImplKind::Inherent(ty) => {
            extract_ast_type_base_name(&ty.kind).map(|name| (name, None))
        }
        verum_ast::decl::ImplKind::Protocol {
            protocol,
            for_type,
            ..
        } => {
            let owner = extract_ast_type_base_name(&for_type.kind)?;
            let proto = protocol.segments.iter().rev().find_map(|seg| match seg {
                verum_ast::ty::PathSegment::Name(ident) => Some(Text::from(ident.as_str())),
                _ => None,
            });
            Some((owner, proto))
        }
    }
}

/// Extract the base type name from an AST `TypeKind` (unwrapping generics/refs).
pub fn extract_ast_type_base_name(kind: &verum_ast::TypeKind) -> Option<Text> {
    extract_ast_type_base_name_bounded(kind, 0)
}

fn extract_ast_type_base_name_bounded(kind: &verum_ast::TypeKind, depth: usize) -> Option<Text> {
    if depth >= MAX_EXPR_TYPE_DEPTH {
        return None;
    }
    if let Some(prim) = kind.primitive_name() {
        return Some(Text::from(prim));
    }
    match kind {
        verum_ast::TypeKind::Path(path) => path.segments.iter().rev().find_map(|seg| match seg {
            verum_ast::ty::PathSegment::Name(ident) => Some(Text::from(ident.as_str())),
            _ => None,
        }),
        verum_ast::TypeKind::Generic { base, .. } => {
            extract_ast_type_base_name_bounded(&base.kind, depth + 1)
        }
        verum_ast::TypeKind::Reference { inner, .. }
        | verum_ast::TypeKind::CheckedReference { inner, .. }
        | verum_ast::TypeKind::UnsafeReference { inner, .. }
        | verum_ast::TypeKind::Pointer { inner, .. }
        | verum_ast::TypeKind::Refined { base: inner, .. } => {
            extract_ast_type_base_name_bounded(&inner.kind, depth + 1)
        }
        _ => None,
    }
}

/// Extract the base type name from a resolved `verum_types::Type`, unwrapping
/// reference/ownership/refinement wrappers cleanly.
pub fn extract_type_base_name(ty: &Type) -> Option<Text> {
    extract_type_base_name_bounded(ty, 0)
}

fn extract_type_base_name_bounded(ty: &Type, depth: usize) -> Option<Text> {
    if depth >= MAX_EXPR_TYPE_DEPTH {
        return None;
    }
    match ty {
        Type::Int => Some(Text::from("Int")),
        Type::Float => Some(Text::from("Float")),
        Type::Bool => Some(Text::from("Bool")),
        Type::Char => Some(Text::from("Char")),
        Type::Text => Some(Text::from("Text")),
        Type::Unit => Some(Text::from("Unit")),
        Type::Named { path, .. } => path.segments.iter().rev().find_map(|seg| match seg {
            verum_ast::ty::PathSegment::Name(ident) => Some(Text::from(ident.as_str())),
            _ => None,
        }),
        Type::Generic { name, .. } => Some(name.clone()),
        Type::Reference { inner, .. }
        | Type::CheckedReference { inner, .. }
        | Type::UnsafeReference { inner, .. }
        | Type::Ownership { inner, .. }
        | Type::Pointer { inner, .. } => extract_type_base_name_bounded(inner, depth + 1),
        Type::Refined { base, .. } => extract_type_base_name_bounded(base, depth + 1),
        Type::Slice { .. } | Type::Array { .. } => Some(Text::from("List")),
        _ => None,
    }
}

/// Format a method signature from a `verum_types::Type` scheme cleanly.
fn format_scheme_method_signature(
    name: &str,
    ty: &Type,
    is_static: bool,
) -> (Text, Option<Text>, bool) {
    match ty {
        Type::Function {
            params,
            return_type,
            ..
        } => {
            let mut param_strs: Vec<String> = Vec::new();
            let mut has_non_self = false;
            for (idx, param) in params.iter().enumerate() {
                if !is_static && idx == 0 {
                    match param {
                        Type::Reference { mutable: true, .. } => param_strs.push("&mut self".into()),
                        Type::Reference { mutable: false, .. } => param_strs.push("&self".into()),
                        Type::CheckedReference { mutable: true, .. } => {
                            param_strs.push("&checked mut self".into())
                        }
                        Type::CheckedReference { mutable: false, .. } => {
                            param_strs.push("&checked self".into())
                        }
                        Type::UnsafeReference { mutable: true, .. } => {
                            param_strs.push("&unsafe mut self".into())
                        }
                        Type::UnsafeReference { mutable: false, .. } => {
                            param_strs.push("&unsafe self".into())
                        }
                        _ => param_strs.push("self".into()),
                    }
                } else {
                    has_non_self = true;
                    param_strs.push(param.to_string());
                }
            }
            let ret_str = return_type.to_string();
            let sig = format!("fn {}({}) -> {}", name, param_strs.join(", "), ret_str);
            (Text::from(sig), Some(Text::from(ret_str)), has_non_self)
        }
        _ => (Text::from(format!("fn {}() -> {}", name, ty)), Some(Text::from(ty.to_string())), false),
    }
}

/// Canonical Verum standard-library methods for built-in semantic types
/// (used when `CoreMetadata` is not eagerly loaded in standalone single-file analysis).
fn builtin_stdlib_methods(type_name: &str) -> List<MethodInfo> {
    let entries: &[(&str, &str, &str, bool, bool, &str)] = match type_name {
        "List" => &[
            ("new", "fn new() -> List<T>", "List<T>", true, false, "Creates an empty list"),
            ("with_capacity", "fn with_capacity(capacity: Int) -> List<T>", "List<T>", true, true, "Creates an empty list with pre-allocated capacity"),
            ("len", "fn len(&self) -> Int", "Int", false, false, "Returns the number of elements in the list"),
            ("is_empty", "fn is_empty(&self) -> Bool", "Bool", false, false, "Returns true if the list contains no elements"),
            ("push", "fn push(&mut self, value: T)", "()", false, true, "Appends an element to the back of the list"),
            ("pop", "fn pop(&mut self) -> Maybe<T>", "Maybe<T>", false, false, "Removes and returns the last element"),
            ("get", "fn get(&self, index: Int) -> Maybe<&T>", "Maybe<&T>", false, true, "Returns a reference to the element at the given index"),
            ("first", "fn first(&self) -> Maybe<&T>", "Maybe<&T>", false, false, "Returns a reference to the first element"),
            ("last", "fn last(&self) -> Maybe<&T>", "Maybe<&T>", false, false, "Returns a reference to the last element"),
            ("clear", "fn clear(&mut self)", "()", false, false, "Removes all elements from the list"),
            ("contains", "fn contains(&self, value: &T) -> Bool", "Bool", false, true, "Returns true if the list contains the given value"),
            ("iter", "fn iter(&self) -> ListIter<T>", "ListIter<T>", false, false, "Returns an iterator over references to elements"),
            ("map", "fn map<U>(&self, f: fn(&T) -> U) -> List<U>", "List<U>", false, true, "Maps each element into a new list"),
            ("filter", "fn filter(&self, pred: fn(&T) -> Bool) -> List<T>", "List<T>", false, true, "Returns a list of elements matching the predicate"),
        ],
        "Text" => &[
            ("new", "fn new() -> Text", "Text", true, false, "Creates an empty UTF-8 Text"),
            ("len", "fn len(&self) -> Int", "Int", false, false, "Returns the byte length of the text"),
            ("is_empty", "fn is_empty(&self) -> Bool", "Bool", false, false, "Returns true if the text has length zero"),
            ("contains", "fn contains(&self, pattern: &Text) -> Bool", "Bool", false, true, "Returns true if the text contains the substring"),
            ("starts_with", "fn starts_with(&self, prefix: &Text) -> Bool", "Bool", false, true, "Returns true if the text starts with the prefix"),
            ("ends_with", "fn ends_with(&self, suffix: &Text) -> Bool", "Bool", false, true, "Returns true if the text ends with the suffix"),
            ("trim", "fn trim(&self) -> Text", "Text", false, false, "Returns text with leading and trailing whitespace removed"),
            ("split", "fn split(&self, delimiter: &Text) -> List<Text>", "List<Text>", false, true, "Splits text by a delimiter into a list"),
            ("replace", "fn replace(&self, from: &Text, to: &Text) -> Text", "Text", false, true, "Replaces occurrences of a substring"),
            ("to_uppercase", "fn to_uppercase(&self) -> Text", "Text", false, false, "Returns an uppercase copy"),
            ("to_lowercase", "fn to_lowercase(&self) -> Text", "Text", false, false, "Returns a lowercase copy"),
            ("chars", "fn chars(&self) -> Chars", "Chars", false, false, "Returns an iterator over Unicode scalar values"),
            ("lines", "fn lines(&self) -> Lines", "Lines", false, false, "Returns an iterator over lines"),
            ("parse_int", "fn parse_int(&self) -> Result<Int, ParseIntError>", "Result<Int, ParseIntError>", false, false, "Parses the text as an Int"),
        ],
        "Map" => &[
            ("new", "fn new() -> Map<K, V>", "Map<K, V>", true, false, "Creates an empty map"),
            ("len", "fn len(&self) -> Int", "Int", false, false, "Returns the number of key-value pairs"),
            ("is_empty", "fn is_empty(&self) -> Bool", "Bool", false, false, "Returns true if the map is empty"),
            ("insert", "fn insert(&mut self, key: K, value: V) -> Maybe<V>", "Maybe<V>", false, true, "Inserts a key-value pair, returning any previous value"),
            ("get", "fn get(&self, key: &K) -> Maybe<&V>", "Maybe<&V>", false, true, "Returns a reference to the value for a key"),
            ("remove", "fn remove(&mut self, key: &K) -> Maybe<V>", "Maybe<V>", false, true, "Removes a key and returns its value"),
            ("contains_key", "fn contains_key(&self, key: &K) -> Bool", "Bool", false, true, "Returns true if the map contains the key"),
            ("keys", "fn keys(&self) -> MapKeys<K, V>", "MapKeys<K, V>", false, false, "Returns an iterator over keys"),
            ("values", "fn values(&self) -> MapValues<K, V>", "MapValues<K, V>", false, false, "Returns an iterator over values"),
            ("clear", "fn clear(&mut self)", "()", false, false, "Removes all entries from the map"),
        ],
        "Set" => &[
            ("new", "fn new() -> Set<T>", "Set<T>", true, false, "Creates an empty set"),
            ("len", "fn len(&self) -> Int", "Int", false, false, "Returns the number of elements in the set"),
            ("is_empty", "fn is_empty(&self) -> Bool", "Bool", false, false, "Returns true if the set is empty"),
            ("insert", "fn insert(&mut self, value: T) -> Bool", "Bool", false, true, "Adds a value to the set"),
            ("remove", "fn remove(&mut self, value: &T) -> Bool", "Bool", false, true, "Removes a value from the set"),
            ("contains", "fn contains(&self, value: &T) -> Bool", "Bool", false, true, "Returns true if the set contains the value"),
            ("union", "fn union(&self, other: &Set<T>) -> Set<T>", "Set<T>", false, true, "Returns the union of two sets"),
            ("intersection", "fn intersection(&self, other: &Set<T>) -> Set<T>", "Set<T>", false, true, "Returns the intersection of two sets"),
        ],
        "Maybe" => &[
            ("is_some", "fn is_some(&self) -> Bool", "Bool", false, false, "Returns true if the value is Some"),
            ("is_none", "fn is_none(&self) -> Bool", "Bool", false, false, "Returns true if the value is None"),
            ("unwrap", "fn unwrap(self) -> T", "T", false, false, "Returns the contained Some value or panics"),
            ("unwrap_or", "fn unwrap_or(self, default: T) -> T", "T", false, true, "Returns the contained Some value or a default"),
            ("map", "fn map<U>(self, f: fn(T) -> U) -> Maybe<U>", "Maybe<U>", false, true, "Maps a Maybe<T> to Maybe<U>"),
            ("and_then", "fn and_then<U>(self, f: fn(T) -> Maybe<U>) -> Maybe<U>", "Maybe<U>", false, true, "Flat-maps a Maybe<T>"),
            ("ok_or", "fn ok_or<E>(self, err: E) -> Result<T, E>", "Result<T, E>", false, true, "Transforms Maybe<T> into Result<T, E>"),
        ],
        "Result" => &[
            ("is_ok", "fn is_ok(&self) -> Bool", "Bool", false, false, "Returns true if the result is Ok"),
            ("is_err", "fn is_err(&self) -> Bool", "Bool", false, false, "Returns true if the result is Err"),
            ("unwrap", "fn unwrap(self) -> T", "T", false, false, "Returns the contained Ok value or panics"),
            ("unwrap_or", "fn unwrap_or(self, default: T) -> T", "T", false, true, "Returns the contained Ok value or a default"),
            ("map", "fn map<U>(self, f: fn(T) -> U) -> Result<U, E>", "Result<U, E>", false, true, "Maps the Ok value"),
            ("map_err", "fn map_err<F>(self, f: fn(E) -> F) -> Result<T, F>", "Result<T, F>", false, true, "Maps the Err value"),
            ("and_then", "fn and_then<U>(self, f: fn(T) -> Result<U, E>) -> Result<U, E>", "Result<U, E>", false, true, "Chains a fallible computation"),
            ("ok", "fn ok(self) -> Maybe<T>", "Maybe<T>", false, false, "Converts Result<T, E> into Maybe<T>"),
        ],
        "Heap" => &[
            ("new", "fn new(value: T) -> Heap<T>", "Heap<T>", true, true, "Allocates a CBGR-managed value on the heap"),
        ],
        "Shared" => &[
            ("new", "fn new(value: T) -> Shared<T>", "Shared<T>", true, true, "Allocates a thread-safe reference-counted value"),
            ("clone", "fn clone(&self) -> Shared<T>", "Shared<T>", false, false, "Clones the shared handle by incrementing the reference count"),
        ],
        _ => &[],
    };
    entries
        .iter()
        .map(|(name, sig, ret, is_static, has_non_self, doc)| MethodInfo {
            name: Text::from(*name),
            owner_type: Text::from(type_name),
            protocol: None,
            signature: Text::from(*sig),
            return_type: Some(Text::from(*ret)),
            is_static: *is_static,
            has_non_self_params: *has_non_self,
            contexts: List::new(),
            requires: List::new(),
            ensures: List::new(),
            docs: Some(Text::from(*doc)),
            def_span: None,
        })
        .collect()
}

/// Structurally bounded AST walker that populates expression types and local
/// variable bindings using `TypeChecker` metadata + AST signatures.
struct ExprTypeCollector<'a> {
    module: &'a Module,
    symbols: &'a HashMap<String, SymbolInfo>,
    type_methods: &'a Map<Text, List<MethodInfo>>,
    type_checker: Option<&'a TypeChecker>,
    scopes: Vec<Map<Text, Type>>,
    expr_types: List<(verum_ast::Span, Type)>,
    local_bindings: List<LocalBinding>,
    param_types: Map<Text, Type>,
}

impl<'a> ExprTypeCollector<'a> {
    fn collect_module(&mut self) {
        use verum_ast::decl::ImplItemKind;
        for item in &self.module.items {
            match &item.kind {
                ItemKind::Function(func) => self.collect_function(func, None),
                ItemKind::Impl(impl_decl) => {
                    let self_ty = match &impl_decl.kind {
                        verum_ast::decl::ImplKind::Inherent(ty) => self.resolve_ast_type(ty),
                        verum_ast::decl::ImplKind::Protocol { for_type, .. } => {
                            self.resolve_ast_type(for_type)
                        }
                    };
                    for impl_item in &impl_decl.items {
                        if let ImplItemKind::Function(func) = &impl_item.kind {
                            self.collect_function(func, self_ty.clone());
                        }
                    }
                }
                ItemKind::Const(const_decl) => {
                    let _ = self.collect_expr(&const_decl.value, 0);
                }
                ItemKind::Static(static_decl) => {
                    let _ = self.collect_expr(&static_decl.value, 0);
                }
                _ => {}
            }
        }
    }

    fn collect_function(&mut self, func: &verum_ast::FunctionDecl, self_ty: Option<Type>) {
        self.scopes.push(Map::new());
        let scope_span = func.span;

        for param in &func.params {
            match &param.kind {
                verum_ast::decl::FunctionParamKind::Regular { pattern, ty, .. } => {
                    if let Some(resolved) = self.resolve_ast_type(ty) {
                        self.bind_pattern(pattern, &resolved, scope_span, true, 0);
                    }
                }
                verum_ast::decl::FunctionParamKind::SelfValue
                | verum_ast::decl::FunctionParamKind::SelfValueMut => {
                    if let Some(ref st) = self_ty {
                        self.insert_local("self", st.clone(), param.span, scope_span, true);
                    }
                }
                verum_ast::decl::FunctionParamKind::SelfRef => {
                    if let Some(ref st) = self_ty {
                        self.insert_local(
                            "self",
                            Type::Reference {
                                mutable: false,
                                inner: Box::new(st.clone()),
                            },
                            param.span,
                            scope_span,
                            true,
                        );
                    }
                }
                verum_ast::decl::FunctionParamKind::SelfRefMut => {
                    if let Some(ref st) = self_ty {
                        self.insert_local(
                            "self",
                            Type::Reference {
                                mutable: true,
                                inner: Box::new(st.clone()),
                            },
                            param.span,
                            scope_span,
                            true,
                        );
                    }
                }
                verum_ast::decl::FunctionParamKind::SelfRefChecked => {
                    if let Some(ref st) = self_ty {
                        self.insert_local(
                            "self",
                            Type::CheckedReference {
                                mutable: false,
                                inner: Box::new(st.clone()),
                            },
                            param.span,
                            scope_span,
                            true,
                        );
                    }
                }
                verum_ast::decl::FunctionParamKind::SelfRefCheckedMut => {
                    if let Some(ref st) = self_ty {
                        self.insert_local(
                            "self",
                            Type::CheckedReference {
                                mutable: true,
                                inner: Box::new(st.clone()),
                            },
                            param.span,
                            scope_span,
                            true,
                        );
                    }
                }
                verum_ast::decl::FunctionParamKind::SelfRefUnsafe => {
                    if let Some(ref st) = self_ty {
                        self.insert_local(
                            "self",
                            Type::UnsafeReference {
                                mutable: false,
                                inner: Box::new(st.clone()),
                            },
                            param.span,
                            scope_span,
                            true,
                        );
                    }
                }
                verum_ast::decl::FunctionParamKind::SelfRefUnsafeMut => {
                    if let Some(ref st) = self_ty {
                        self.insert_local(
                            "self",
                            Type::UnsafeReference {
                                mutable: true,
                                inner: Box::new(st.clone()),
                            },
                            param.span,
                            scope_span,
                            true,
                        );
                    }
                }
                _ => {}
            }
        }

        if let verum_common::Maybe::Some(body) = &func.body {
            match body {
                verum_ast::decl::FunctionBody::Block(block) => {
                    let _ = self.collect_block(block, 0);
                }
                verum_ast::decl::FunctionBody::Expr(expr) => {
                    let _ = self.collect_expr(expr, 0);
                }
            }
        }

        self.scopes.pop();
    }

    fn collect_block(&mut self, block: &verum_ast::expr::Block, depth: usize) -> Option<Type> {
        if depth >= MAX_EXPR_TYPE_DEPTH {
            return None;
        }
        self.scopes.push(Map::new());
        let mut last_ty = None;
        for stmt in &block.stmts {
            match &stmt.kind {
                verum_ast::StmtKind::Let { pattern, ty, value } => {
                    let value_ty = match value {
                        verum_common::Maybe::Some(expr) => self.collect_expr(expr, depth + 1),
                        verum_common::Maybe::None => None,
                    };
                    let explicit_ty = match ty {
                        verum_common::Maybe::Some(ast_ty) => self.resolve_ast_type(ast_ty),
                        verum_common::Maybe::None => None,
                    };
                    if let Some(binding_ty) = explicit_ty.or(value_ty) {
                        self.bind_pattern(pattern, &binding_ty, block.span, false, depth + 1);
                    }
                }
                verum_ast::StmtKind::LetElse {
                    pattern,
                    ty,
                    value,
                    else_block,
                } => {
                    let value_ty = self.collect_expr(value, depth + 1);
                    let explicit_ty = match ty {
                        verum_common::Maybe::Some(ast_ty) => self.resolve_ast_type(ast_ty),
                        verum_common::Maybe::None => None,
                    };
                    if let Some(binding_ty) = explicit_ty.or(value_ty) {
                        self.bind_pattern(pattern, &binding_ty, block.span, false, depth + 1);
                    }
                    let _ = self.collect_block(else_block, depth + 1);
                }
                verum_ast::StmtKind::Expr { expr, has_semi } => {
                    let ty = self.collect_expr(expr, depth + 1);
                    if !*has_semi {
                        last_ty = ty;
                    }
                }
                verum_ast::StmtKind::Defer(expr) | verum_ast::StmtKind::Errdefer(expr) => {
                    let _ = self.collect_expr(expr, depth + 1);
                }
                verum_ast::StmtKind::Item(item) => {
                    if let ItemKind::Function(nested) = &item.kind {
                        self.collect_function(nested, None);
                    }
                }
                _ => {}
            }
        }
        if let verum_common::Maybe::Some(tail) = &block.expr {
            last_ty = self.collect_expr(tail, depth + 1);
        }
        self.scopes.pop();
        last_ty
    }

    fn collect_expr(&mut self, expr: &verum_ast::Expr, depth: usize) -> Option<Type> {
        use verum_ast::ExprKind;
        use verum_ast::expr::{ArrayExpr, BinOp, UnOp};
        if depth >= MAX_EXPR_TYPE_DEPTH {
            return None;
        }
        let ty = match &expr.kind {
            ExprKind::Literal(lit) => match &lit.kind {
                LiteralKind::Int(_) => Some(Type::Int),
                LiteralKind::Float(_) => Some(Type::Float),
                LiteralKind::Bool(_) => Some(Type::Bool),
                LiteralKind::Char(_) | LiteralKind::ByteChar(_) => Some(Type::Char),
                LiteralKind::Text(_)
                | LiteralKind::InterpolatedString(_)
                | LiteralKind::ByteString(_) => Some(Type::Text),
                _ => None,
            },
            ExprKind::Path(path) => {
                let segments: Vec<&str> = path
                    .segments
                    .iter()
                    .filter_map(|seg| match seg {
                        verum_ast::ty::PathSegment::Name(ident) => Some(ident.as_str()),
                        verum_ast::ty::PathSegment::SelfValue => Some("self"),
                        _ => None,
                    })
                    .collect();
                if segments.len() == 1 {
                    self.lookup_name(segments[0])
                } else if segments.len() >= 2 {
                    let full = segments.join(".");
                    self.lookup_name(&full)
                } else {
                    None
                }
            }
            ExprKind::Field {
                expr: receiver,
                field,
            } => {
                let recv_ty = self.collect_expr(receiver, depth + 1);
                recv_ty.and_then(|rt| self.lookup_field_type(&rt, field.as_str()))
            }
            ExprKind::Record { path, fields, base } => {
                for field in fields {
                    if let verum_common::Maybe::Some(val) = &field.value {
                        let _ = self.collect_expr(val, depth + 1);
                    }
                }
                if let verum_common::Maybe::Some(b) = base {
                    let _ = self.collect_expr(b, depth + 1);
                }
                Some(Type::Named {
                    path: path.clone(),
                    args: List::new(),
                })
            }
            ExprKind::Call { func, args, .. } => {
                let func_ty = self.collect_expr(func, depth + 1);
                for arg in args {
                    let _ = self.collect_expr(arg, depth + 1);
                }
                if let Some(Type::Function { return_type, .. }) = func_ty {
                    Some((*return_type).clone())
                } else if let ExprKind::Field {
                    expr: owner_expr,
                    field: method_name,
                } = &func.kind
                    && let ExprKind::Path(owner_path) = &owner_expr.kind
                    && let Some(verum_ast::ty::PathSegment::Name(owner_ident)) =
                        owner_path.segments.last()
                {
                    self.lookup_method_return_type(owner_ident.as_str(), method_name.as_str())
                } else if let ExprKind::Path(path) = &func.kind {
                    // Check `Type.static_method(...)` or top-level function return type
                    let names: Vec<&str> = path
                        .segments
                        .iter()
                        .filter_map(|seg| match seg {
                            verum_ast::ty::PathSegment::Name(ident) => Some(ident.as_str()),
                            _ => None,
                        })
                        .collect();
                    if names.len() == 2 {
                        self.lookup_method_return_type(names[0], names[1])
                    } else if names.len() == 1 {
                        self.lookup_function_return_type(names[0])
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
            ExprKind::MethodCall {
                receiver,
                method,
                args,
                ..
            } => {
                let recv_ty = self.collect_expr(receiver, depth + 1);
                for arg in args {
                    let _ = self.collect_expr(arg, depth + 1);
                }
                recv_ty
                    .as_ref()
                    .and_then(extract_type_base_name)
                    .and_then(|owner| {
                        self.lookup_method_return_type(owner.as_str(), method.as_str())
                    })
            }
            ExprKind::Binary { left, op, right } => {
                let lhs = self.collect_expr(left, depth + 1);
                let rhs = self.collect_expr(right, depth + 1);
                match op {
                    BinOp::Eq
                    | BinOp::Ne
                    | BinOp::Lt
                    | BinOp::Le
                    | BinOp::Gt
                    | BinOp::Ge
                    | BinOp::And
                    | BinOp::Or => Some(Type::Bool),
                    BinOp::Assign
                    | BinOp::AddAssign
                    | BinOp::SubAssign
                    | BinOp::MulAssign
                    | BinOp::DivAssign
                    | BinOp::RemAssign => Some(Type::Unit),
                    _ => lhs.or(rhs),
                }
            }
            ExprKind::Unary { op, expr: inner } => {
                let inner_ty = self.collect_expr(inner, depth + 1);
                match op {
                    UnOp::Not => Some(Type::Bool),
                    UnOp::Ref => inner_ty.map(|t| Type::Reference {
                        mutable: false,
                        inner: Box::new(t),
                    }),
                    UnOp::RefMut => inner_ty.map(|t| Type::Reference {
                        mutable: true,
                        inner: Box::new(t),
                    }),
                    UnOp::RefChecked => inner_ty.map(|t| Type::CheckedReference {
                        mutable: false,
                        inner: Box::new(t),
                    }),
                    UnOp::RefCheckedMut => inner_ty.map(|t| Type::CheckedReference {
                        mutable: true,
                        inner: Box::new(t),
                    }),
                    UnOp::RefUnsafe => inner_ty.map(|t| Type::UnsafeReference {
                        mutable: false,
                        inner: Box::new(t),
                    }),
                    UnOp::RefUnsafeMut => inner_ty.map(|t| Type::UnsafeReference {
                        mutable: true,
                        inner: Box::new(t),
                    }),
                    UnOp::Deref => inner_ty.and_then(|t| match t {
                        Type::Reference { inner, .. }
                        | Type::CheckedReference { inner, .. }
                        | Type::UnsafeReference { inner, .. }
                        | Type::Ownership { inner, .. }
                        | Type::Pointer { inner, .. } => Some(*inner),
                        _ => None,
                    }),
                    _ => inner_ty,
                }
            }
            ExprKind::Cast { expr: inner, ty } => {
                let _ = self.collect_expr(inner, depth + 1);
                self.resolve_ast_type(ty)
            }
            ExprKind::Block(block) => self.collect_block(block, depth + 1),
            ExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                for cond in &condition.conditions {
                    match cond {
                        verum_ast::expr::ConditionKind::Expr(e) => {
                            let _ = self.collect_expr(e, depth + 1);
                        }
                        verum_ast::expr::ConditionKind::Let { pattern, value } => {
                            if let Some(val_ty) = self.collect_expr(value, depth + 1) {
                                self.bind_pattern(
                                    pattern,
                                    &val_ty,
                                    then_branch.span,
                                    false,
                                    depth + 1,
                                );
                            }
                        }
                    }
                }
                let then_ty = self.collect_block(then_branch, depth + 1);
                let else_ty = match else_branch {
                    verum_common::Maybe::Some(e) => self.collect_expr(e, depth + 1),
                    verum_common::Maybe::None => None,
                };
                then_ty.or(else_ty)
            }
            ExprKind::Match {
                expr: scrutinee,
                arms,
            } => {
                let scrutinee_ty = self.collect_expr(scrutinee, depth + 1);
                let mut arm_ty = None;
                for arm in arms {
                    self.scopes.push(Map::new());
                    if let Some(ref st) = scrutinee_ty {
                        self.bind_pattern(&arm.pattern, st, arm.span, false, depth + 1);
                    }
                    if let verum_common::Maybe::Some(guard) = &arm.guard {
                        let _ = self.collect_expr(guard, depth + 1);
                    }
                    let body_ty = self.collect_expr(&arm.body, depth + 1);
                    if arm_ty.is_none() {
                        arm_ty = body_ty;
                    }
                    self.scopes.pop();
                }
                arm_ty
            }
            ExprKind::For {
                pattern,
                iter,
                body,
                ..
            } => {
                let iter_ty = self.collect_expr(iter, depth + 1);
                self.scopes.push(Map::new());
                if let Some(elem_ty) = iter_ty.and_then(|t| extract_iterable_element(&t)) {
                    self.bind_pattern(pattern, &elem_ty, body.span, false, depth + 1);
                }
                let _ = self.collect_block(body, depth + 1);
                self.scopes.pop();
                Some(Type::Unit)
            }
            ExprKind::While {
                condition, body, ..
            } => {
                let _ = self.collect_expr(condition, depth + 1);
                let _ = self.collect_block(body, depth + 1);
                Some(Type::Unit)
            }
            ExprKind::Loop { body, .. } => {
                let _ = self.collect_block(body, depth + 1);
                None
            }
            ExprKind::Tuple(elems) => {
                let mut elem_tys = List::new();
                let mut all_known = true;
                for elem in elems {
                    if let Some(t) = self.collect_expr(elem, depth + 1) {
                        elem_tys.push(t);
                    } else {
                        all_known = false;
                    }
                }
                if all_known {
                    Some(Type::Tuple(elem_tys))
                } else {
                    None
                }
            }
            ExprKind::Array(arr) => match arr {
                ArrayExpr::List(elems) => {
                    let mut first_ty = None;
                    for elem in elems {
                        let t = self.collect_expr(elem, depth + 1);
                        if first_ty.is_none() {
                            first_ty = t;
                        }
                    }
                    first_ty.map(|elem| Type::Generic {
                        name: Text::from("List"),
                        args: List::from_iter([elem]),
                    })
                }
                ArrayExpr::Repeat { value, count } => {
                    let val_ty = self.collect_expr(value, depth + 1);
                    let _ = self.collect_expr(count, depth + 1);
                    val_ty.map(|elem| Type::Array {
                        element: Box::new(elem),
                        size: None,
                    })
                }
            },
            ExprKind::Index { expr: base, index } => {
                let base_ty = self.collect_expr(base, depth + 1);
                let _ = self.collect_expr(index, depth + 1);
                base_ty.and_then(|t| extract_iterable_element(&t))
            }
            ExprKind::Closure {
                params,
                body,
                return_type,
                ..
            } => {
                self.scopes.push(Map::new());
                for p in params {
                    if let verum_common::Maybe::Some(ast_ty) = &p.ty
                        && let Some(resolved) = self.resolve_ast_type(ast_ty)
                    {
                        self.bind_pattern(&p.pattern, &resolved, expr.span, true, depth + 1);
                    }
                }
                let body_ty = self.collect_expr(body, depth + 1);
                self.scopes.pop();
                let _ = return_type;
                let _ = body_ty;
                None
            }
            ExprKind::Paren(inner) => self.collect_expr(inner, depth + 1),
            ExprKind::Return(inner) => {
                if let verum_common::Maybe::Some(e) = inner {
                    let _ = self.collect_expr(e, depth + 1);
                }
                Some(Type::Never)
            }
            ExprKind::Try(inner) => {
                let inner_ty = self.collect_expr(inner, depth + 1);
                inner_ty.and_then(|t| match t {
                    Type::Generic { name, args }
                        if matches!(name.as_str(), "Result" | "Maybe") && !args.is_empty() =>
                    {
                        Some(args[0].clone())
                    }
                    Type::Named { path, args }
                        if !args.is_empty()
                            && path.segments.last().is_some_and(|s| {
                                matches!(
                                    s,
                                    verum_ast::ty::PathSegment::Name(id)
                                        if matches!(id.as_str(), "Result" | "Maybe")
                                )
                            }) =>
                    {
                        Some(args[0].clone())
                    }
                    _ => None,
                })
            }
            ExprKind::Await(inner) => self.collect_expr(inner, depth + 1),
            _ => None,
        };

        if let Some(ref resolved) = ty
            && !matches!(resolved, Type::Unknown | Type::Var(_))
        {
            self.expr_types.push((expr.span, resolved.clone()));
        }
        ty
    }

    fn bind_pattern(
        &mut self,
        pattern: &verum_ast::Pattern,
        ty: &Type,
        scope_span: verum_ast::Span,
        is_param: bool,
        depth: usize,
    ) {
        if depth >= MAX_EXPR_TYPE_DEPTH {
            return;
        }
        match &pattern.kind {
            verum_ast::PatternKind::Ident { name, .. } => {
                self.insert_local(name.as_str(), ty.clone(), pattern.span, scope_span, is_param);
            }
            verum_ast::PatternKind::Tuple(elems) => {
                if let Type::Tuple(elem_tys) = ty {
                    for (pat, elem_ty) in elems.iter().zip(elem_tys.iter()) {
                        self.bind_pattern(pat, elem_ty, scope_span, is_param, depth + 1);
                    }
                }
            }
            verum_ast::PatternKind::Paren(inner) => {
                self.bind_pattern(inner, ty, scope_span, is_param, depth + 1);
            }
            verum_ast::PatternKind::Reference { inner, .. } => {
                let inner_ty = match ty {
                    Type::Reference { inner, .. }
                    | Type::CheckedReference { inner, .. }
                    | Type::UnsafeReference { inner, .. } => inner.as_ref(),
                    other => other,
                };
                self.bind_pattern(inner, inner_ty, scope_span, is_param, depth + 1);
            }
            _ => {}
        }
    }

    fn insert_local(
        &mut self,
        name: &str,
        ty: Type,
        def_span: verum_ast::Span,
        scope_span: verum_ast::Span,
        is_param: bool,
    ) {
        if matches!(ty, Type::Unknown | Type::Var(_)) {
            return;
        }
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(Text::from(name), ty.clone());
        }
        if is_param {
            self.param_types.insert(Text::from(name), ty.clone());
        }
        self.expr_types.push((def_span, ty.clone()));
        self.local_bindings.push(LocalBinding {
            name: Text::from(name),
            ty,
            def_span,
            scope_span,
            is_param,
        });
    }

    fn lookup_name(&self, name: &str) -> Option<Type> {
        for scope in self.scopes.iter().rev() {
            if let Some(ty) = scope.get(&Text::from(name)) {
                return Some(ty.clone());
            }
        }
        if let Some(tc) = self.type_checker.as_deref()
            && let Some(scheme) = tc.ctx_env_lookup(name)
        {
            return Some(scheme.ty.clone());
        }
        if let Some(sym) = self.symbols.get(name)
            && let Some(ty) = &sym.ty
        {
            return Some(ty.clone());
        }
        None
    }

    fn lookup_field_type(&mut self, recv_ty: &Type, field_name: &str) -> Option<Type> {
        let owner = extract_type_base_name(recv_ty)?;
        if let Some(tc) = self.type_checker.as_deref()
            && let Some(ty) = tc.local_record_field(owner.as_str(), field_name)
        {
            return Some(ty.clone());
        }
        // Fallback to AST record field declaration
        for item in &self.module.items {
            if let ItemKind::Type(type_decl) = &item.kind
                && type_decl.name.as_str() == owner.as_str()
                && let verum_ast::decl::TypeDeclBody::Record(fields) = &type_decl.body
            {
                for field in fields {
                    if field.name.as_str() == field_name {
                        return self.resolve_ast_type(&field.ty);
                    }
                }
            }
        }
        None
    }

    fn lookup_function_return_type(&mut self, fn_name: &str) -> Option<Type> {
        for item in &self.module.items {
            if let ItemKind::Function(func) = &item.kind
                && func.name.as_str() == fn_name
            {
                return match &func.return_type {
                    verum_common::Maybe::Some(ty) => self.resolve_ast_type(ty),
                    verum_common::Maybe::None => Some(Type::Unit),
                };
            }
        }
        None
    }

    fn lookup_method_return_type(&mut self, owner: &str, method_name: &str) -> Option<Type> {
        use verum_ast::decl::ImplItemKind;
        // 1. Check AST impl blocks first (handles `Self` -> owner substitution cleanly).
        for item in &self.module.items {
            if let ItemKind::Impl(impl_decl) = &item.kind
                && let Some((impl_owner, _)) = extract_impl_target_name(&impl_decl.kind)
                && impl_owner.as_str() == owner
            {
                for impl_item in &impl_decl.items {
                    if let ImplItemKind::Function(func) = &impl_item.kind
                        && func.name.as_str() == method_name
                    {
                        return match &func.return_type {
                            verum_common::Maybe::Some(ret_ty) => {
                                if extract_ast_type_base_name(&ret_ty.kind).as_deref()
                                    == Some("Self")
                                {
                                    Some(named_type(owner))
                                } else {
                                    self.resolve_ast_type(ret_ty)
                                }
                            }
                            verum_common::Maybe::None => Some(Type::Unit),
                        };
                    }
                }
            }
        }
        // 2. Check TypeChecker inherent methods.
        if let Some(tc) = self.type_checker.as_deref() {
            let inherent = tc.get_inherent_methods();
            let guard = inherent.read();
            if let Some(methods) = guard.get(&Text::from(owner)) {
                let static_key = Text::from(format!("$static${}", method_name));
                if let Some(scheme) = methods
                    .get(&Text::from(method_name))
                    .or_else(|| methods.get(&static_key))
                    && let Type::Function { return_type, .. } = &scheme.ty
                {
                    return Some((**return_type).clone());
                }
            }
        }
        // 3. Fallback to recorded method return_type string (handles stdlib builtins).
        if let Some(methods) = self.type_methods.get(&Text::from(owner))
            && let Some(m) = methods.iter().find(|m| m.name.as_str() == method_name)
            && let Some(ret) = &m.return_type
        {
            return parse_simple_type_name(ret.as_str(), owner);
        }
        for m in builtin_stdlib_methods(owner) {
            if m.name.as_str() == method_name
                && let Some(ret) = &m.return_type
            {
                return parse_simple_type_name(ret.as_str(), owner);
            }
        }
        None
    }

    fn resolve_ast_type(&self, ast_ty: &verum_ast::Type) -> Option<Type> {
        if let Some(tc) = self.type_checker
            && let verum_ast::TypeKind::Path(path) = &ast_ty.kind
            && path.segments.len() == 1
            && let verum_ast::ty::PathSegment::Name(ident) = &path.segments[0]
            && let Some(resolved) = tc.resolved_type(ident.as_str())
            && !matches!(resolved, Type::Unknown | Type::Var(_))
        {
            return Some(resolved.clone());
        }
        ast_type_fallback(ast_ty, 0)
    }
}

fn named_type(name: &str) -> Type {
    match name {
        "Int" => Type::Int,
        "Float" => Type::Float,
        "Bool" => Type::Bool,
        "Char" => Type::Char,
        "Text" => Type::Text,
        "Unit" | "()" => Type::Unit,
        other => Type::Named {
            path: verum_ast::ty::Path::single(verum_ast::Ident::new(
                other,
                verum_ast::Span::default(),
            )),
            args: List::new(),
        },
    }
}

fn parse_simple_type_name(raw: &str, owner: &str) -> Option<Type> {
    let trimmed = raw.trim();
    if trimmed == "Self" {
        return Some(named_type(owner));
    }
    let base = trimmed.split('<').next().unwrap_or(trimmed).trim();
    if base.is_empty() || base == "_" || base.contains(' ') {
        return None;
    }
    Some(named_type(base))
}

fn extract_iterable_element(ty: &Type) -> Option<Type> {
    match ty {
        Type::Array { element, .. } | Type::Slice { element } => Some((**element).clone()),
        Type::Generic { name, args } if name.as_str() == "List" && !args.is_empty() => {
            Some(args[0].clone())
        }
        Type::Named { path, args }
            if !args.is_empty()
                && path.segments.last().is_some_and(|s| {
                    matches!(s, verum_ast::ty::PathSegment::Name(id) if id.as_str() == "List")
                }) =>
        {
            Some(args[0].clone())
        }
        Type::Reference { inner, .. }
        | Type::CheckedReference { inner, .. }
        | Type::UnsafeReference { inner, .. } => extract_iterable_element(inner),
        _ => None,
    }
}

fn ast_type_fallback(ast_ty: &verum_ast::Type, depth: usize) -> Option<Type> {
    use verum_ast::ty::TypeKind;
    if depth >= MAX_EXPR_TYPE_DEPTH {
        return None;
    }
    if let Some(prim) = ast_ty.kind.primitive_name() {
        return Some(named_type(prim));
    }
    match &ast_ty.kind {
        TypeKind::Path(path) => {
            if path.segments.len() == 1
                && let verum_ast::ty::PathSegment::Name(ident) = &path.segments[0]
            {
                return Some(named_type(ident.as_str()));
            }
            Some(Type::Named {
                path: path.clone(),
                args: List::new(),
            })
        }
        TypeKind::Generic { base, args } => {
            let base_name = extract_ast_type_base_name(&base.kind)?;
            let mut resolved_args = List::new();
            for arg in args {
                if let verum_ast::ty::GenericArg::Type(t) = arg
                    && let Some(rt) = ast_type_fallback(t, depth + 1)
                {
                    resolved_args.push(rt);
                }
            }
            Some(Type::Generic {
                name: base_name,
                args: resolved_args,
            })
        }
        TypeKind::Reference { inner, mutable } => Some(Type::Reference {
            mutable: *mutable,
            inner: Box::new(ast_type_fallback(inner, depth + 1)?),
        }),
        TypeKind::CheckedReference { inner, mutable } => Some(Type::CheckedReference {
            mutable: *mutable,
            inner: Box::new(ast_type_fallback(inner, depth + 1)?),
        }),
        TypeKind::UnsafeReference { inner, mutable } => Some(Type::UnsafeReference {
            mutable: *mutable,
            inner: Box::new(ast_type_fallback(inner, depth + 1)?),
        }),
        TypeKind::Tuple(elems) => {
            let mut resolved = List::new();
            for elem in elems {
                resolved.push(ast_type_fallback(elem, depth + 1)?);
            }
            Some(Type::Tuple(resolved))
        }
        TypeKind::Array { element, .. } => Some(Type::Array {
            element: Box::new(ast_type_fallback(element, depth + 1)?),
            size: None,
        }),
        TypeKind::Slice(element) => Some(Type::Slice {
            element: Box::new(ast_type_fallback(element, depth + 1)?),
        }),
        TypeKind::Refined { base, .. } => ast_type_fallback(base, depth + 1),
        _ => None,
    }
}

/// The editor snapshot already captured for this project generation.
/// Its unfiltered syntax is distinct from the checker's configured module.
pub(crate) struct ProjectInput<'a> {
    pub text: String,
    pub version: i32,
    pub file_id: FileId,
    pub source_mode: verum_common::source_mode::SourceMode,
    pub parsed: Option<&'a Module>,
}

/// Global document store
pub struct DocumentStore {
    documents: DashMap<Url, RwLock<DocumentState>>,
    next_file_id: RwLock<u32>,
}

impl DocumentStore {
    pub fn new() -> Self {
        Self {
            documents: DashMap::new(),
            next_file_id: RwLock::new(1),
        }
    }

    /// Get or create a file ID for a URL
    pub(crate) fn get_file_id(&self, _uri: &Url) -> FileId {
        let mut next_id = self.next_file_id.write();
        let id = *next_id;
        *next_id += 1;
        FileId::new(id)
    }

    /// Open a new document
    pub fn open(&self, uri: Url, text: String, version: i32) -> FileId {
        self.open_with_source_mode(uri, text, version, Default::default())
    }

    pub fn open_with_source_mode(&self, uri: Url, text: String, version: i32, source_mode: verum_common::source_mode::SourceMode) -> FileId {
        let file_id = self.get_file_id(&uri);
        let state = DocumentState::with_source_mode(text, version, file_id, source_mode);
        self.documents.insert(uri, RwLock::new(state));
        file_id
    }

    pub(crate) fn open_with_source_mode_deferred(
        &self,
        uri: Url,
        text: String,
        version: i32,
        source_mode: verum_common::source_mode::SourceMode,
    ) -> FileId {
        let file_id = self.get_file_id(&uri);
        let state = DocumentState::with_source_mode_parsed_only(text, version, file_id, source_mode);
        self.documents.insert(uri, RwLock::new(state));
        file_id
    }

    /// Close a document
    pub fn close(&self, uri: &Url) {
        self.documents.remove(uri);
    }

    /// Atomically replace or remove a document entry, returning the previous
    /// `DocumentState` if one was present. Used by transient `verum/checkSnapshot`
    /// overlays so unopened files or alternate drafts never clobber an open
    /// editor buffer's state.
    pub(crate) fn swap_document(
        &self,
        uri: Url,
        state: Option<DocumentState>,
    ) -> Option<DocumentState> {
        match state {
            Some(next) => self
                .documents
                .insert(uri, RwLock::new(next))
                .map(RwLock::into_inner),
            None => self.documents.remove(&uri).map(|(_, lock)| lock.into_inner()),
        }
    }

    /// Update a document with new text
    pub fn update(&self, uri: &Url, text: String, version: i32) {
        if let Some(entry) = self.documents.get(uri) {
            entry.write().update(text, version);
        }
    }

    /// Apply incremental changes to a document
    pub fn apply_changes(
        &self,
        uri: &Url,
        changes: Vec<TextDocumentContentChangeEvent>,
        version: i32,
    ) {
        if let Some(entry) = self.documents.get(uri) {
            entry.write().apply_changes(changes, version);
        }
    }

    pub fn try_update(
        &self,
        uri: &Url,
        text: String,
        version: i32,
    ) -> Result<(), DocumentUpdateError> {
        let entry = self
            .documents
            .get(uri)
            .ok_or(DocumentUpdateError::NotOpen)?;
        entry.write().try_update(text, version)
    }

    pub fn try_apply_changes(
        &self,
        uri: &Url,
        changes: Vec<TextDocumentContentChangeEvent>,
        version: i32,
    ) -> Result<(), DocumentUpdateError> {
        self.try_apply_changes_with_check(uri, changes, version, true, None)
    }

    pub(crate) fn try_apply_changes_with_check(
        &self,
        uri: &Url,
        changes: Vec<TextDocumentContentChangeEvent>,
        version: i32,
        run_typecheck: bool,
        timings: Option<&mut UpdateTimings>,
    ) -> Result<(), DocumentUpdateError> {
        let entry = self
            .documents
            .get(uri)
            .ok_or(DocumentUpdateError::NotOpen)?;
        entry.write().try_apply_changes_with_check(changes, version, run_typecheck, timings)
    }

    pub fn diagnostic_snapshot(&self, uri: &Url) -> Option<DiagnosticSnapshot> {
        self.with_document(uri, |doc| DiagnosticSnapshot {
            analysis_revision: doc.analysis_revision.clone(),
            text: doc.text.clone(),
            diagnostics: doc.diagnostics.clone(),
            sources: doc.diagnostic_sources.clone(),
            version: doc.version,
            file_id: doc.file_id,
        })
    }

    pub fn is_current_snapshot(&self, uri: &Url, snapshot: &DiagnosticSnapshot) -> bool {
        self.with_document(uri, |doc| {
            doc.version == snapshot.version
                && doc.file_id == snapshot.file_id
                && doc.analysis_revision == snapshot.analysis_revision
        })
        .unwrap_or(false)
    }

    /// Get diagnostics for a document
    pub fn get_diagnostics(&self, uri: &Url) -> List<Diagnostic> {
        self.documents
            .get(uri)
            .map(|entry| entry.read().diagnostics.clone())
            .unwrap_or_default()
    }

    /// Get the module for a document
    pub fn get_module(&self, uri: &Url) -> Option<Module> {
        self.documents
            .get(uri)
            .and_then(|entry| entry.read().module.clone())
    }

    /// Get the text content of a document
    pub fn get_text(&self, uri: &Url) -> Option<String> {
        self.documents
            .get(uri)
            .map(|entry| entry.read().text.clone())
    }

    /// Execute a function with read access to a document
    pub fn with_document<F, R>(&self, uri: &Url, f: F) -> Option<R>
    where
        F: FnOnce(&DocumentState) -> R,
    {
        self.documents.get(uri).map(|entry| f(&entry.read()))
    }

    /// Execute a function with write access to a document
    pub fn with_document_mut<F, R>(&self, uri: &Url, f: F) -> Option<R>
    where
        F: FnOnce(&mut DocumentState) -> R,
    {
        self.documents.get(uri).map(|entry| f(&mut entry.write()))
    }

    /// Build just one document's analysis off-lock. A cancelled check or an
    /// intervening edit must leave the previous complete result untouched.
    pub(crate) fn analyse_project_document(
        &self,
        uri: &Url,
        input: ProjectInput<'_>,
        control: &crate::AnalysisControl,
        analyse: impl FnOnce(&mut DocumentState) -> verum_types::Result<()>,
    ) -> verum_types::Result<()> {
        control.check()?;
        let mut draft = DocumentState::empty(
            input.text, input.version, input.file_id, input.source_mode,
        );
        if let Some(module) = input.parsed {
            draft.build_symbol_table(module);
        }
        analyse(&mut draft)?;
        self.publish_analysis(uri, (input.file_id, input.version), control, |live| {
            // Preserve the editor's source and AST allocations. Retire the old
            // diagnostics, types and bindings only after releasing the lock.
            draft.last_parse_us = live.last_parse_us;
            draft.project_check_count = live.project_check_count + 1;
            std::mem::swap(&mut live.text, &mut draft.text);
            std::mem::swap(&mut live.module, &mut draft.module);
            std::mem::swap(live, &mut draft);
        })
    }

    /// All project publications, including reused analyses, target the same
    /// incarnation and edit that supplied the project snapshot.
    pub(crate) fn publish_analysis(
        &self,
        uri: &Url,
        expected: (FileId, i32),
        control: &crate::AnalysisControl,
        publish: impl FnOnce(&mut DocumentState),
    ) -> verum_types::Result<()> {
        self.with_document_mut(uri, |live| {
            control.check()?;
            if (live.file_id, live.version) != expected {
                return Err(verum_types::TypeError::AnalysisCancelled);
            }
            publish(live);
            Ok(())
        })
        .unwrap_or(Err(verum_types::TypeError::AnalysisCancelled))
    }

    /// Iterate over all documents in the store.
    ///
    /// This method enables workspace-wide operations like symbol search.
    /// The callback receives each document's URI and state for processing.
    pub fn for_each_document<F>(&self, mut f: F)
    where
        F: FnMut(&Url, &DocumentState),
    {
        for entry in self.documents.iter() {
            f(entry.key(), &entry.value().read());
        }
    }

    /// Collect results from all documents.
    ///
    /// Maps a function over all documents and collects non-None results.
    pub fn collect_from_documents<F, R>(&self, mut f: F) -> Vec<R>
    where
        F: FnMut(&Url, &DocumentState) -> Option<R>,
    {
        let mut results = Vec::new();
        for entry in self.documents.iter() {
            if let Some(result) = f(entry.key(), &entry.value().read()) {
                results.push(result);
            }
        }
        results
    }

    /// Immutable SDK views participate in document-local requests only.
    /// Exclude them before taking any read locks or cloning open ASTs.
    fn is_workspace_document(uri: &Url) -> bool {
        uri.scheme() != crate::library_source::SCHEME
    }

    pub(crate) fn flat_collect_workspace<F, R>(&self, mut f: F) -> Vec<R>
    where
        F: FnMut(&Url, &DocumentState) -> Vec<R>,
    {
        let mut results = Vec::new();
        for entry in self.documents.iter() {
            if Self::is_workspace_document(entry.key()) {
                results.extend(f(entry.key(), &entry.value().read()));
            }
        }
        results
    }

    /// Get the count of open documents
    pub fn document_count(&self) -> usize {
        self.documents.len()
    }

    /// Open workspace URIs for edits and diagnostic publication.
    pub(crate) fn workspace_uris(&self) -> verum_common::List<Url> {
        self.documents
            .iter()
            .filter(|entry| Self::is_workspace_document(entry.key()))
            .map(|entry| entry.key().clone())
            .collect()
    }

    /// Get a reference to a document's RwLock for advanced access patterns
    ///
    /// Returns an owned reference that can be stored/passed around.
    /// For most cases, prefer `with_document` or `with_document_mut`.
    pub fn get_document(
        &self,
        uri: &Url,
    ) -> Option<dashmap::mapref::one::Ref<'_, Url, RwLock<DocumentState>>> {
        self.documents.get(uri)
    }
}

impl Default for DocumentStore {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
#[path = "../tests/document/project_publication.rs"]
mod project_publication;

#[cfg(test)]
mod symbol_kind_meta_drift_pins {
    use super::*;

    /// Drift-pin: `SymbolKind::meta()` is the canonical
    /// per-variant data table.  Pins variant count, six
    /// classifier flags partition the nine declaration kinds,
    /// cross-cutting invariants, and the from_str/as_str
    /// round-trip.
    #[test]
    fn meta_pin_symbol_kind_round_trip_and_partitions() {
        // 1. Variant count + names + uniqueness.
        assert_eq!(SymbolKind::ALL.len(), 9);
        let mut seen = std::collections::HashSet::new();
        for k in SymbolKind::ALL {
            let m = k.meta();
            assert!(
                m.name.chars().all(|c| c.is_ascii_lowercase() || c == '_'),
                "{:?}: name not snake_case",
                k
            );
            assert!(seen.insert(m.name), "{:?}: duplicate name", k);
            assert_eq!(SymbolKind::from_str(m.name), Some(*k));
        }
        assert_eq!(SymbolKind::from_str("nope"), None);

        // 2. is_callable: Function singleton.
        let call: Vec<_> = SymbolKind::ALL
            .iter()
            .filter(|k| k.meta().is_callable)
            .copied()
            .collect();
        assert_eq!(call, vec![SymbolKind::Function]);

        // 3. is_type_introducing: Type + Variant + Protocol.
        let ty: Vec<_> = SymbolKind::ALL
            .iter()
            .filter(|k| k.meta().is_type_introducing)
            .copied()
            .collect();
        assert_eq!(
            ty,
            vec![SymbolKind::Type, SymbolKind::Variant, SymbolKind::Protocol],
        );

        // 4. is_value_binding: Variable + Parameter + Constant.
        let vb: Vec<_> = SymbolKind::ALL
            .iter()
            .filter(|k| k.meta().is_value_binding)
            .copied()
            .collect();
        assert_eq!(
            vb,
            vec![
                SymbolKind::Variable,
                SymbolKind::Parameter,
                SymbolKind::Constant,
            ],
        );

        // 5. is_member: Field + Variant.
        let mem: Vec<_> = SymbolKind::ALL
            .iter()
            .filter(|k| k.meta().is_member)
            .copied()
            .collect();
        assert_eq!(mem, vec![SymbolKind::Field, SymbolKind::Variant]);

        // 6. is_namespace: Module singleton.
        let ns: Vec<_> = SymbolKind::ALL
            .iter()
            .filter(|k| k.meta().is_namespace)
            .copied()
            .collect();
        assert_eq!(ns, vec![SymbolKind::Module]);

        // 7. is_immutable: Parameter + Constant.
        let im: Vec<_> = SymbolKind::ALL
            .iter()
            .filter(|k| k.meta().is_immutable)
            .copied()
            .collect();
        assert_eq!(im, vec![SymbolKind::Parameter, SymbolKind::Constant]);

        // 8. Cross-cutting: is_callable / is_namespace are
        //    disjoint from each other and from
        //    is_value_binding.  A function is neither a value
        //    binding nor a namespace; a module is neither
        //    callable nor a value.
        for k in SymbolKind::ALL {
            let m = k.meta();
            assert!(
                !(m.is_callable && m.is_value_binding),
                "{:?}: callable ⊕ value_binding",
                k
            );
            assert!(
                !(m.is_namespace && m.is_callable),
                "{:?}: namespace ⊕ callable",
                k
            );
            assert!(
                !(m.is_namespace && m.is_value_binding),
                "{:?}: namespace ⊕ value_binding",
                k
            );
        }

        // 9. is_immutable ⇒ is_value_binding (only value
        //    bindings have immutability semantics — types and
        //    namespaces aren't "mutable" in a meaningful
        //    sense).
        for k in SymbolKind::ALL {
            let m = k.meta();
            assert!(
                !m.is_immutable || m.is_value_binding,
                "{:?}: immutable ⇒ value_binding",
                k
            );
        }

        // 10. Variant is the unique symbol that's both a
        //     member AND a type-introducing kind — sum-type
        //     alternatives are members of their parent type
        //     declaration but each introduces a constructor
        //     name in the type space.  Pinned so a future
        //     refactor that removes one of those bits surfaces
        //     here.
        let intersection: Vec<_> = SymbolKind::ALL
            .iter()
            .filter(|k| k.meta().is_member && k.meta().is_type_introducing)
            .copied()
            .collect();
        assert_eq!(intersection, vec![SymbolKind::Variant]);
    }
}
