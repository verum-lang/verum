//! Expression nodes in the AST.
//!
//! This module defines all expression types in Verum, including:
//! - Literals and identifiers
//! - Arithmetic and logical operations
//! - Function calls and method calls
//! - Control flow (if, match, loops)
//! - Closures and async expressions
//! - Stream comprehensions and pipelines

use crate::attr::Attribute;
use crate::literal::Literal;
use crate::pattern::{MatchArm, Pattern};
use crate::span::{Span, Spanned};
use crate::ty::{Ident, Path, Type};
use serde::{Deserialize, Serialize};
use smallvec::SmallVec;
use verum_common::{Heap, List, Maybe, Text};

/// An expression in Verum.
#[derive(Debug, Clone, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
    /// Reference kind for optimization (CBGR tier selection)
    #[serde(skip)]
    pub ref_kind: Option<ReferenceKind>,
    /// Whether CBGR check has been eliminated for this expression
    #[serde(skip)]
    pub check_eliminated: bool,
    /// Typechecker-resolved call target — populated during type
    /// inference for `Type.method(...)` and `obj.method(...)`
    /// expressions where the dispatch resolves to a single global
    /// function or variant constructor. Codegen consults this
    /// sidecar BEFORE replaying the legacy 7-step name-resolution
    /// cascade in `compile_method_call`; when present it provides
    /// O(1) static dispatch with no string lookups.
    ///
    /// Architectural intent: the typechecker is the single source of
    /// truth for "which function does `Foo.bar(x)` actually call?"
    /// Persisting the resolution onto the AST closes the duplication
    /// where codegen re-derives the same answer through a string-
    /// based cascade.  The legacy cascade remains as a fallback for
    /// AST nodes built outside the typechecker (legacy or
    /// `--verify=runtime` modes).
    #[serde(skip)]
    pub resolved_call_target: Option<ResolvedCallTarget>,
}

impl PartialEq for Expr {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.span == other.span
            && self.check_eliminated == other.check_eliminated
            && self.ref_kind == other.ref_kind
            && self.resolved_call_target == other.resolved_call_target
            && self.kind == other.kind
    }
}

impl Expr {
    pub fn new(kind: ExprKind, span: Span) -> Self {
        Self {
            kind,
            span,
            ref_kind: None,
            check_eliminated: false,
            resolved_call_target: None,
        }
    }

    pub fn literal(lit: Literal) -> Self {
        let span = lit.span;
        Self::new(ExprKind::Literal(lit), span)
    }

    pub fn path(path: Path) -> Self {
        let span = path.span;
        Self::new(ExprKind::Path(path), span)
    }

    /// A single unshadowed name returned directly by a synchronous closure.
    /// Both elaboration and lowering still have to resolve the name in the
    /// enclosing scope and establish the callable's purity and universe.
    pub fn constant_family_term(&self) -> Option<&Expr> {
        let ExprKind::Closure { params, body, async_: false, contexts, .. } = &self.kind else {
            return None;
        };
        if !contexts.is_empty() {
            return None;
        }
        let mut term = body.as_ref();
        loop {
            match &term.kind {
                ExprKind::Block(block) if block.stmts.is_empty() => term = block.expr.as_deref()?,
                ExprKind::Paren(inner) => term = inner,
                _ => break,
            }
        }
        let ExprKind::Path(path) = &term.kind else { return None };
        let ident = path.as_ident()?;
        params.iter().all(|param| matches!(&param.pattern.kind,
            crate::PatternKind::Ident { name, subpattern: None, .. } if name.name != ident.name
        )).then_some(term)
    }

    pub fn ident(name: Ident) -> Self {
        let _span = name.span;
        Self::path(Path::single(name))
    }

    /// Recover the type syntax of a dotted projection rooted at a lexical type
    /// parameter. The caller supplies its actual binder scope, so ordinary
    /// fields and namespaces keep their value interpretation.
    pub fn associated_type_designator(&self, is_type_parameter: impl Fn(&str) -> bool) -> Option<Type> {
        use crate::ty::{PathSegment, TypeKind};
        fn designator(expr: &Expr, accepts: &impl Fn(&str) -> bool) -> Option<Type> {
            let kind = match &expr.kind {
                ExprKind::Field { expr: base, field } => TypeKind::Qualified {
                    self_ty: Heap::new(designator(base, accepts)?),
                    trait_ref: Path::new(List::new(), expr.span),
                    assoc_name: field.clone(),
                },
                ExprKind::Path(path) => {
                    let root = path.as_ident()?;
                    if !accepts(root.as_str()) { return None; }
                    let path = if root.as_str() == "Self" {
                        Path::new(List::from_iter([PathSegment::SelfValue]), expr.span)
                    } else { path.clone() };
                    TypeKind::Path(path)
                }
                _ => return None,
            };
            Some(Type::new(kind, expr.span))
        }
        matches!(self.kind, ExprKind::Field { .. }).then(|| designator(self, &is_type_parameter)).flatten()
    }

    /// Get reference kind for optimization
    pub fn reference_kind(&self) -> Option<ReferenceKind> {
        self.ref_kind
    }

    /// Set reference kind for optimization
    pub fn set_reference_kind(&mut self, kind: ReferenceKind) {
        self.ref_kind = Some(kind);
    }

    /// Check if CBGR check has been eliminated
    pub fn is_check_eliminated(&self) -> bool {
        self.check_eliminated
    }

    /// Mark CBGR check as eliminated
    pub fn mark_check_eliminated(&mut self) {
        self.check_eliminated = true;
    }

    /// The resolved call target — Some when the typechecker has
    /// pre-resolved the dispatch (`Type.method(...)` → global
    /// FunctionId, or variant constructor → tag).  See the field's
    /// docstring on [`Expr::resolved_call_target`] for the
    /// architectural rationale.
    pub fn resolved_call_target(&self) -> Option<&ResolvedCallTarget> {
        self.resolved_call_target.as_ref()
    }

    /// Record a typechecker-resolved call target on this expression.
    /// Called by `verum_types::infer::infer_method_call` when
    /// dispatch resolves unambiguously to a single function or
    /// variant.
    pub fn set_resolved_call_target(&mut self, target: ResolvedCallTarget) {
        self.resolved_call_target = Some(target);
    }
}

impl Spanned for Expr {
    fn span(&self) -> Span {
        self.span
    }
}

/// Capability set for context attenuation
///
/// Represents a set of capabilities that a context can provide.
/// Used with the `attenuate()` method to create restricted sub-contexts.
///
/// Capability expression for context-based access control.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub struct CapabilitySet {
    /// Set of capability flags
    pub capabilities: List<Capability>,
    /// Source span for error reporting
    pub span: Span,
}

impl CapabilitySet {
    /// Create a new capability set
    pub fn new(capabilities: List<Capability>, span: Span) -> Self {
        Self { capabilities, span }
    }

    /// Create an empty capability set (no capabilities)
    pub fn empty(span: Span) -> Self {
        Self {
            capabilities: List::new(),
            span,
        }
    }

    /// Create a capability set with a single capability
    pub fn single(capability: Capability, span: Span) -> Self {
        Self {
            capabilities: vec![capability].into(),
            span,
        }
    }

    /// Check if this set contains a specific capability
    pub fn contains(&self, capability: &Capability) -> bool {
        self.capabilities.iter().any(|c| c == capability)
    }

    /// Check if this set is a subset of another
    pub fn is_subset_of(&self, other: &CapabilitySet) -> bool {
        self.capabilities
            .iter()
            .all(|c| other.capabilities.contains(c))
    }

    /// Check if this set is empty
    pub fn is_empty(&self) -> bool {
        self.capabilities.is_empty()
    }

    /// Get the number of capabilities
    pub fn len(&self) -> usize {
        self.capabilities.len()
    }

    /// Merge two capability sets (union)
    pub fn merge(&self, other: &CapabilitySet) -> Self {
        let mut caps = self.capabilities.clone();
        for cap in &other.capabilities {
            if !caps.contains(cap) {
                caps.push(cap.clone());
            }
        }
        Self {
            capabilities: caps,
            span: self.span,
        }
    }

    /// Intersect two capability sets
    pub fn intersect(&self, other: &CapabilitySet) -> Self {
        let caps: List<Capability> = self
            .capabilities
            .iter()
            .filter(|c| other.capabilities.contains(c))
            .cloned()
            .collect();
        Self {
            capabilities: caps,
            span: self.span,
        }
    }
}

impl Spanned for CapabilitySet {
    fn span(&self) -> Span {
        self.span
    }
}

/// Individual capability that can be granted or restricted
///
/// Capabilities follow common patterns across different contexts.
/// Context implementations can define custom capabilities beyond these standard ones.
///
/// Capability expression for context-based access control.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub enum Capability {
    /// Read-only access (no mutations)
    ReadOnly,

    /// Write-only access (no reads)
    WriteOnly,

    /// Full read and write access
    ReadWrite,

    /// Administrative/elevated privileges
    Admin,

    /// Transaction management capabilities
    Transaction,

    /// Network access capabilities
    Network,

    /// File system access capabilities
    FileSystem,

    /// Database query capabilities
    Query,

    /// Database mutation capabilities
    Execute,

    /// Logging capabilities
    Logging,

    /// Metrics/telemetry capabilities
    Metrics,

    /// Configuration access capabilities
    Config,

    /// Cache access capabilities
    Cache,

    /// Authentication capabilities
    Auth,

    /// Custom named capability
    Custom(Text),
}

/// Static fact-pack for a [`Capability`] — the partition table
/// behind name lookup, alias resolution, and family
/// classification.  Only standard capabilities carry a meta —
/// `Custom(_)` is structurally separate and goes through the
/// payload's own name string.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CapabilityMeta {
    /// Canonical PascalCase display name — the form `as_str`
    /// returns for standard variants, and the form `from_str`
    /// matches against on the wire.
    pub name: &'static str,
    /// Lowercase aliases that resolve to this capability via
    /// case-insensitive lookup (e.g. `"net"` → Network,
    /// `"fs"` → FileSystem, `"tx"` → Transaction).  Always
    /// lowercase + non-empty — drift-pinned in
    /// `meta_pin_capability_aliases_lowercase_and_unique`.
    pub aliases: &'static [&'static str],
    /// Whether this capability gates *data access* — the
    /// read / write / query / execute family.  Used by the
    /// LSP capability checker to render "data-access denied"
    /// vs "infrastructure denied" diagnostics.
    pub is_data_access: bool,
    /// Whether this capability is an *elevation* — Admin
    /// singleton.  Pinned as a singleton so a future
    /// elevated-access variant surfaces as a visible test edit.
    pub is_privileged: bool,
    /// Whether this capability gates *external I/O* —
    /// Network + FileSystem.  Used by the security checker to
    /// gate sandboxed contexts.
    pub is_external_io: bool,
    /// Whether this capability is an *observability* surface
    /// — Logging + Metrics.
    pub is_observability: bool,
    /// Whether this capability is *infrastructure*-grade —
    /// Transaction + Cache + Config + Auth.  Catch-all for
    /// non-data, non-elevation, non-IO, non-observability
    /// capabilities.
    pub is_infrastructure: bool,
}

impl Capability {
    /// All *standard* capability variants in declaration order.
    /// `Custom(_)` is intentionally excluded — it's an open
    /// payload-bearing escape hatch that doesn't have a static
    /// fact-pack.  Drives `from_str`, `TypeCapabilitySet::all`,
    /// and the alias-lookup surface.
    pub const ALL_STANDARD: &'static [Capability] = &[
        Capability::ReadOnly,
        Capability::WriteOnly,
        Capability::ReadWrite,
        Capability::Admin,
        Capability::Transaction,
        Capability::Network,
        Capability::FileSystem,
        Capability::Query,
        Capability::Execute,
        Capability::Logging,
        Capability::Metrics,
        Capability::Config,
        Capability::Cache,
        Capability::Auth,
    ];

    /// Static fact-pack for a standard capability.  Returns
    /// `None` for `Custom(_)`, which lives outside the static
    /// taxonomy.
    pub const fn meta(&self) -> Option<CapabilityMeta> {
        match self {
            Capability::ReadOnly => Some(CapabilityMeta {
                name: "ReadOnly",
                aliases: &["read", "readonly"],
                is_data_access: true,
                is_privileged: false,
                is_external_io: false,
                is_observability: false,
                is_infrastructure: false,
            }),
            Capability::WriteOnly => Some(CapabilityMeta {
                name: "WriteOnly",
                aliases: &["write", "writeonly"],
                is_data_access: true,
                is_privileged: false,
                is_external_io: false,
                is_observability: false,
                is_infrastructure: false,
            }),
            Capability::ReadWrite => Some(CapabilityMeta {
                name: "ReadWrite",
                aliases: &["readwrite"],
                is_data_access: true,
                is_privileged: false,
                is_external_io: false,
                is_observability: false,
                is_infrastructure: false,
            }),
            Capability::Admin => Some(CapabilityMeta {
                name: "Admin",
                aliases: &["admin", "administrator"],
                is_data_access: false,
                is_privileged: true,
                is_external_io: false,
                is_observability: false,
                is_infrastructure: false,
            }),
            Capability::Transaction => Some(CapabilityMeta {
                name: "Transaction",
                aliases: &["transaction", "tx"],
                is_data_access: false,
                is_privileged: false,
                is_external_io: false,
                is_observability: false,
                is_infrastructure: true,
            }),
            Capability::Network => Some(CapabilityMeta {
                name: "Network",
                aliases: &["network", "net"],
                is_data_access: false,
                is_privileged: false,
                is_external_io: true,
                is_observability: false,
                is_infrastructure: false,
            }),
            Capability::FileSystem => Some(CapabilityMeta {
                name: "FileSystem",
                aliases: &["filesystem", "fs"],
                is_data_access: false,
                is_privileged: false,
                is_external_io: true,
                is_observability: false,
                is_infrastructure: false,
            }),
            Capability::Query => Some(CapabilityMeta {
                name: "Query",
                aliases: &["query"],
                is_data_access: true,
                is_privileged: false,
                is_external_io: false,
                is_observability: false,
                is_infrastructure: false,
            }),
            Capability::Execute => Some(CapabilityMeta {
                name: "Execute",
                aliases: &["execute"],
                is_data_access: true,
                is_privileged: false,
                is_external_io: false,
                is_observability: false,
                is_infrastructure: false,
            }),
            Capability::Logging => Some(CapabilityMeta {
                name: "Logging",
                aliases: &["logging", "log"],
                is_data_access: false,
                is_privileged: false,
                is_external_io: false,
                is_observability: true,
                is_infrastructure: false,
            }),
            Capability::Metrics => Some(CapabilityMeta {
                name: "Metrics",
                aliases: &["metrics", "telemetry"],
                is_data_access: false,
                is_privileged: false,
                is_external_io: false,
                is_observability: true,
                is_infrastructure: false,
            }),
            Capability::Config => Some(CapabilityMeta {
                name: "Config",
                aliases: &["config", "configuration"],
                is_data_access: false,
                is_privileged: false,
                is_external_io: false,
                is_observability: false,
                is_infrastructure: true,
            }),
            Capability::Cache => Some(CapabilityMeta {
                name: "Cache",
                aliases: &["cache"],
                is_data_access: false,
                is_privileged: false,
                is_external_io: false,
                is_observability: false,
                is_infrastructure: true,
            }),
            Capability::Auth => Some(CapabilityMeta {
                name: "Auth",
                aliases: &["auth", "authentication"],
                is_data_access: false,
                is_privileged: false,
                is_external_io: false,
                is_observability: false,
                is_infrastructure: true,
            }),
            Capability::Custom(_) => None,
        }
    }

    /// Get the string representation of this capability.
    /// Routes through `meta()` for standard variants;
    /// `Custom(name)` returns the payload name directly.
    pub fn as_str(&self) -> &str {
        match self {
            Capability::Custom(name) => name.as_str(),
            other => other.meta().expect("standard variant has meta").name,
        }
    }

    /// Parse a capability from a string.  Standard PascalCase
    /// names round-trip through `as_str()`; everything else
    /// becomes `Custom(s)`.
    pub fn from_str(s: &str) -> Maybe<Self> {
        for c in Capability::ALL_STANDARD {
            if c.as_str() == s {
                return Maybe::Some(c.clone());
            }
        }
        Maybe::Some(Capability::Custom(Text::from(s)))
    }

    /// Lookup a *standard* capability by case-insensitive name
    /// or alias (e.g. `"NET"` / `"net"` / `"network"` →
    /// `Network`).  Returns `None` for unknown strings —
    /// callers that want a `Custom(_)` fallback should pair
    /// this with their own constructor.  Single source of
    /// truth for the alias table that previously lived in
    /// `MethodCapabilityMapper::capability_from_name`.
    pub fn from_alias(s: &str) -> Option<Self> {
        let lower = s.to_ascii_lowercase();
        for c in Capability::ALL_STANDARD {
            let m = c
                .meta()
                .expect("ALL_STANDARD entries have meta");
            if m.aliases.iter().any(|a| *a == lower) {
                return Some(c.clone());
            }
        }
        None
    }

    /// Check if this is a standard (non-custom) capability
    pub fn is_standard(&self) -> bool {
        !matches!(self, Capability::Custom(_))
    }
}

/// Type property for compile-time type introspection.
///
/// Type properties provide zero-overhead access to type metadata at compile time.
/// These replace deprecated intrinsic functions like `size_of<T>()` with a cleaner
/// postfix syntax: `T.size` instead of `size_of::<T>()`.
///
/// # Examples
/// ```verum
/// Int.size // Size of Int in bytes (8)
/// Float.alignment // Alignment requirement of Float (8)
/// List<Int>.stride // Memory stride for iteration
/// i8.min // Minimum value (-128)
/// i8.max // Maximum value (127)
/// u32.bits // Bit width (32)
/// T.name // Type name as string
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub enum TypeProperty {
    /// Size of the type in bytes
    /// Example: `Int.size` -> 8
    Size,

    /// Alignment requirement of the type in bytes
    /// Example: `Float.alignment` -> 8
    Alignment,

    /// Memory stride for arrays/iteration
    /// Example: `[Int; 10].stride` -> 8
    Stride,

    /// Minimum value (for numeric types)
    /// Example: `i8.min` -> -128
    Min,

    /// Maximum value (for numeric types)
    /// Example: `i8.max` -> 127
    Max,

    /// Bit width (for numeric types)
    /// Example: `Int.bits` -> 64
    Bits,

    /// Type name as a string
    /// Example: `Int.name` -> "Int"
    Name,

    /// Unique type identifier (hash of canonical name)
    /// Example: `Int.id` -> 0x1234567890ABCDEF
    Id,

    /// Whether the type is signed (signed integers and floats are;
    /// unsigned integers and non-numerics are not).
    /// Example: `Int.is_signed` -> true, `UInt.is_signed` -> false
    ///
    /// T0216: this variant exists so that *every* built-in type property
    /// is named in exactly one place. `is_signed` was previously absent
    /// here, which forced it down the field-access route and left two
    /// hand-maintained string tables (the checker's
    /// `builtin_type_property_result_type` and codegen's
    /// `resolve_type_property`) as its only definition — the drift this
    /// enum is meant to make impossible.
    IsSigned,
}

impl TypeProperty {
    /// Parse a type property from an identifier string.
    /// Returns None if the identifier is not a recognized type property.
    pub fn from_str(s: &str) -> Option<Self> {
        match s {
            "size" => Some(TypeProperty::Size),
            "alignment" => Some(TypeProperty::Alignment),
            "stride" => Some(TypeProperty::Stride),
            "min" => Some(TypeProperty::Min),
            "max" => Some(TypeProperty::Max),
            "bits" => Some(TypeProperty::Bits),
            "name" => Some(TypeProperty::Name),
            "id" => Some(TypeProperty::Id),
            "is_signed" => Some(TypeProperty::IsSigned),
            _ => None,
        }
    }

    /// Every built-in type property, in declaration order.
    ///
    /// T0216 — the shared authority for the property NAME SET. The
    /// typechecker and both codegen surfaces derive their notion of
    /// "is this a built-in property?" from here rather than from private
    /// match arms, so a property added to one can never be missing from
    /// another. `ALL` is exhaustive by construction: adding a variant
    /// without adding it here fails `as_str`'s exhaustive match first,
    /// and the round-trip test below pins the two against each other.
    pub const ALL: &'static [TypeProperty] = &[
        TypeProperty::Size,
        TypeProperty::Alignment,
        TypeProperty::Stride,
        TypeProperty::Min,
        TypeProperty::Max,
        TypeProperty::Bits,
        TypeProperty::Name,
        TypeProperty::Id,
        TypeProperty::IsSigned,
    ];

    /// Whether `name` is a built-in type property.
    ///
    /// Prefer this over an ad-hoc `matches!` over string literals: it is
    /// the one membership test, and it stays correct when `ALL` grows.
    pub fn is_builtin_property_name(name: &str) -> bool {
        Self::from_str(name).is_some()
    }

    /// Get the string representation of this type property.
    pub fn as_str(&self) -> &'static str {
        match self {
            TypeProperty::Size => "size",
            TypeProperty::Alignment => "alignment",
            TypeProperty::Stride => "stride",
            TypeProperty::Min => "min",
            TypeProperty::Max => "max",
            TypeProperty::Bits => "bits",
            TypeProperty::Name => "name",
            TypeProperty::Id => "id",
            TypeProperty::IsSigned => "is_signed",
        }
    }
}

impl std::fmt::Display for TypeProperty {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.as_str())
    }
}

/// The kind of expression.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub enum ExprKind {
    /// Literal value: 42, "hello", true
    Literal(Literal),

    /// Path to a value or type: x, std.io.print
    Path(Path),

    /// Binary operation: a + b, x * y
    Binary {
        op: BinOp,
        left: Heap<Expr>,
        right: Heap<Expr>,
    },

    /// Unary operation: !x, -y, *ptr
    Unary { op: UnOp, expr: Heap<Expr> },

    /// Named argument in function calls: name: value
    ///
    /// Used for keyword arguments in function/method calls:
    /// - `foo(x: 1, y: 2)` - named positional args
    /// - `tensor.sum(axis: 0)` - named method args
    /// - `Tensor.rand([100], uniform: (0.0, 1.0))` - distribution params
    NamedArg { name: Ident, value: Heap<Expr> },

    /// Function call: f(a, b, c) or f<T>(a, b) with explicit type arguments
    Call {
        func: Heap<Expr>,
        /// Optional explicit type arguments: func<T>() - Verum uses direct <T> syntax, not turbofish
        type_args: List<crate::ty::GenericArg>,
        args: List<Expr>,
    },

    /// Method call: obj.method(args) or obj.method<T>(args)
    MethodCall {
        receiver: Heap<Expr>,
        method: Ident,
        /// Optional type arguments for generic method calls: method<T>()
        type_args: List<crate::ty::GenericArg>,
        args: List<Expr>,
    },

    /// Field access: obj.field
    Field { expr: Heap<Expr>, field: Ident },

    /// Optional chaining: obj?.field
    OptionalChain { expr: Heap<Expr>, field: Ident },

    /// Tuple field access: tuple.0
    TupleIndex { expr: Heap<Expr>, index: u32 },

    /// Index operation: arr[i]
    Index { expr: Heap<Expr>, index: Heap<Expr> },

    /// Pipeline operator: x |> f |> g
    Pipeline { left: Heap<Expr>, right: Heap<Expr> },

    /// Null coalescing: a ?? b
    NullCoalesce { left: Heap<Expr>, right: Heap<Expr> },

    /// Type cast: x as T
    Cast { expr: Heap<Expr>, ty: Type },

    /// Error propagation: expr?
    Try(Heap<Expr>),

    /// Plain try block without recover or finally: try { ... }
    ///
    /// Grammar: try_expr = 'try' , block ;
    ///
    /// A plain try block creates a Result<T, E> from the block's value,
    /// auto-wrapping the final expression in Ok() and capturing any errors
    /// from ? operators within the block.
    ///
    /// Example:
    /// ```verum
    /// let result: Result<Int, Text> = try {
    ///  let x = some_fallible_op()?;
    ///  x + 1 // Auto-wrapped in Ok(x + 1)
    /// };
    /// ```
    ///
    /// The error type E is inferred from the ? operators used in the block.
    /// If no ? operators are present, E defaults to Never (infallible).
    ///
    /// Throws clause for typed error boundaries (Swift 6-inspired).
    TryBlock(Heap<Expr>),

    /// Try-recover expression: try { ... } recover { pattern => expr, ... }
    ///
    /// Grammar: try_recovery = 'recover' , '{' , match_arms , '}' ;
    ///  try_recovery = 'recover' , '|' , pattern , '|' , expr ;
    ///
    /// The recover block can use either match arms or closure syntax.
    ///
    /// Match arms example:
    /// ```verum
    /// try {
    ///  // code that may fail
    /// } recover {
    ///  SomeError(msg) => print(f"Error: {msg}"),
    ///  OtherError => print(f"Other error"),
    ///  _ => print(f"Unknown error"),
    /// }
    /// ```
    ///
    /// Closure example:
    /// ```verum
    /// try {
    ///  // code that may fail
    /// } recover |e| {
    ///  log(f"Error occurred: {e}")
    /// }
    /// ```
    ///
    /// try/recover/finally structured error handling with pattern matching on error types.
    TryRecover {
        try_block: Heap<Expr>,
        /// Recovery body - either match arms or closure
        recover: RecoverBody,
    },

    /// Try-finally expression: try { ... } finally { ... }
    TryFinally {
        try_block: Heap<Expr>,
        finally_block: Heap<Expr>,
    },

    /// Try-recover-finally expression: try { ... } recover { pattern => expr, ... } finally { ... }
    ///
    /// Grammar: try_handlers = try_recovery , [ try_finally ]
    ///  try_recovery = 'recover' , '{' , match_arms , '}' ;
    ///  try_recovery = 'recover' , '|' , pattern , '|' , expr ;
    ///
    /// Combines recover (match arms or closure) with finally block for resource cleanup.
    ///
    /// Match arms example:
    /// ```verum
    /// try {
    ///  // code that may fail
    /// } recover {
    ///  FileError(msg) => log(f"File error: {msg}"),
    ///  _ => log("Unknown error"),
    /// } finally {
    ///  cleanup()
    /// }
    /// ```
    ///
    /// Closure example:
    /// ```verum
    /// try {
    ///  // code that may fail
    /// } recover |e| log(f"Error: {e}")
    /// finally {
    ///  cleanup()
    /// }
    /// ```
    ///
    /// try/recover/finally structured error handling with pattern matching on error types.
    TryRecoverFinally {
        try_block: Heap<Expr>,
        /// Recovery body - either match arms or closure
        recover: RecoverBody,
        finally_block: Heap<Expr>,
    },

    /// Tuple expression: (a, b, c)
    Tuple(List<Expr>),

    /// Array expression: [a, b, c] or [x; n]
    Array(ArrayExpr),

    /// List comprehension: [x * 2 for x in list if x > 0]
    Comprehension {
        expr: Heap<Expr>,
        clauses: List<ComprehensionClause>,
    },

    /// Stream comprehension: stream [x * 2 for x in source]
    StreamComprehension {
        expr: Heap<Expr>,
        clauses: List<ComprehensionClause>,
    },

    /// Stream literal: stream[1, 2, 3, ...] or stream[0..100]
    /// Lazy stream comprehension expression for deferred evaluation.
    ///
    /// Creates lazy streams from:
    /// - Element list with optional ellipsis for infinite cycle
    /// - Range expressions for lazy ranges
    ///
    /// Examples:
    /// - stream[1, 2, 3, ...] -> cycles [1, 2, 3] infinitely
    /// - stream[0, 1, 2, ...] -> count_from(0) pattern detected
    /// - stream[0..100] -> lazy range [0, 100)
    /// - stream[0..] -> infinite range from 0
    StreamLiteral(StreamLiteralExpr),

    /// Record expression: Point { x: 1, y: 2 }
    Record {
        path: Path,
        fields: List<FieldInit>,
        /// Struct update syntax: { ..base }
        base: Maybe<Heap<Expr>>,
    },

    /// Interpolated string: f"Hello {name}" or sql"SELECT * FROM {table}"
    ///
    /// This represents string interpolation with embedded expressions.
    /// The handler specifies how to process the interpolation (e.g., "f" for format, "sql" for SQL injection protection).
    InterpolatedString {
        /// Handler name (e.g., "f", "sql", "html")
        handler: Text,
        /// Template parts (string segments between interpolations)
        parts: List<Text>,
        /// Interpolated expressions
        exprs: List<Expr>,
    },

    /// Tensor literal with compile-time shape validation: tensor<2, 3> Int { [[1, 2, 3], [4, 5, 6]] }
    /// Tensor literal with compile-time shape validation and SIMD acceleration.
    ///
    /// This is the PRIMARY approach (P0) for tensor literals with compile-time shape validation.
    /// Shape is encoded in the type system for SIMD/GPU optimization.
    ///
    /// Examples:
    /// - tensor<4> f32 { 1.0, 2.0, 3.0, 4.0 } // 1D vector
    /// - tensor<2, 3> Int { [[1, 2, 3], [4, 5, 6]] } // 2D matrix
    /// - tensor<3, 224, 224> u8 { ... } // 3D RGB image
    TensorLiteral {
        /// Shape dimensions (compile-time constants)
        shape: List<u64>,
        /// Element type
        elem_type: Type,
        /// Data expression (nested arrays or flat list)
        data: Heap<Expr>,
    },

    /// Map literal: { "key": value, "key2": value2 }
    ///
    /// Distinguished from records by having key-value pairs where keys are expressions (not identifiers).
    MapLiteral {
        /// Key-value pairs
        entries: List<(Expr, Expr)>,
    },

    /// Set literal: { 1, 2, 3 }
    ///
    /// Distinguished from maps by having single expressions (not key-value pairs).
    SetLiteral {
        /// Set elements
        elements: List<Expr>,
    },

    /// Map comprehension: {k: v for (k, v) in pairs if condition}
    /// Pipeline operator (|>) for left-to-right function chaining.
    ///
    /// Produces Map<K, V> from key-value expressions with iteration.
    /// Disambiguated from map literal by 'for' keyword after value expression.
    ///
    /// Examples:
    /// - {x: x * x for x in 1..10}
    /// - {name: len for name in names if name.len() > 0}
    /// - {(i, j): i * j for i in 0..n for j in 0..m}
    MapComprehension {
        /// Key expression
        key_expr: Heap<Expr>,
        /// Value expression
        value_expr: Heap<Expr>,
        /// Comprehension clauses (for, if, let)
        clauses: List<ComprehensionClause>,
    },

    /// Set comprehension: set{x for x in items if condition}
    /// State machine expression with compile-time state transition verification.
    ///
    /// Produces Set<T> with unique elements from iteration.
    /// Uses 'set' keyword prefix for explicit disambiguation.
    ///
    /// Examples:
    /// - set{user.id for user in users}
    /// - set{n for n in 2..100 if is_prime(n)}
    /// - set{tag for post in posts for tag in post.tags}
    SetComprehension {
        /// Element expression
        expr: Heap<Expr>,
        /// Comprehension clauses (for, if, let)
        clauses: List<ComprehensionClause>,
    },

    /// Generator expression: gen{x for x in items if condition}
    /// Label block expression for named break targets in nested control flow.
    ///
    /// Produces lazy Iterator<T> evaluated on demand.
    /// Memory-efficient for large/infinite sequences.
    ///
    /// Examples:
    /// - gen{x * x for x in 0..} // infinite squares
    /// - gen{expensive(x) for x in items if predicate(x)}
    /// - gen{(x, y) for x in xs for y in ys if x != y}
    GeneratorComprehension {
        /// Element expression
        expr: Heap<Expr>,
        /// Comprehension clauses (for, if, let)
        clauses: List<ComprehensionClause>,
    },

    /// Block expression: { stmt1; stmt2; expr }
    Block(Block),

    /// If expression: if cond { a } else { b }
    If {
        condition: Heap<IfCondition>,
        then_branch: Block,
        else_branch: Maybe<Heap<Expr>>,
    },

    /// Match expression: match x { pattern => expr, ... }
    Match {
        expr: Heap<Expr>,
        arms: List<MatchArm>,
    },

    /// Loop expression: loop { ... }
    Loop {
        /// Optional label: 'label: loop { ... }
        label: Maybe<Text>,
        body: Block,
        /// Loop invariants for verification (zero or more)
        invariants: List<Expr>,
    },

    /// While loop: while cond { ... }
    While {
        /// Optional label: 'label: while cond { ... }
        label: Maybe<Text>,
        condition: Heap<Expr>,
        body: Block,
        /// Loop invariants for verification (zero or more)
        invariants: List<Expr>,
        /// Termination measures (zero or more)
        decreases: List<Expr>,
    },

    /// For loop: for x in iter { ... }
    For {
        /// Optional label: 'label: for x in iter { ... }
        label: Maybe<Text>,
        pattern: Heap<Pattern>,
        iter: Heap<Expr>,
        body: Block,
        /// Loop invariants for verification (zero or more)
        invariants: List<Expr>,
        /// Termination measures (zero or more)
        decreases: List<Expr>,
    },

    /// For-await loop: for await item in async_stream { ... }
    ///
    /// Asynchronously iterates over an async iterable (stream).
    /// This is only valid in async contexts (async fn, async block).
    /// The async_iterable must implement AsyncIterator.
    ///
    /// Grammar: for_await_loop = 'for' , 'await' , pattern , 'in' , expression
    ///  , { loop_annotation } , block_expr ;
    ///
    /// Example:
    /// ```verum
    /// async fn process_stream(stream: AsyncStream<Item>) {
    ///  for await item in stream {
    ///  process(item);
    ///  }
    /// }
    /// ```
    ///
    /// Spec: grammar/verum.ebnf - for_await_loop production (v2.10)
    ForAwait {
        /// Optional label: 'label: for await item in stream { ... }
        label: Maybe<Text>,
        /// Pattern to bind each yielded value
        pattern: Heap<Pattern>,
        /// The async iterable expression (must implement AsyncIterator)
        async_iterable: Heap<Expr>,
        /// Loop body
        body: Block,
        /// Loop invariants for verification (zero or more)
        invariants: List<Expr>,
        /// Termination measures (zero or more)
        decreases: List<Expr>,
    },

    /// Break with optional value and label: break, break 'label, break value, break 'label value
    Break {
        label: Maybe<Text>,
        value: Maybe<Heap<Expr>>,
    },

    /// Continue with optional label: continue or continue 'label
    Continue { label: Maybe<Text> },

    /// Return with optional value: return or return value
    Return(Maybe<Heap<Expr>>),

    /// Throw expression: throw error_value
    ///
    /// Throws an error value in a function with a `throws` clause.
    /// The error value must match one of the declared error types.
    ///
    /// Example:
    /// ```verum
    /// fn validate(s: Text) throws(ValidationError) -> Bool {
    ///  if s.is_empty() {
    ///  throw ValidationError.Empty;
    ///  }
    ///  true
    /// }
    /// ```
    Throw(Heap<Expr>),

    /// Yield expression: yield value
    Yield(Heap<Expr>),

    /// Typeof expression - runtime type introspection
    /// Returns TypeInfo for the runtime type of a value.
    /// Type guard (x is T) for runtime type checking and narrowing.
    /// Example: `typeof(value)` returns `TypeInfo { id, name, kind, protocols }`
    Typeof(Heap<Expr>),

    /// Closure: |x, y| x + y
    /// With contexts: |x, y| using [IO, State] -> T { ... }
    Closure {
        async_: bool,
        move_: bool,
        params: List<ClosureParam>,
        contexts: List<crate::decl::ContextRequirement>,
        return_type: Maybe<Type>,
        body: Heap<Expr>,
    },

    /// Async block: async { ... }
    Async(Block),

    /// Await expression: expr.await
    ///
    /// Suspends the current async context until the future completes.
    /// Can only be used within async functions or blocks.
    ///
    /// Example:
    /// ```verum
    /// let result = fetch_data().await
    /// ```
    Await(Heap<Expr>),

    /// Spawn expression: spawn expr with context requirements
    ///
    /// Spawns a new concurrent task with specified context requirements.
    /// The task runs independently and returns a handle that can be awaited.
    /// Contexts provide dependency injection (NOT algebraic effects).
    ///
    /// Example:
    /// ```verum
    /// let handle = spawn { compute_value() } using [Database, Logger]
    /// ```
    Spawn {
        /// The expression to execute in the spawned task
        expr: Heap<Expr>,
        /// Context requirements for the spawned task
        contexts: List<crate::decl::ContextRequirement>,
    },

    /// Inject expression: `inject TypeName`
    ///
    /// Level 1 static dependency injection. Resolves a type from the DI container.
    /// Cost: 0ns for Singleton (field access), ~3ns for Request, ~8ns for Transient.
    ///
    /// Grammar: inject_expr = 'inject' , type_path ;
    /// Spec: context-system §1A — the production is `inject_expr` in
    /// grammar/verum.ebnf; worked example in docs/by-example/16-context-system/.
    /// (The path cited here previously, docs/detailed/16-context-system.md,
    /// does not exist in this tree and never did.)
    Inject {
        /// The type to inject
        type_path: crate::ty::Path,
    },

    /// Async select expression: `select [biased] { arm1 => expr1, arm2 => expr2, default => expr3 }`
    ///
    /// Waits for one of multiple futures to complete and executes the corresponding arm.
    /// Similar to Go's select or Tokio's select! macro, but as a first-class expression.
    ///
    /// Spec: grammar/verum.ebnf - select_expr production
    /// Select expression for multiplexing over channels or async operations.
    ///
    /// Example:
    /// ```verum
    /// let result = select {
    ///  data = fetch_data().await => process(data),
    ///  _ = timeout(1000).await => Err("timeout"),
    ///  default => cached_value,
    /// };
    /// ```
    Select {
        /// Whether the select is biased (left-to-right priority evaluation)
        /// If true, earlier arms have higher priority when multiple futures are ready.
        biased: bool,
        /// The select arms (futures to await with their handlers)
        arms: List<SelectArm>,
        /// Span of the entire select expression
        span: Span,
    },

    /// Nursery expression: structured concurrency with guaranteed task completion
    ///
    /// Implements structured concurrency where all spawned tasks MUST complete
    /// before the nursery scope exits. If any task panics, all others are cancelled.
    ///
    /// Nursery block for structured concurrency with bounded task lifetimes.
    /// Grammar: grammar/verum.ebnf Section 2.12.3 - nursery_expr
    ///
    /// # Semantics
    /// - All tasks spawned within nursery must complete before nursery exits
    /// - If any task panics/errors, all other tasks are cancelled
    /// - Supports optional timeout and error recovery
    /// - Task results are collected and available after nursery
    ///
    /// # Examples
    /// ```verum
    /// // Basic nursery - all tasks complete before scope exits
    /// nursery {
    ///  let a = spawn fetch_a();
    ///  let b = spawn fetch_b();
    /// }
    ///
    /// // Nursery with timeout
    /// nursery(timeout: 5.seconds) {
    ///  let result = spawn fetch_data();
    /// } on_cancel {
    ///  cleanup();
    /// }
    ///
    /// // Nursery with error recovery
    /// nursery {
    ///  let a = spawn fetch_a();
    /// } recover {
    ///  TimeoutError => default_value,
    /// }
    /// ```
    Nursery {
        /// Optional nursery configuration
        options: NurseryOptions,
        /// The body block where tasks are spawned
        body: Block,
        /// Optional cancellation handler
        on_cancel: Maybe<Block>,
        /// Optional error recovery handler
        recover: Maybe<RecoverBody>,
        /// Source span
        span: Span,
    },

    /// Unsafe block: unsafe { ... }
    Unsafe(Block),

    /// Meta expression: meta { ... }
    Meta(Block),

    /// Quote expression for code generation: quote { token_tree } or quote(N) { token_tree }
    ///
    /// Quote expressions are used in meta functions to generate code at compile-time.
    /// The optional stage parameter specifies the target stage for N-level staged compilation.
    ///
    /// Syntax:
    /// - `quote { token_tree }` - Generate code for the default stage (N-1)
    /// - `quote(N) { token_tree }` - Generate code for stage N
    ///
    /// Within the token tree, interpolation is supported:
    /// - `$ident` - Splice the value of identifier
    /// - `${expr}` - Splice the result of expression
    /// - `$[for pattern in expr { ... }]` - Repetition
    /// - `$(stage N){ expr }` - Stage-specific escape
    ///
    /// Examples:
    /// ```verum
    /// meta fn generate_impl<T>() -> TokenStream {
    ///  quote {
    ///  implement Display for $T {
    ///  fn fmt(&self, f: &mut Formatter) -> FormatResult {
    ///  f.write_str(stringify!($T))
    ///  }
    ///  }
    ///  }
    /// }
    ///
    /// // Stage-specific quote for multi-level staging
    /// meta(2) fn gen_stage_1() -> TokenStream {
    ///  quote(1) { fn generated() -> Int { 42 } }
    /// }
    /// ```
    ///
    /// Spec: grammar/verum.ebnf - quote_expr production
    /// Staged meta-programming expression for compile-time code generation.
    Quote {
        /// Target stage for code generation (None = default stage N-1)
        target_stage: Option<u32>,
        /// The token tree to be interpolated and generated
        tokens: List<TokenTree>,
    },

    /// Stage escape expression: $(stage N){ expr }
    ///
    /// Used within quote blocks to escape to a specific stage and evaluate
    /// an expression at that stage. The result is spliced back into the
    /// surrounding quoted code.
    ///
    /// This enables multi-stage computation where values computed at higher
    /// stages can be injected into lower-stage code generation.
    ///
    /// Syntax: `$(stage N){ expr }`
    ///
    /// Examples:
    /// ```verum
    /// // In a stage-2 function, generate stage-1 code with computed values
    /// meta(2) fn generate_family() -> TokenStream {
    ///  let count = compute_member_count(); // Evaluated at stage 2
    ///  quote {
    ///  meta fn derive_member() -> TokenStream {
    ///  // count is evaluated at stage 2 and injected here
    ///  let field_count = $(stage 2){ count };
    ///  quote { }
    ///  }
    ///  }
    /// }
    /// ```
    ///
    /// Spec: grammar/verum.ebnf - quote_stage_escape production
    /// Staged meta-programming expression for compile-time code generation.
    StageEscape {
        /// The stage at which to evaluate the expression
        stage: u32,
        /// The expression to evaluate at the specified stage
        expr: Heap<Expr>,
    },

    /// Lift expression: `lift(expr)` - syntactic sugar for `$(stage current){ expr }`
    ///
    /// Lifts a compile-time value into the generated code at the current stage.
    /// This is a convenience syntax for stage escapes where the stage level is
    /// the current stage (most common use case).
    ///
    /// ## Syntax
    /// ```verum
    /// lift(expr)
    /// ```
    ///
    /// ## Equivalent to
    /// ```verum
    /// $(stage current){ expr }
    /// ```
    ///
    /// ## Example
    /// ```verum
    /// meta fn generate_constant() -> Ast {
    ///  let value = 42;
    ///  quote {
    ///  let x = lift(value); // Lifts compile-time value into generated code
    ///  x
    ///  }
    /// }
    /// ```
    ///
    /// Spec: grammar/verum.ebnf - quote_lift production
    /// Compile-time evaluation of meta expressions with staging support.
    Lift {
        /// The expression to lift into the current stage
        expr: Heap<Expr>,
    },

    /// Meta-level function expression: @file, @line, @cfg(debug), @const expr, etc.
    ///
    /// These are compile-time intrinsics that provide source location information,
    /// configuration checks, compile-time evaluation, and other meta-level features.
    ///
    /// Syntax: `@name` or `@name(args)`
    ///
    /// Examples:
    /// ```verum
    /// let file = @file; // Source file name
    /// let line = @line; // Source line number
    /// let col = @column; // Source column
    /// if @cfg(debug) { ... } // Configuration check
    /// const X = @const expr; // Compile-time evaluation
    /// @stringify(identifier) // Token stringification
    /// @concat("a", "b") // Compile-time concatenation
    /// @warning("deprecated") // Compile-time warning
    /// ```
    ///
    /// Spec: grammar/verum.ebnf Section 2.20.6 - Meta-Level Functions
    MetaFunction {
        /// Name of the meta-function (file, line, column, cfg, const, stringify, etc.)
        name: Ident,
        /// Optional arguments (for @cfg(cond), @const expr, @stringify(tokens), etc.)
        args: List<Expr>,
        /// Whether the call-part was WRITTEN.
        ///
        /// The grammar makes it optional —
        /// `meta_function = '@' , meta_function_name , [ '(' , [ argument_list ] , ')' ]`
        /// — so `@sin` and `@sin()` are different programs that both arrive
        /// here with zero arguments. The first names the meta-function; the
        /// second calls it with none.
        ///
        /// Without this flag an arity check cannot tell them apart, and the
        /// two demands are opposite: `@abs()` must be REFUSED (that refusal
        /// is T1124's subject — it used to be an internal compiler error)
        /// while `integrate(@sin, 0.0, 3.14, 100000)` in
        /// `L0-critical/vbc/stress/002_computation_stress.vr` passes `@sin`
        /// as a value and must not be.
        parenthesized: bool,
    },

    /// Macro invocation: path!(args)
    ///
    /// Represents compile-time macro expansion with token tree arguments.
    /// The macro system processes this during parsing/compilation.
    ///
    /// Syntax: `macro_name!(args)` or `path::to::macro!(args)`
    ///
    /// Examples:
    /// ```verum
    /// println!("Hello, world!")
    /// vec![1, 2, 3]
    /// assert_eq!(x, 42)
    /// ```
    ///
    /// Spec: grammar/verum.ebnf - meta_call production
    MacroCall {
        /// Path to the macro (e.g., println, vec, std::assert_eq)
        path: Path,
        /// Token tree arguments (unparsed tokens in delimiters)
        args: MacroArgs,
    },

    /// Context handler binding: use C = handler in expr
    ///
    /// This binds a context handler for context C within the scope of expr.
    /// The handler expression is invoked when the context C is triggered,
    /// and the body expression executes with the bound handler in scope.
    ///
    /// Syntax: `use ContextName = handler_expr in body_expr`
    ///
    /// Example:
    /// ```verum
    /// use State = state_handler in {
    ///  get() + 1
    /// }
    /// ```
    UseContext {
        /// The context being handled (e.g., State, IO, Error)
        context: Path,
        /// The handler expression that implements the context operations
        handler: Heap<Expr>,
        /// The expression in which the handler is active
        body: Heap<Expr>,
    },

    /// Type bound condition for compile-time context requirements: T: Bound
    ///
    /// Used in conditional context requirements like:
    /// `using [Validator if T: Validatable]`
    ///
    /// This is evaluated at compile-time to determine if the context is required.
    TypeBound {
        /// The type parameter (e.g., T)
        type_param: Ident,
        /// The bound type (e.g., Validatable)
        bound: Heap<crate::ty::Type>,
    },

    /// Range expression: a..b or a..=b
    Range {
        start: Maybe<Heap<Expr>>,
        end: Maybe<Heap<Expr>>,
        inclusive: bool,
    },

    /// Universal quantifier: ∀x: T. predicate(x)
    ///
    /// Used in dependent types and formal verification (v2.0+).
    /// Expresses that a predicate holds for all values of a type.
    ///
    /// Example:
    /// ```verum
    /// forall (x: Int) => x + 0 == x
    /// ```
    ///
    /// Type-level computation (v2.0+ planned): types that depend on values.
    /// Universal/existential quantifiers for proof terms (v2.0+ planned).
    Forall {
        /// Quantified variable bindings (supports multiple bindings)
        /// Each binding specifies pattern, optional type, optional domain, optional guard
        bindings: List<QuantifierBinding>,
        /// Predicate body (must be boolean-valued)
        body: Heap<Expr>,
    },

    /// Existential quantifier: ∃x: T. predicate(x) or ∃x ∈ S. predicate(x)
    ///
    /// Used in dependent types and formal verification (v2.0+).
    /// Expresses that there exists at least one value satisfying a predicate.
    ///
    /// Examples:
    /// ```verum
    /// exists (x: Int) => x * x == 4 // type-based
    /// exists x in items. x > 0 // collection-based
    /// exists x in items where x > 0. x < 10 // with guard
    /// ```
    ///
    /// Type-level computation (v2.0+ planned): types that depend on values.
    /// Universal/existential quantifiers for proof terms (v2.0+ planned).
    /// Quantifier expression for dependent types and proofs.
    Exists {
        /// Quantified variable bindings (supports multiple bindings)
        /// Each binding specifies pattern, optional type, optional domain, optional guard
        bindings: List<QuantifierBinding>,
        /// Predicate body (must be boolean-valued)
        body: Heap<Expr>,
    },

    /// Parenthesized expression for clarity
    Paren(Heap<Expr>),

    /// Destructuring assignment expression
    ///
    /// Allows assignment to tuple, record, or array patterns:
    /// - `(a, b) = (b, a);` - tuple swap
    /// - `Point { x, y } = compute_point();` - record destructuring
    /// - `[first, second, ..] = items;` - array destructuring
    /// - `(x, y) += (dx, dy);` - compound destructuring
    ///
    /// The pattern on the LHS is validated to only contain assignable targets:
    /// - Identifiers (must be mutable variables in scope)
    /// - Place expressions (field access, index, deref, tuple index)
    /// - Wildcards (values discarded)
    ///
    /// Nested destructuring is supported: `((a, b), c) = nested_tuple();`
    ///
    /// Algebraic effect handler expression (experimental).
    DestructuringAssign {
        /// The destructuring pattern (tuple, record, array with places)
        pattern: Pattern,
        /// Assignment operator (=, +=, -=, etc.)
        op: BinOp,
        /// Value expression on the right-hand side
        value: Heap<Expr>,
    },

    /// Pattern test expression: `value is Pattern` or `value is not Pattern`
    ///
    /// Tests whether a value matches a pattern, returning a boolean.
    /// This replaces Rust's `matches!(x, P)` macro with cleaner syntax.
    ///
    /// Examples:
    /// ```verum
    /// if x is Some(value) { ... }
    /// if result is not Err(_) { ... }
    /// let valid = response is Ok { status: 200 };
    /// ```
    ///
    /// Built-in function call: print, panic, assert, assert_eq, unreachable, join, select.
    Is {
        /// The expression to test
        expr: Heap<Expr>,
        /// The pattern to match against
        pattern: Pattern,
        /// Whether the test is negated (is not)
        negated: bool,
    },

    /// Context capability attenuation: context.attenuate(capabilities)
    ///
    /// Context access expression: reads from the current task-local context environment.
    ///
    /// Creates a restricted sub-context with reduced capabilities.
    /// The attenuated context can be used with `using [attenuated as OriginalType]`.
    ///
    /// Example:
    /// ```verum
    /// let read_only = Database.attenuate(Capability.ReadOnly);
    /// using [read_only as Database] {
    ///  db.query("SELECT * FROM users") // OK
    ///  db.execute("DELETE FROM users") // COMPILE ERROR
    /// }
    /// ```
    Attenuate {
        /// The context expression being attenuated
        context: Heap<Expr>,
        /// The capability set to restrict to
        capabilities: CapabilitySet,
    },

    /// Type property access: T.size, T.alignment, T.stride, T.min, T.max, T.bits, T.name
    ///
    /// Provides compile-time access to type metadata. This is the modern syntax
    /// that replaces the deprecated size_of<T>() function-style syntax.
    ///
    /// Example:
    /// ```verum
    /// let sz = Int.size; // Size of Int in bytes
    /// let align = f64.alignment; // Alignment requirement
    /// let name = MyType.name; // Type name as Text
    /// let bits = u32.bits; // Bit width (32)
    /// let min_val = i8.min; // Minimum value (-128)
    /// let max_val = i8.max; // Maximum value (127)
    /// let stride = [Int; 10].stride; // Element stride in arrays
    /// ```
    TypeProperty {
        /// The type whose property is being accessed
        ty: Type,
        /// The property being accessed
        property: TypeProperty,
    },

    /// Type expression in expression position: List<Int>, Repository<User>
    ///
    /// This allows using a generic type in expression position, enabling patterns like:
    /// - Context method calls: `Repository<User>.find(id)`
    /// - Static method calls: `List<Int>.new()`
    /// - Associated function calls: `Map<Text, Int>.with_capacity(10)`
    ///
    /// The type checker resolves these to the appropriate method dispatch.
    ///
    /// # Examples
    /// ```verum
    /// // Context method call with generic context
    /// fn uses_user_repo() using [Repository<User>] {
    ///  Repository<User>.find(1)
    /// }
    ///
    /// // Static method on generic type
    /// let list = List<Int>.new();
    /// ```
    TypeExpr(Type),

    /// Inline assembly expression: @asm("template", operands, options)
    ///
    /// Provides escape hatch for platform-specific operations while maintaining
    /// type safety through operand constraints.
    ///
    /// # Syntax
    ///
    /// ```verum
    /// @asm(
    ///  "assembly template with {0}, {1}",
    ///  [
    ///  out("=r", result),
    ///  in("r", input),
    ///  inout("=r", &mut value),
    ///  ],
    ///  volatile, preserves_flags
    /// )
    /// ```
    ///
    /// # Template Syntax
    ///
    /// - `{0}`, `{1}`, etc. - positional operand references
    /// - `{name}` - named operand references
    /// - `{{` / `}}` - literal braces
    ///
    /// # Operand Constraints
    ///
    /// - `in("constraint", expr)` - input operand
    /// - `out("constraint", lvalue)` - output operand
    /// - `inout("constraint", lvalue)` - input/output operand
    /// - `inlateout("constraint", expr, lvalue)` - late output
    /// - `sym(symbol)` - symbolic operand
    /// - `const(expr)` - constant expression
    ///
    /// # Common Constraints
    ///
    /// - `"r"` - general purpose register
    /// - `"m"` - memory location
    /// - `"i"` - immediate integer
    /// - `"x"` - SSE register (x86)
    /// - `"v"` - vector register (ARM)
    ///
    /// Inline assembly expression for direct hardware access in systems programming.
    InlineAsm {
        /// Assembly template string with operand placeholders
        template: Text,
        /// Input and output operands
        operands: List<AsmOperand>,
        /// Options (volatile, preserves_flags, etc.)
        options: AsmOptions,
    },

    /// Calculational proof block: calc { expr == { by justification } expr ... }
    ///
    /// Enables equational reasoning chains in both proof and regular contexts.
    /// Each step relates expressions via a relation (==, <, <=, etc.) with a justification.
    CalcBlock(crate::decl::CalculationChain),

    /// Copattern body: defines a coinductive value by observation.
    ///
    /// Used as the body of a `cofix fn` to specify what each observation/destructor returns.
    /// Each arm maps an observation name to the expression that is returned when the
    /// observation is applied to the coinductive value.
    ///
    /// # Syntax
    /// ```verum
    /// cofix fn nats_from(n: Int) -> Stream<Int> {
    ///  .head => n,
    ///  .tail => nats_from(n + 1),
    /// }
    /// ```
    ///
    /// # Semantics
    /// A copattern body defines an element of a coinductive type by exhaustively
    /// specifying the result of every destructor/observation. The productivity
    /// checker (`verum_types::coinductive_analysis`) verifies that each recursive
    /// call is guarded by at least one observation (ensuring the stream is productive).
    ///
    /// Spec: grammar/verum.ebnf - copattern_body production
    CopatternBody {
        arms: List<CopatternArm>,
        span: Span,
    },
}

/// A single arm in a copattern body.
///
/// Binds an observation name (destructor) to the expression to evaluate when
/// that observation is applied to the coinductive value being defined.
///
/// # Syntax
/// ```text
/// .observation_name => expression
/// ```
///
/// # Example
/// `.head => n` — the `head` observation returns `n`
/// `.tail => nats_from(n + 1)` — the `tail` observation returns `nats_from(n + 1)`
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub struct CopatternArm {
    /// The observation/destructor name (without leading `.`)
    pub observation: Ident,
    /// Expression evaluated when this observation is applied
    pub body: Heap<Expr>,
    /// Source span covering `.observation => body`
    pub span: Span,
}

impl Spanned for CopatternArm {
    fn span(&self) -> Span {
        self.span
    }
}

// =============================================================================
// INLINE ASSEMBLY TYPES
// =============================================================================

/// Inline assembly operand.
///
/// Represents a single operand in an @asm expression, specifying how
/// data flows between Verum and the assembly code.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub struct AsmOperand {
    /// The operand direction and constraint
    pub kind: AsmOperandKind,
    /// Optional name for the operand (for named references in template)
    pub name: Maybe<Ident>,
    /// Source span
    pub span: Span,
}

/// Kind of assembly operand.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub enum AsmOperandKind {
    /// Input operand: in("constraint", expr)
    In {
        constraint: AsmConstraint,
        expr: Heap<Expr>,
    },
    /// Output operand: out("constraint", lvalue)
    Out {
        constraint: AsmConstraint,
        /// Output location (must be assignable)
        place: Heap<Expr>,
        /// Whether to initialize the output location before use
        late: bool,
    },
    /// Input and output operand: inout("constraint", lvalue)
    InOut {
        constraint: AsmConstraint,
        /// Place to read from and write to
        place: Heap<Expr>,
    },
    /// Split input/output: inlateout("constraint", in_expr, out_place)
    InLateOut {
        constraint: AsmConstraint,
        /// Input expression
        in_expr: Heap<Expr>,
        /// Output place (assigned after all inputs consumed)
        out_place: Heap<Expr>,
    },
    /// Symbolic operand: sym(symbol)
    /// References a symbol (function, static) by address
    Sym { path: Path },
    /// Constant expression: const(expr)
    /// Compile-time constant to embed in assembly
    Const { expr: Heap<Expr> },
    /// Clobbers: clobber("register")
    /// Indicates registers modified but not used as operands
    Clobber { reg: Text },
}

/// Assembly operand constraint.
///
/// Constraints specify which registers or memory locations can be used
/// for an operand.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub struct AsmConstraint {
    /// The constraint string (e.g., "r", "m", "=r", "+r")
    pub constraint: Text,
    /// Source span for error reporting
    pub span: Span,
}

impl AsmConstraint {
    pub fn new(constraint: impl Into<Text>, span: Span) -> Self {
        Self {
            constraint: constraint.into(),
            span,
        }
    }

    /// Check if this is an output constraint (starts with '=' or '+')
    pub fn is_output(&self) -> bool {
        self.constraint.starts_with("=") || self.constraint.starts_with("+")
    }

    /// Check if this is an input/output constraint (starts with '+')
    pub fn is_inout(&self) -> bool {
        self.constraint.starts_with("+")
    }

    /// Check if this is a memory constraint
    pub fn is_memory(&self) -> bool {
        self.constraint.contains("m")
    }

    /// Check if this is a register constraint
    pub fn is_register(&self) -> bool {
        self.constraint.contains("r")
            || self.constraint.contains("a")  // specific register (eax)
            || self.constraint.contains("b")  // specific register (ebx)
            || self.constraint.contains("c")  // specific register (ecx)
            || self.constraint.contains("d") // specific register (edx)
    }

    /// Get the base constraint without modifiers
    pub fn base(&self) -> Text {
        let s = self.constraint.as_str();
        let s = s.trim_start_matches('=');
        let s = s.trim_start_matches('+');
        let s = s.trim_start_matches('&');
        Text::from(s)
    }
}

/// Assembly options/flags.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub struct AsmOptions {
    /// Assembly may have observable side effects (prevents elimination)
    pub volatile: bool,
    /// Assembly does not modify the condition/flags register
    pub preserves_flags: bool,
    /// Assembly does not read memory
    pub nomem: bool,
    /// Assembly does not write memory (read-only memory access)
    pub readonly: bool,
    /// Assembly may unwind (for exception handling)
    pub may_unwind: bool,
    /// Pure assembly (no side effects, can be CSE'd)
    pub pure_asm: bool,
    /// Noreturn - assembly does not return
    pub noreturn: bool,
    /// Nostack - assembly does not use the stack
    pub nostack: bool,
    /// Assembly uses Intel syntax (default is AT&T on x86)
    pub intel_syntax: bool,
    /// Target-specific options
    pub raw_options: List<Text>,
    /// Source span
    pub span: Span,
}

impl AsmOptions {
    pub fn new(span: Span) -> Self {
        Self {
            span,
            ..Default::default()
        }
    }

    /// Create volatile assembly options (default for most asm)
    pub fn volatile(span: Span) -> Self {
        Self {
            volatile: true,
            span,
            ..Default::default()
        }
    }

    /// Check if assembly is purely computational (can be optimized)
    pub fn is_pure(&self) -> bool {
        self.pure_asm && !self.volatile && self.nomem
    }
}

impl Spanned for AsmOperand {
    fn span(&self) -> Span {
        self.span
    }
}

impl Spanned for AsmConstraint {
    fn span(&self) -> Span {
        self.span
    }
}

impl Spanned for AsmOptions {
    fn span(&self) -> Span {
        self.span
    }
}

// =============================================================================
// BINARY OPERATORS
// =============================================================================

/// Binary operators.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub enum BinOp {
    // Arithmetic
    Add, // +
    Sub, // -
    Mul, // *
    Div, // /
    Rem, // %
    Pow, // **

    // Comparison
    Eq, // ==
    Ne, // !=
    Lt, // <
    Le, // <=
    Gt, // >
    Ge, // >=
    In, // in (containment check)

    // Logical
    And,   // &&
    Or,    // ||
    Imply, // -> (for formal proofs)
    Iff,   // <-> (biconditional, for formal proofs)

    // Collection
    Concat, // ++ (list/sequence concatenation)

    // Bitwise
    BitAnd, // &
    BitOr,  // |
    BitXor, // ^
    Shl,    // <<
    Shr,    // >>

    // Assignment
    Assign,       // =
    AddAssign,    // +=
    SubAssign,    // -=
    MulAssign,    // *=
    DivAssign,    // /=
    RemAssign,    // %=
    BitAndAssign, // &=
    BitOrAssign,  // |=
    BitXorAssign, // ^=
    ShlAssign,    // <<=
    ShrAssign,    // >>=
}

// =========================================================================
// BinOp metadata — single source of truth for the 34 variants.
//
// Pre-refactor BinOp carried four parallel match-arm accessors —
// `as_str`, `is_assignment`, `is_comparison`, `is_commutative` —
// each independently spelling out per-variant data.  One latent
// drift defect closed by structural per-variant tagging:
//
// * `is_commutative()` flagged 9 of the 10 commutative variants —
//   `Iff` (biconditional `↔`, line 1782) was missed.  The SMT
//   verification cache at
//   `verum_smt/src/verification_cache.rs:82` uses
//   `is_commutative` to canonicalise expressions for hashing;
//   pre-fix it could not dedupe `a <-> b` vs `b <-> a` queries.
//   Iff is commutative under classical logic
//   (`a ↔ b ≡ b ↔ a`), so the pre-fix table was an oversight.
//
// Same drift-collapse pattern as the verum_vbc sub-opcode meta()
// series, the verum_compiler LintMeta consolidation, and the
// verum_kernel KernelRule.meta() / AntiPatternCode.meta() /
// Lifecycle.meta() refactors.
// =========================================================================

/// Functional band a `BinOp` belongs to.  Bands are stamped
/// per-variant via `meta()` rather than scattered across multiple
/// `matches!()` predicates, so adding a new operator only requires
/// updating the meta() arm — every accessor projects through it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BinOpCategory {
    /// `+` / `-` / `*` / `/` / `%` / `**`.
    Arithmetic,
    /// `==` / `!=` / `<` / `<=` / `>` / `>=`.  `In` is
    /// containment-check, not numeric comparison, and lives in
    /// `Collection`.
    Comparison,
    /// `&&` / `||` / `->` / `<->`.
    Logical,
    /// `++` (list concat) / `in` (containment check).
    Collection,
    /// `&` / `|` / `^` / `<<` / `>>`.
    Bitwise,
    /// `=` and the `*Assign` family.
    Assignment,
}

impl BinOpCategory {
    /// Display string for diagnostics.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Arithmetic => "Arithmetic",
            Self::Comparison => "Comparison",
            Self::Logical    => "Logical",
            Self::Collection => "Collection",
            Self::Bitwise    => "Bitwise",
            Self::Assignment => "Assignment",
        }
    }
}

/// Co-located metadata for one `BinOp` variant.
///
/// Every reference-data field a caller might ask for is captured
/// here; `BinOp::meta()` is the only site that constructs values
/// of this type.
#[derive(Debug, Clone, Copy)]
pub struct BinOpMeta {
    /// Surface-syntax string (`"+"`, `"<->"`, `"+="`).
    pub as_str: &'static str,
    /// Functional band the variant belongs to.
    pub category: BinOpCategory,
    /// True for assignment ops (`=`, `+=`, etc.) — also encoded
    /// as `category == Assignment` (band-iff invariant pinned in
    /// drift tests).
    pub is_assignment: bool,
    /// True for ordered/equality comparisons that produce a
    /// `Bool` — `==` / `!=` / `<` / `<=` / `>` / `>=`.  Also
    /// encoded as `category == Comparison`.
    pub is_comparison: bool,
    /// True for cross-cutting commutativity (`a op b == b op a`).
    /// Spans bands: arithmetic `Add`/`Mul`, comparison `Eq`/`Ne`,
    /// logical `And`/`Or`/`Iff`, bitwise `BitAnd`/`BitOr`/`BitXor`.
    /// Closing the legacy `Iff` undercount restores SMT
    /// canonicalization parity for biconditional queries.
    pub is_commutative: bool,
}

impl BinOp {
    /// All variants in stable order.  The canonical iteration
    /// source for drift-pin tests; adding a new operator requires
    /// exactly one entry here plus one `meta()` arm.
    pub const ALL: &'static [Self] = &[
        // Arithmetic
        Self::Add, Self::Sub, Self::Mul, Self::Div, Self::Rem, Self::Pow,
        // Comparison
        Self::Eq, Self::Ne, Self::Lt, Self::Le, Self::Gt, Self::Ge,
        // Collection
        Self::In, Self::Concat,
        // Logical
        Self::And, Self::Or, Self::Imply, Self::Iff,
        // Bitwise
        Self::BitAnd, Self::BitOr, Self::BitXor, Self::Shl, Self::Shr,
        // Assignment
        Self::Assign,
        Self::AddAssign, Self::SubAssign, Self::MulAssign,
        Self::DivAssign, Self::RemAssign,
        Self::BitAndAssign, Self::BitOrAssign, Self::BitXorAssign,
        Self::ShlAssign, Self::ShrAssign,
    ];

    /// The standard declaration selected when this binary operator is overloaded.
    /// A method with the same spelling on a different protocol is a distinct member.
    pub const fn standard_protocol_member(self) -> Option<(&'static str, &'static str)> {
        Some(match self {
            Self::Add => ("Add", "add"),
            Self::Sub => ("Sub", "sub"),
            Self::Mul => ("Mul", "mul"),
            Self::Div => ("Div", "div"),
            Self::Rem => ("Rem", "rem"),
            Self::Pow => ("Pow", "pow"),
            Self::Eq => ("Eq", "eq"),
            Self::Ne => ("Eq", "ne"),
            Self::Lt => ("Ord", "lt"),
            Self::Le => ("Ord", "le"),
            Self::Gt => ("Ord", "gt"),
            Self::Ge => ("Ord", "ge"),
            Self::BitAnd => ("BitAnd", "bitand"),
            Self::BitOr => ("BitOr", "bitor"),
            Self::BitXor => ("BitXor", "bitxor"),
            Self::Shl => ("Shl", "shl"),
            Self::Shr => ("Shr", "shr"),
            Self::Imply => ("Imply", "imply"),
            _ => return None,
        })
    }

    /// Returns co-located metadata for this binary operator.
    /// Single source of truth for `as_str` / `category` /
    /// `is_assignment` / `is_comparison` / `is_commutative`.
    pub const fn meta(self) -> BinOpMeta {
        use BinOpCategory::{
            Arithmetic, Assignment, Bitwise, Collection, Comparison, Logical,
        };
        macro_rules! m {
            ($s:expr, $cat:ident, asgn=$asgn:literal, cmp=$cmp:literal, comm=$comm:literal $(,)?) => {
                BinOpMeta {
                    as_str: $s,
                    category: $cat,
                    is_assignment: $asgn,
                    is_comparison: $cmp,
                    is_commutative: $comm,
                }
            };
        }
        match self {
            // ===== Arithmetic =====
            Self::Add        => m!("+",    Arithmetic, asgn=false, cmp=false, comm=true),
            Self::Sub        => m!("-",    Arithmetic, asgn=false, cmp=false, comm=false),
            Self::Mul        => m!("*",    Arithmetic, asgn=false, cmp=false, comm=true),
            Self::Div        => m!("/",    Arithmetic, asgn=false, cmp=false, comm=false),
            Self::Rem        => m!("%",    Arithmetic, asgn=false, cmp=false, comm=false),
            Self::Pow        => m!("**",   Arithmetic, asgn=false, cmp=false, comm=false),

            // ===== Comparison =====
            Self::Eq         => m!("==",   Comparison, asgn=false, cmp=true,  comm=true),
            Self::Ne         => m!("!=",   Comparison, asgn=false, cmp=true,  comm=true),
            Self::Lt         => m!("<",    Comparison, asgn=false, cmp=true,  comm=false),
            Self::Le         => m!("<=",   Comparison, asgn=false, cmp=true,  comm=false),
            Self::Gt         => m!(">",    Comparison, asgn=false, cmp=true,  comm=false),
            Self::Ge         => m!(">=",   Comparison, asgn=false, cmp=true,  comm=false),

            // ===== Collection =====
            Self::In         => m!("in",   Collection, asgn=false, cmp=false, comm=false),
            Self::Concat     => m!("++",   Collection, asgn=false, cmp=false, comm=false),

            // ===== Logical =====
            // Iff is commutative — closes the legacy
            // `is_commutative()` undercount that broke SMT cache
            // canonicalisation of biconditional queries
            // (`verum_smt/src/verification_cache.rs:82`).
            Self::And        => m!("&&",   Logical,    asgn=false, cmp=false, comm=true),
            Self::Or         => m!("||",   Logical,    asgn=false, cmp=false, comm=true),
            Self::Imply      => m!("->",   Logical,    asgn=false, cmp=false, comm=false),
            Self::Iff        => m!("<->",  Logical,    asgn=false, cmp=false, comm=true),

            // ===== Bitwise =====
            Self::BitAnd     => m!("&",    Bitwise,    asgn=false, cmp=false, comm=true),
            Self::BitOr      => m!("|",    Bitwise,    asgn=false, cmp=false, comm=true),
            Self::BitXor     => m!("^",    Bitwise,    asgn=false, cmp=false, comm=true),
            Self::Shl        => m!("<<",   Bitwise,    asgn=false, cmp=false, comm=false),
            Self::Shr        => m!(">>",   Bitwise,    asgn=false, cmp=false, comm=false),

            // ===== Assignment =====
            Self::Assign       => m!("=",    Assignment, asgn=true,  cmp=false, comm=false),
            Self::AddAssign    => m!("+=",   Assignment, asgn=true,  cmp=false, comm=false),
            Self::SubAssign    => m!("-=",   Assignment, asgn=true,  cmp=false, comm=false),
            Self::MulAssign    => m!("*=",   Assignment, asgn=true,  cmp=false, comm=false),
            Self::DivAssign    => m!("/=",   Assignment, asgn=true,  cmp=false, comm=false),
            Self::RemAssign    => m!("%=",   Assignment, asgn=true,  cmp=false, comm=false),
            Self::BitAndAssign => m!("&=",   Assignment, asgn=true,  cmp=false, comm=false),
            Self::BitOrAssign  => m!("|=",   Assignment, asgn=true,  cmp=false, comm=false),
            Self::BitXorAssign => m!("^=",   Assignment, asgn=true,  cmp=false, comm=false),
            Self::ShlAssign    => m!("<<=",  Assignment, asgn=true,  cmp=false, comm=false),
            Self::ShrAssign    => m!(">>=",  Assignment, asgn=true,  cmp=false, comm=false),
        }
    }

    /// Surface-syntax string for this operator.
    #[inline]
    pub const fn as_str(&self) -> &'static str {
        self.meta().as_str
    }

    /// Functional band this operator belongs to.
    #[inline]
    pub const fn category(&self) -> BinOpCategory {
        self.meta().category
    }

    /// True for assignment operators (`=`, `+=`, etc.).
    #[inline]
    pub const fn is_assignment(&self) -> bool {
        self.meta().is_assignment
    }

    /// True for ordered/equality comparisons producing a `Bool`.
    #[inline]
    pub const fn is_comparison(&self) -> bool {
        self.meta().is_comparison
    }

    /// True for commutative operators (`a op b == b op a`).
    /// Includes `Iff` (closed legacy undercount).
    #[inline]
    pub const fn is_commutative(&self) -> bool {
        self.meta().is_commutative
    }
}

impl std::fmt::Display for BinOp {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.as_str())
    }
}

/// Unary operators.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub enum UnOp {
    /// Logical not: !x
    Not,
    /// Arithmetic negation: -x
    Neg,
    /// Bitwise not: ~x
    BitNot,
    /// Dereference: *x
    Deref,
    /// CBGR reference: &x (Tier 0 - managed, ~15ns overhead)
    Ref,
    /// CBGR mutable reference: &mut x
    RefMut,
    /// Checked reference: &checked x (Tier 1 - compiler-verified, 0ns overhead)
    RefChecked,
    /// Checked mutable reference: &checked mut x
    RefCheckedMut,
    /// Unsafe reference: &unsafe x (Tier 2 - manual proof, 0ns overhead)
    RefUnsafe,
    /// Unsafe mutable reference: &unsafe mut x
    RefUnsafeMut,
    /// Ownership reference: %x
    Own,
    /// Ownership mutable reference: %mut x
    OwnMut,
}

impl UnOp {
    pub fn as_str(&self) -> &'static str {
        match self {
            UnOp::Not => "!",
            UnOp::Neg => "-",
            UnOp::BitNot => "~",
            UnOp::Deref => "*",
            UnOp::Ref => "&",
            UnOp::RefMut => "&mut",
            UnOp::RefChecked => "&checked",
            UnOp::RefCheckedMut => "&checked mut",
            UnOp::RefUnsafe => "&unsafe",
            UnOp::RefUnsafeMut => "&unsafe mut",
            UnOp::Own => "%",
            UnOp::OwnMut => "%mut",
        }
    }
}

impl std::fmt::Display for UnOp {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.as_str())
    }
}

/// Array expression variants.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub enum ArrayExpr {
    /// List of elements: [a, b, c]
    List(List<Expr>),
    /// Repeated element: [x; n]
    Repeat {
        value: Heap<Expr>,
        count: Heap<Expr>,
    },
}

/// A clause in a comprehension (list or stream).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub struct ComprehensionClause {
    pub kind: ComprehensionClauseKind,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub enum ComprehensionClauseKind {
    /// For clause: for x in iter
    For { pattern: Pattern, iter: Expr },
    /// If clause: if condition
    If(Expr),
    /// Let clause: let x = expr
    Let {
        pattern: Pattern,
        ty: Maybe<Type>,
        value: Expr,
    },
}

/// Quantifier binding for forall/exists expressions.
///
/// Supports three forms of quantification:
/// 1. Type-based: `x: Int` - variable ranges over type
/// 2. Collection-based: `x in items` - variable ranges over collection elements
/// 3. Combined: `x: Int in 0..100` - explicit type with bounded domain
///
/// Optional guard condition filters the domain: `x in items where x > 0`
///
/// Mathematical correspondence:
/// - `forall x: T. P(x)` ≡ ∀x:T. P(x)
/// - `forall x in S. P(x)` ≡ ∀x∈S. P(x)
/// - `forall x in S where Q(x). P(x)` ≡ ∀x∈S. Q(x) → P(x)
///
/// Quantifier expression for dependent types and proofs.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub struct QuantifierBinding {
    /// The bound variable pattern
    pub pattern: Pattern,
    /// Optional explicit type annotation (`x: T`)
    /// If not provided with `in`, type is inferred from domain's element type
    pub ty: Maybe<Type>,
    /// Optional domain expression (`x in collection`)
    /// For bounded quantification over collections, ranges, etc.
    pub domain: Maybe<Expr>,
    /// Optional guard condition (`where cond`)
    /// Filters the domain: only elements satisfying the guard are quantified
    pub guard: Maybe<Expr>,
    /// Source span
    pub span: Span,
}

impl QuantifierBinding {
    /// Create a type-based quantifier binding: `x: T`
    pub fn typed(pattern: Pattern, ty: Type, span: Span) -> Self {
        Self {
            pattern,
            ty: Some(ty),
            domain: None,
            guard: None,
            span,
        }
    }

    /// Create a domain-based quantifier binding: `x in items`
    pub fn in_domain(pattern: Pattern, domain: Expr, span: Span) -> Self {
        Self {
            pattern,
            ty: None,
            domain: Some(domain),
            guard: None,
            span,
        }
    }

    /// Create a combined quantifier binding: `x: T in items where cond`
    pub fn full(
        pattern: Pattern,
        ty: Maybe<Type>,
        domain: Maybe<Expr>,
        guard: Maybe<Expr>,
        span: Span,
    ) -> Self {
        Self {
            pattern,
            ty,
            domain,
            guard,
            span,
        }
    }

    /// Returns true if this binding has a domain (bounded quantification)
    pub fn is_bounded(&self) -> bool {
        self.domain.is_some()
    }

    /// Returns true if this binding has a guard condition
    pub fn has_guard(&self) -> bool {
        self.guard.is_some()
    }
}

/// Field initialization in record expressions.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub struct FieldInit {
    /// Optional conditional compilation attributes (e.g., @cfg(feature = "async"))
    pub attributes: List<Attribute>,
    pub name: Ident,
    /// Optional value (None means shorthand: { x } = { x: x })
    pub value: Maybe<Expr>,
    pub span: Span,
}

impl FieldInit {
    pub fn new(name: Ident, value: Maybe<Expr>, span: Span) -> Self {
        Self {
            attributes: List::new(),
            name,
            value,
            span,
        }
    }

    pub fn with_attributes(
        attributes: List<Attribute>,
        name: Ident,
        value: Maybe<Expr>,
        span: Span,
    ) -> Self {
        Self {
            attributes,
            name,
            value,
            span,
        }
    }

    pub fn shorthand(name: Ident) -> Self {
        let span = name.span;
        Self {
            attributes: List::new(),
            name,
            value: Maybe::None,
            span,
        }
    }
}

impl Spanned for FieldInit {
    fn span(&self) -> Span {
        self.span
    }
}

/// Stream literal expression for lazy stream construction.
/// Lazy stream comprehension expression for deferred evaluation.
///
/// Creates lazy streams from either:
/// - Elements with optional infinite cycle marker (...)
/// - Range expressions for lazy ranges
///
/// Examples:
/// - `stream[1, 2, 3, ...]` -> cycles [1, 2, 3] infinitely
/// - `stream[0, 1, 2, ...]` -> count_from(0) if arithmetic sequence detected
/// - `stream[0..100]` -> lazy range [0, 100)
/// - `stream[0..]` -> infinite range from 0
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub struct StreamLiteralExpr {
    /// The kind of stream literal
    pub kind: StreamLiteralKind,
    /// Source span
    pub span: Span,
}

/// Kind of stream literal expression
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub enum StreamLiteralKind {
    /// Element list with optional infinite cycle: stream[1, 2, 3, ...]
    Elements {
        /// The elements in the stream
        elements: List<Expr>,
        /// Whether the stream cycles infinitely (has ...)
        cycles: bool,
    },
    /// Range-based stream: stream[0..100] or stream[0..]
    Range {
        /// Start of range
        start: Heap<Expr>,
        /// End of range (None for infinite: stream[0..])
        end: Maybe<Heap<Expr>>,
        /// Whether range is inclusive (..=)
        inclusive: bool,
    },
}

impl StreamLiteralExpr {
    /// Create an element-based stream literal
    pub fn elements(elements: List<Expr>, cycles: bool, span: Span) -> Self {
        Self {
            kind: StreamLiteralKind::Elements { elements, cycles },
            span,
        }
    }

    /// Create a range-based stream literal
    pub fn range(start: Expr, end: Maybe<Expr>, inclusive: bool, span: Span) -> Self {
        Self {
            kind: StreamLiteralKind::Range {
                start: Heap::new(start),
                end: end.map(Heap::new),
                inclusive,
            },
            span,
        }
    }
}

impl Spanned for StreamLiteralExpr {
    fn span(&self) -> Span {
        self.span
    }
}

/// A single arm in a select expression.
///
/// Represents either a future arm (`pattern = future.await [if guard] => body`)
/// or a default arm (`else => body`).
///
/// Select expression for multiplexing over channels or async operations.
/// Grammar: grammar/verum.ebnf v2.9 - select_arm
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub struct SelectArm {
    /// Optional attributes on this arm (e.g., `@cold`, `@likely`)
    /// Select expression for multiplexing over channels or async operations. - Attributes on select arms
    pub attributes: List<crate::attr::Attribute>,
    /// The pattern to bind the future result (None for else/default arm)
    /// Supports full pattern matching: `Ok(data)`, `Message.Command { cmd, args }`, etc.
    pub pattern: Maybe<Pattern>,
    /// The future expression to await (None for else/default arm)
    pub future: Maybe<Heap<Expr>>,
    /// The body expression to execute when this arm is selected
    pub body: Heap<Expr>,
    /// Optional guard condition: `if condition`
    pub guard: Maybe<Heap<Expr>>,
    /// Source span
    pub span: Span,
}

impl SelectArm {
    /// Create a new future arm: `pattern = future.await [if guard] => body`
    ///
    /// # Arguments
    /// * `attributes` - Optional attributes on the arm (e.g., `@cold`, `@likely`)
    /// * `pattern` - Pattern to bind the awaited value
    /// * `future` - Future expression to await
    /// * `body` - Body expression executed when this arm is selected
    /// * `guard` - Optional guard condition
    /// * `span` - Source span
    pub fn new(
        attributes: List<crate::attr::Attribute>,
        pattern: Maybe<Pattern>,
        future: Maybe<Heap<Expr>>,
        body: Heap<Expr>,
        guard: Maybe<Heap<Expr>>,
        span: Span,
    ) -> Self {
        Self {
            attributes,
            pattern,
            future,
            body,
            guard,
            span,
        }
    }

    /// Create an else/default arm: `else => body`
    ///
    /// The else arm has no attributes, pattern, future, or guard.
    pub fn else_arm(body: Heap<Expr>, span: Span) -> Self {
        Self {
            attributes: List::new(),
            pattern: Maybe::None,
            future: Maybe::None,
            body,
            guard: Maybe::None,
            span,
        }
    }

    /// Create an else arm with attributes: `@attr else => body`
    ///
    /// Allows attributes on else arms for optimization hints.
    pub fn else_arm_with_attrs(
        attributes: List<crate::attr::Attribute>,
        body: Heap<Expr>,
        span: Span,
    ) -> Self {
        Self {
            attributes,
            pattern: Maybe::None,
            future: Maybe::None,
            body,
            guard: Maybe::None,
            span,
        }
    }

    /// Check if this is an else/default arm
    pub fn is_else(&self) -> bool {
        self.pattern.is_none() && self.future.is_none()
    }

    /// Check if this is a default arm (alias for is_else for backward compat)
    pub fn is_default(&self) -> bool {
        self.is_else()
    }
}

impl Spanned for SelectArm {
    fn span(&self) -> Span {
        self.span
    }
}

// ============================================================================
// Nursery Expression Types (Structured Concurrency)
// ============================================================================

/// Options for nursery expression configuration.
///
/// Nursery block for structured concurrency with bounded task lifetimes.
/// Grammar: grammar/verum.ebnf Section 2.12.3 - nursery_options
///
/// # Example
/// ```verum
/// nursery(timeout: 5.seconds, on_error: cancel_all, max_tasks: 10) {
///  // ...
/// }
/// ```
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub struct NurseryOptions {
    /// Optional timeout duration expression
    pub timeout: Maybe<Heap<Expr>>,
    /// Error handling behavior
    pub on_error: NurseryErrorBehavior,
    /// Maximum concurrent tasks (None = unlimited)
    pub max_tasks: Maybe<Heap<Expr>>,
    /// Source span of options
    pub span: Maybe<Span>,
}

impl Default for NurseryOptions {
    fn default() -> Self {
        Self {
            timeout: Maybe::None,
            on_error: NurseryErrorBehavior::CancelAll,
            max_tasks: Maybe::None,
            span: Maybe::None,
        }
    }
}

impl NurseryOptions {
    /// Create empty options (no timeout, cancel_all on error)
    pub fn new() -> Self {
        Self::default()
    }

    /// Create options with timeout
    pub fn with_timeout(timeout: Heap<Expr>, span: Span) -> Self {
        Self {
            timeout: Maybe::Some(timeout),
            on_error: NurseryErrorBehavior::CancelAll,
            max_tasks: Maybe::None,
            span: Maybe::Some(span),
        }
    }

    /// Set error behavior
    pub fn set_on_error(mut self, behavior: NurseryErrorBehavior) -> Self {
        self.on_error = behavior;
        self
    }

    /// Set max tasks
    pub fn set_max_tasks(mut self, max: Heap<Expr>) -> Self {
        self.max_tasks = Maybe::Some(max);
        self
    }

    /// Check if options are empty (all defaults)
    pub fn is_empty(&self) -> bool {
        self.timeout.is_none()
            && self.on_error == NurseryErrorBehavior::CancelAll
            && self.max_tasks.is_none()
    }
}

/// Error handling behavior for nursery.
///
/// Determines what happens when a task within the nursery fails.
///
/// Nursery block for structured concurrency with bounded task lifetimes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize, Default, verum_ast_derive::DefinitionNode)]
pub enum NurseryErrorBehavior {
    /// Cancel all remaining tasks immediately when one fails (default)
    #[default]
    CancelAll,
    /// Wait for all tasks to complete even if some fail
    WaitAll,
    /// Fail fast - propagate error immediately without waiting
    FailFast,
}

/// A block of statements with an optional trailing expression.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub struct Block {
    pub stmts: List<Stmt>,
    pub expr: Maybe<Heap<Expr>>,
    pub span: Span,
}

impl Block {
    pub fn new(stmts: List<Stmt>, expr: Maybe<Heap<Expr>>, span: Span) -> Self {
        Self { stmts, expr, span }
    }

    pub fn empty(span: Span) -> Self {
        Self {
            stmts: List::new(),
            expr: Maybe::None,
            span,
        }
    }
}

impl Spanned for Block {
    fn span(&self) -> Span {
        self.span
    }
}

/// If condition (expression or let-chain).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub struct IfCondition {
    pub conditions: SmallVec<[ConditionKind; 2]>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub enum ConditionKind {
    /// Boolean expression
    Expr(Expr),
    /// Let pattern: let pattern = expr
    Let { pattern: Pattern, value: Expr },
}

/// Closure parameter.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub struct ClosureParam {
    pub pattern: Pattern,
    pub ty: Maybe<Type>,
    pub span: Span,
}

impl ClosureParam {
    pub fn new(pattern: Pattern, ty: Maybe<Type>, span: Span) -> Self {
        Self { pattern, ty, span }
    }
}

impl Spanned for ClosureParam {
    fn span(&self) -> Span {
        self.span
    }
}

/// Body of a recover block - either match arms or closure syntax.
///
/// The recover block can use two syntaxes:
/// 1. Match arms: `recover { pattern => expr, ... }`
/// 2. Closure: `recover |e| expr` or `recover |e: ErrorType| { ... }`
///
/// try/recover/finally structured error handling with pattern matching on error types.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub enum RecoverBody {
    /// Match arms syntax: `recover { SomeError(msg) => handle(msg), _ => default() }`
    MatchArms { arms: List<MatchArm>, span: Span },
    /// Closure syntax: `recover |e| handle_error(e)`
    Closure {
        // A recovery parameter owns both a pattern and an optional type.
        // Keep that cold payload out of every expression's inline layout.
        param: Heap<RecoverClosureParam>,
        body: Heap<Expr>,
        span: Span,
    },
}

impl Spanned for RecoverBody {
    fn span(&self) -> Span {
        match self {
            RecoverBody::MatchArms { span, .. } => *span,
            RecoverBody::Closure { span, .. } => *span,
        }
    }
}

/// Parameter for recover closure syntax: `|e|` or `|e: ErrorType|`
///
/// Similar to `ClosureParam` but specific to recover closures.
/// The pattern can be a simple identifier or a more complex destructuring pattern.
///
/// try/recover/finally structured error handling with pattern matching on error types.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub struct RecoverClosureParam {
    /// The pattern to bind the error value
    pub pattern: Pattern,
    /// Optional type annotation for the error
    pub ty: Maybe<Type>,
    /// Source span
    pub span: Span,
}

impl RecoverClosureParam {
    pub fn new(pattern: Pattern, ty: Maybe<Type>, span: Span) -> Self {
        Self { pattern, ty, span }
    }
}

impl Spanned for RecoverClosureParam {
    fn span(&self) -> Span {
        self.span
    }
}

/// Reference kind for CBGR tier selection
///
/// CBGR (Capability-Based Generational References) expression for memory safety.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default, verum_ast_derive::DefinitionNode)]
pub enum ReferenceKind {
    /// &T - CBGR-managed with full checks (~15ns)
    #[default]
    Managed,
    /// &checked T - Compiler-proven safe (0ns)
    Checked,
    /// &unsafe T - Manual safety proof required (0ns)
    Unsafe,
}

/// Typechecker-resolved dispatch target for a `MethodCall`
/// expression.
///
/// Populated by `verum_types::infer::infer_method_call` when the
/// dispatch unambiguously resolves to a single global symbol; read
/// by `verum_vbc::codegen::expressions::compile_method_call` as a
/// fast path before its legacy 7-step name-resolution cascade.
///
/// SOURCE OF TRUTH discipline: the typechecker knows which
/// `function_id` corresponds to `Foo.bar(...)` because it already
/// performed the full lookup during inference.  Without this
/// sidecar, the codegen re-derived the same answer through
/// `lookup_function(format!("{}.{}", type, method))` plus six
/// fallback paths — duplicating the typechecker's work and (when
/// the cascade missed) silently producing nonsense bytecode.
/// Persisting the resolution onto the AST closes that gap.
///
/// `qualified_name` is the canonical key both typechecker and codegen
/// agree on — typically `"Type.method"` for inherent methods and
/// `"module.path.fn"` for free functions.  The codegen's
/// `lookup_function(name)` returns the same `FunctionInfo` regardless
/// of which side resolved the name first; using a string-typed
/// canonical key avoids embedding the codegen's `FunctionId` space
/// into the AST (verum_ast must not depend on verum_vbc).
#[derive(Debug, Clone, PartialEq, Eq, Hash, verum_ast_derive::DefinitionNode)]
pub enum ResolvedCallTarget {
    /// Checked element-wise arithmetic on language tensors. A source record
    /// named Tensor or an overloaded scalar operator cannot select this path.
    TensorBinary,
    /// The checker selected declaration-owned value copying after ordinary
    /// method resolution found no implementation. Lowering must retain the
    /// receiver's complete type witness and use the typed copy operation.
    ValueCopy,
    /// Direct call to a registered global function — both inherent
    /// methods (`Duration.nanos`) and free functions reachable via
    /// method-syntax dispatch.  `qualified_name` is the canonical
    /// `"Type.method"` form codegen looks up via `lookup_function`.
    StaticCall {
        qualified_name: Text,
        /// The declaration selected in the accepted source, when the receiver
        /// has a concrete inherent implementation. The owner scopes its byte range.
        source_method: Option<(Text, Span)>,
        /// True when the call-site's syntactic receiver is a TYPE-LEVEL
        /// prefix (protocol or type name) rather than a runtime value —
        /// `Default.default()` stamped as `Int.default`.  Codegen must
        /// not treat such a receiver as a builtin VALUE (the
        /// builtin-collection redirect) nor compile it as a `self`
        /// argument.  Instance-method stamps (`xs.len()` → `List.len`)
        /// carry `false`.
        type_prefix_receiver: bool,
        /// True when the typechecker PINNED this exact target after a
        /// non-trivial selection (protocol-static implementor discharge,
        /// parameterized-protocol overload selection by expected
        /// return).  A pinned target must be honoured verbatim: the
        /// builtin-collection redirect (which re-enters the by-name
        /// cascade "for canonical runtime layout") would discard the
        /// selection and dispatch an arbitrary same-name body.  Legacy
        /// `<Builtin>.<method>` convenience stamps carry `false` and
        /// keep the redirect.
        resolver_pinned: bool,
    },
    /// Variant constructor: `Maybe.Some(x)`, `Result.Ok(y)`,
    /// `Ordering.Less`, …  Codegen emits `MakeVariant{Typed}` rather
    /// than `Call` for these so the heap object carries the correct
    /// tag + parent type id.
    VariantCtor {
        tag: u32,
        /// Parent type's canonical name — used by the typed-emit path
        /// to look up the parent's `TypeId` via `type_name_to_id`.
        /// `None` when the typechecker couldn't recover the parent
        /// (cross-module imports without full type metadata); codegen
        /// falls back to the legacy untyped `MakeVariant` form.
        parent_type_name: Option<Text>,
    },
}

/// Macro invocation arguments with delimiter type.
///
/// Represents the token tree arguments to a macro invocation,
/// along with the delimiter used (parentheses, brackets, or braces).
///
/// Spec: grammar/verum.ebnf - meta_call_args production
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub struct MacroArgs {
    /// The delimiter type used for the arguments
    pub delimiter: MacroDelimiter,
    /// The raw token tree content (unparsed)
    pub tokens: Text,
    /// Span covering the entire argument list including delimiters
    pub span: Span,
}

impl MacroArgs {
    pub fn new(delimiter: MacroDelimiter, tokens: Text, span: Span) -> Self {
        Self {
            delimiter,
            tokens,
            span,
        }
    }
}

impl Spanned for MacroArgs {
    fn span(&self) -> Span {
        self.span
    }
}

/// Delimiter type for macro arguments.
///
/// Spec: grammar/verum.ebnf - meta_call_args production
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub enum MacroDelimiter {
    /// Parentheses: macro!(...)
    Paren,
    /// Square brackets: macro![...]
    Bracket,
    /// Curly braces: macro!{...}
    Brace,
}

/// A single element in a token tree.
///
/// Token trees are the fundamental structure for macro arguments in Verum.
/// They preserve the structure of the source code while allowing macros
/// to process tokens at a lower level than the parsed AST.
///
/// Spec: grammar/verum.ebnf - token_tree production
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub enum TokenTree {
    /// A single token (identifier, literal, operator, etc.)
    Token(TokenTreeToken),
    /// A delimited group of tokens: (...), [...], or {...}
    Group {
        delimiter: MacroDelimiter,
        tokens: List<TokenTree>,
        span: Span,
    },
}

impl TokenTree {
    /// Get the span of this token tree
    pub fn span(&self) -> Span {
        match self {
            TokenTree::Token(tok) => tok.span,
            TokenTree::Group { span, .. } => *span,
        }
    }

    /// Check if this is a single token
    pub fn is_token(&self) -> bool {
        matches!(self, TokenTree::Token(_))
    }

    /// Check if this is a grouped token tree
    pub fn is_group(&self) -> bool {
        matches!(self, TokenTree::Group { .. })
    }

    /// Get the delimiter if this is a group
    pub fn delimiter(&self) -> Option<MacroDelimiter> {
        match self {
            TokenTree::Group { delimiter, .. } => Some(*delimiter),
            _ => None,
        }
    }

    /// Convert token tree to a string representation (for backward compatibility)
    pub fn to_text(&self) -> Text {
        match self {
            TokenTree::Token(tok) => tok.text.clone(),
            TokenTree::Group {
                delimiter, tokens, ..
            } => {
                let (open, close) = match delimiter {
                    MacroDelimiter::Paren => ("(", ")"),
                    MacroDelimiter::Bracket => ("[", "]"),
                    MacroDelimiter::Brace => ("{", "}"),
                };
                let inner: Vec<String> = tokens.iter().map(|t| t.to_text().to_string()).collect();
                Text::from(format!("{}{}{}", open, inner.join(" "), close))
            }
        }
    }
}

/// A single token within a token tree.
///
/// This is a simplified representation of tokens that preserves
/// the essential information needed for macro processing.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub struct TokenTreeToken {
    /// The kind of token (identifier, literal, punctuation)
    pub kind: TokenTreeKind,
    /// The textual representation of the token
    pub text: Text,
    /// Source span
    pub span: Span,
}

impl TokenTreeToken {
    pub fn new(kind: TokenTreeKind, text: Text, span: Span) -> Self {
        Self { kind, text, span }
    }
}

/// The kind of token in a token tree.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub enum TokenTreeKind {
    /// An identifier (variable name, keyword, etc.)
    Ident,
    /// An integer literal
    IntLiteral,
    /// A floating-point literal
    FloatLiteral,
    /// A string literal
    StringLiteral,
    /// A character literal
    CharLiteral,
    /// A boolean literal (true/false)
    BoolLiteral,
    /// Punctuation or operator
    Punct,
    /// A keyword
    Keyword,
    /// End of token stream marker
    Eof,
}

/// Extended macro arguments with full token tree support.
///
/// This structure holds both the raw text and the parsed token tree,
/// allowing macros to work with either representation.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize, verum_ast_derive::DefinitionNode)]
pub struct MacroArgsExt {
    /// The delimiter type used for the arguments
    pub delimiter: MacroDelimiter,
    /// The raw token content as text (for simple macros)
    pub raw_tokens: Text,
    /// The parsed token tree (for advanced macro processing)
    pub token_tree: List<TokenTree>,
    /// Span covering the entire argument list including delimiters
    pub span: Span,
}

impl MacroArgsExt {
    pub fn new(
        delimiter: MacroDelimiter,
        raw_tokens: Text,
        token_tree: List<TokenTree>,
        span: Span,
    ) -> Self {
        Self {
            delimiter,
            raw_tokens,
            token_tree,
            span,
        }
    }

    /// Convert to legacy MacroArgs for backward compatibility
    pub fn to_legacy(&self) -> MacroArgs {
        MacroArgs::new(self.delimiter, self.raw_tokens.clone(), self.span)
    }

    /// Create from legacy MacroArgs (token tree will be empty)
    pub fn from_legacy(args: MacroArgs) -> Self {
        Self {
            delimiter: args.delimiter,
            raw_tokens: args.tokens,
            token_tree: List::new(),
            span: args.span,
        }
    }
}

impl Spanned for MacroArgsExt {
    fn span(&self) -> Span {
        self.span
    }
}

// Forward declaration - actual Stmt is in stmt.rs
pub use crate::stmt::Stmt;

// =========================================================================
// BinOp meta() drift-pin tests
// =========================================================================

#[cfg(test)]
mod binop_meta_drift_pins {
    use super::*;

    /// Total reachable-variant count.  Bumping this assertion is
    /// the explicit signal that a new BinOp has landed and the
    /// corresponding `meta()` arm + `ALL` entry are in place.
    #[test]
    fn binop_count_pinned_at_thirty_four() {
        assert_eq!(BinOp::ALL.len(), 34,
            "BinOp variant count drift: expected 34 (6 arith + 6 cmp + 2 coll + 4 logic + 5 bit + 11 assign)");
    }

    /// `is_assignment` ⇔ `category == Assignment`.  Pins the
    /// band-membership equivalence so renaming an op or moving it
    /// between bands surfaces here.
    #[test]
    fn binop_is_assignment_iff_assignment_band() {
        for &op in BinOp::ALL {
            let in_band = op.category() == BinOpCategory::Assignment;
            assert_eq!(op.is_assignment(), in_band,
                "{:?}: is_assignment={} but Assignment band membership={}",
                op, op.is_assignment(), in_band);
        }
    }

    /// `is_comparison` ⇔ `category == Comparison`.
    #[test]
    fn binop_is_comparison_iff_comparison_band() {
        for &op in BinOp::ALL {
            let in_band = op.category() == BinOpCategory::Comparison;
            assert_eq!(op.is_comparison(), in_band,
                "{:?}: is_comparison={} but Comparison band membership={}",
                op, op.is_comparison(), in_band);
        }
    }

    /// `is_assignment` and `is_comparison` are disjoint.
    #[test]
    fn binop_is_assignment_xor_is_comparison() {
        for &op in BinOp::ALL {
            assert!(!(op.is_assignment() && op.is_comparison()),
                "{:?}: tagged both is_assignment and is_comparison", op);
        }
    }

    /// Pin the canonical 10-variant commutative set.  Was 9 in
    /// the legacy `is_commutative()` table — `Iff` was missed.
    /// The SMT verification cache canonicalisation depended on
    /// this predicate; the legacy gap meant `a <-> b` and
    /// `b <-> a` produced distinct cache keys.
    #[test]
    fn binop_is_commutative_set_pinned() {
        let commutative = [
            // Arithmetic
            BinOp::Add, BinOp::Mul,
            // Comparison
            BinOp::Eq, BinOp::Ne,
            // Logical (Iff closed legacy gap)
            BinOp::And, BinOp::Or, BinOp::Iff,
            // Bitwise
            BinOp::BitAnd, BinOp::BitOr, BinOp::BitXor,
        ];
        for op in &commutative {
            assert!(op.is_commutative(),
                "{:?} should be commutative (a {} b == b {} a)",
                op, op.as_str(), op.as_str());
        }
        let mut count = 0;
        for &op in BinOp::ALL {
            if op.is_commutative() { count += 1; }
        }
        assert_eq!(count, commutative.len(),
            "is_commutative count drift: expected {} (was 9 pre-fix; Iff closed)",
            commutative.len());
        // Named regression assertion for the closed gap:
        assert!(BinOp::Iff.is_commutative(),
            "Iff is commutative under classical logic (a <-> b ≡ b <-> a)");
    }

    /// Negative pins on commutativity — non-commutative ops stay
    /// non-commutative.  Catches any future overgeneralisation.
    #[test]
    fn binop_known_non_commutative_stays_non_commutative() {
        let non_commutative = [
            BinOp::Sub, BinOp::Div, BinOp::Rem, BinOp::Pow,
            BinOp::Lt, BinOp::Le, BinOp::Gt, BinOp::Ge,
            BinOp::Imply,  // a -> b ≢ b -> a
            BinOp::Shl, BinOp::Shr,
            BinOp::In, BinOp::Concat,
            BinOp::Assign,
        ];
        for op in &non_commutative {
            assert!(!op.is_commutative(),
                "{:?} should NOT be commutative", op);
        }
    }

    /// Pin the canonical 11-variant assignment set.  Adding a
    /// new compound assignment requires bumping this count.
    #[test]
    fn binop_assignment_count_pinned_at_eleven() {
        let mut count = 0;
        for &op in BinOp::ALL {
            if op.is_assignment() { count += 1; }
        }
        assert_eq!(count, 11,
            "assignment count drift: expected 11 (= + 10 *Assign)");
    }

    /// Every variant has a non-empty surface-syntax string.
    /// Catches drift if a new operator is added with `as_str ==
    /// ""` accidentally.
    #[test]
    fn binop_as_str_non_empty_and_unique() {
        let mut seen: Vec<&'static str> = Vec::with_capacity(BinOp::ALL.len());
        for &op in BinOp::ALL {
            let s = op.as_str();
            assert!(!s.is_empty(), "{:?}: empty as_str", op);
            assert!(!seen.contains(&s),
                "duplicate as_str {:?} on variant {:?}", s, op);
            seen.push(s);
        }
        assert_eq!(seen.len(), 34);
    }
}

// =========================================================================
// Capability meta() drift-pin tests
// =========================================================================

#[cfg(test)]
mod type_property_drift_pins {
    use super::*;

    /// T0216 — the drift gate.
    ///
    /// `TypeProperty` is the single authority for which built-in type
    /// properties exist. Five surfaces consume it — the typechecker
    /// (`type_property_result_type`), VBC codegen (`compile_type_property`),
    /// the meta evaluator, MIR lowering, and the parser's classification —
    /// and each does so with a match that has NO wildcard arm, so adding a
    /// variant fails their compilation rather than silently taking a
    /// default. That is the real gate; these tests hold the parts the
    /// compiler cannot check.
    ///
    /// History: `is_signed` was a type property that was NOT in this enum.
    /// Because of that it could only travel the field-access route, where
    /// the checker and codegen each kept a private string list for it —
    /// two definitions that merely happened to agree. `id` was in the enum
    /// but absent from codegen's string list. Both are gone now: every
    /// property is named here exactly once.
    #[test]
    fn all_lists_every_variant_exactly_once() {
        // If a variant is added without extending ALL, `as_str` below
        // still compiles, so ALL is the piece needing an explicit check.
        // Comparing against the round-trip of every name keeps the two in
        // step without hardcoding a count that reads as a target.
        let names: Vec<&str> = TypeProperty::ALL.iter().map(|p| p.as_str()).collect();

        let mut sorted = names.clone();
        sorted.sort_unstable();
        sorted.dedup();
        assert_eq!(
            sorted.len(),
            names.len(),
            "TypeProperty::ALL lists a property twice: {names:?}"
        );

        for name in &names {
            assert_eq!(
                TypeProperty::from_str(name).map(|p| p.as_str()),
                Some(*name),
                "`{name}` does not round-trip through from_str/as_str"
            );
        }
    }

    /// Every name `from_str` accepts must be one `ALL` lists. Without this,
    /// `from_str` could accept a spelling that no consumer handles — which
    /// is precisely how a property becomes reachable from source while
    /// being invisible to the surfaces that must implement it.
    #[test]
    fn from_str_accepts_nothing_outside_all() {
        let known: Vec<&str> = TypeProperty::ALL.iter().map(|p| p.as_str()).collect();

        // Names that are NOT properties must be rejected, or a user field
        // called e.g. `signed` would be hijacked into a type property.
        for name in [
            "signed", "unsigned", "is_float", "sizeof", "align", "Size", "", "is_signedx",
        ] {
            assert!(
                TypeProperty::from_str(name).is_none(),
                "`{name}` is not a type property but from_str accepted it"
            );
        }

        for p in TypeProperty::ALL {
            assert!(
                known.contains(&p.as_str()),
                "{p:?} is reachable but missing from ALL"
            );
        }
    }

    /// `is_builtin_property_name` is the one membership test; it must agree
    /// with `from_str` rather than carry a second list.
    #[test]
    fn membership_test_agrees_with_from_str() {
        for p in TypeProperty::ALL {
            assert!(TypeProperty::is_builtin_property_name(p.as_str()));
        }
        assert!(!TypeProperty::is_builtin_property_name("definitely_not_a_property"));
    }
}

#[cfg(test)]
mod capability_meta_drift_pins {
    use super::*;

    /// Total standard-variant count + name partition pin.  Custom
    /// is open-ended so it lives outside ALL_STANDARD; standard
    /// variants are exactly the 14 capabilities visible in the
    /// AST surface.
    #[test]
    fn capability_count_pinned_at_fourteen_standard() {
        assert_eq!(
            Capability::ALL_STANDARD.len(),
            14,
            "Capability standard-variant count drift",
        );
    }

    /// Names round-trip through `as_str` ↔ `from_str` for every
    /// standard variant.  Names are PascalCase + unique.
    #[test]
    fn capability_names_round_trip_pin() {
        let mut seen = std::collections::HashSet::new();
        for cap in Capability::ALL_STANDARD {
            let s = cap.as_str();
            assert!(
                s.chars().next().is_some_and(|c| c.is_ascii_uppercase()),
                "{:?}: name is not PascalCase: {}",
                cap,
                s
            );
            assert!(seen.insert(s), "{:?}: duplicate name {}", cap, s);

            // Round-trip through from_str → standard variant.
            let parsed = Capability::from_str(s);
            assert!(
                matches!(&parsed, verum_common::Maybe::Some(c) if c == cap),
                "{:?}: from_str(\"{}\") did not round-trip",
                cap,
                s,
            );
        }
        assert_eq!(seen.len(), 14);
    }

    /// Aliases are lowercase + non-empty + unique across the
    /// whole table.  Pre-collapse the alias table lived as a
    /// 14-arm match in `MethodCapabilityMapper::
    /// capability_from_name`; this pin ensures the new
    /// data-driven table maintains the per-alias uniqueness
    /// invariant the old match silently encoded.
    #[test]
    fn meta_pin_capability_aliases_lowercase_and_unique() {
        let mut all_aliases: std::collections::HashMap<&str, Capability> =
            std::collections::HashMap::new();
        for cap in Capability::ALL_STANDARD {
            let m = cap.meta().expect("standard variant has meta");
            assert!(
                !m.aliases.is_empty(),
                "{:?}: has no aliases",
                cap
            );
            for alias in m.aliases {
                assert!(
                    alias.chars().all(|c| c.is_ascii_lowercase()),
                    "{:?}: alias {:?} is not lowercase",
                    cap,
                    alias,
                );
                let prior = all_aliases.insert(alias, cap.clone());
                assert!(
                    prior.is_none(),
                    "{:?}: alias {:?} also bound to {:?}",
                    cap,
                    alias,
                    prior.unwrap(),
                );
            }
        }
    }

    /// `from_alias` finds every alias.  Custom names go through
    /// the None branch so callers can decide their own fallback.
    #[test]
    fn from_alias_round_trips_every_alias() {
        for cap in Capability::ALL_STANDARD {
            let m = cap.meta().expect("standard variant has meta");
            for alias in m.aliases {
                assert_eq!(
                    Capability::from_alias(alias),
                    Some(cap.clone()),
                    "alias {:?} should resolve to {:?}",
                    alias,
                    cap,
                );
                // Case-insensitive: uppercase form works too.
                assert_eq!(
                    Capability::from_alias(&alias.to_ascii_uppercase()),
                    Some(cap.clone()),
                    "alias {:?} (uppercased) should resolve",
                    alias,
                );
            }
        }
        assert_eq!(Capability::from_alias("not_a_real_capability"), None);
    }

    /// Family-classifier partitions — pinned so adding a new
    /// variant flipping the wrong flag fails here rather than as
    /// silent telemetry-classification drift downstream.
    #[test]
    fn meta_pin_capability_family_partitions() {
        let collect = |pred: fn(&CapabilityMeta) -> bool| -> Vec<Capability> {
            Capability::ALL_STANDARD
                .iter()
                .filter(|c| pred(&c.meta().expect("standard")))
                .cloned()
                .collect()
        };

        // Data-access family: Read/Write/ReadWrite/Query/Execute.
        assert_eq!(
            collect(|m| m.is_data_access),
            vec![
                Capability::ReadOnly,
                Capability::WriteOnly,
                Capability::ReadWrite,
                Capability::Query,
                Capability::Execute,
            ],
        );

        // Privileged: Admin singleton.
        assert_eq!(
            collect(|m| m.is_privileged),
            vec![Capability::Admin],
        );

        // External-IO: Network + FileSystem.
        assert_eq!(
            collect(|m| m.is_external_io),
            vec![Capability::Network, Capability::FileSystem],
        );

        // Observability: Logging + Metrics.
        assert_eq!(
            collect(|m| m.is_observability),
            vec![Capability::Logging, Capability::Metrics],
        );

        // Infrastructure: Transaction + Config + Cache + Auth.
        assert_eq!(
            collect(|m| m.is_infrastructure),
            vec![
                Capability::Transaction,
                Capability::Config,
                Capability::Cache,
                Capability::Auth,
            ],
        );

        // Cross-cutting: every standard variant flips exactly
        // one family flag (the five families perfectly partition
        // the 14 standard variants).
        for cap in Capability::ALL_STANDARD {
            let m = cap.meta().expect("standard variant has meta");
            let count = (m.is_data_access as u32)
                + (m.is_privileged as u32)
                + (m.is_external_io as u32)
                + (m.is_observability as u32)
                + (m.is_infrastructure as u32);
            assert_eq!(
                count, 1,
                "{:?}: must flip exactly one family flag (got {})",
                cap, count
            );
        }
    }

    /// Custom variants do not have a static meta — the open
    /// payload-bearing escape hatch.  `is_standard` reports
    /// false; meta returns None.
    #[test]
    fn custom_variant_has_no_meta() {
        let custom = Capability::Custom("custom_op".to_string().into());
        assert!(!custom.is_standard());
        assert!(custom.meta().is_none());
        // as_str returns the payload string unchanged.
        assert_eq!(custom.as_str(), "custom_op");
        // from_alias does not match Custom strings.
        assert_eq!(Capability::from_alias("custom_op"), None);
    }
}
