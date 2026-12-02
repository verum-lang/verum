//! VBC codegen error types.
//!
//! This module defines errors that can occur during AST-to-VBC compilation.

use std::fmt;
use verum_ast::Span;

/// Result type for codegen operations.
pub type CodegenResult<T> = Result<T, CodegenError>;

/// Errors that can occur during VBC code generation.
#[derive(Debug, Clone)]
pub struct CodegenError {
    /// The kind of error.
    pub kind: CodegenErrorKind,
    /// Optional source location.
    pub span: Option<Span>,
    /// Optional additional context.
    pub context: Option<String>,
}

impl From<crate::source_declaration_integrity::SourceDeclarationDiagnostic> for CodegenError {
    fn from(diagnostic: crate::source_declaration_integrity::SourceDeclarationDiagnostic) -> Self {
        Self {
            kind: CodegenErrorKind::InvalidSourceSignature(diagnostic.message.into_string()),
            span: diagnostic.span,
            context: None,
        }
    }
}

/// Categories of codegen errors.
#[derive(Debug, Clone)]
pub enum CodegenErrorKind {
    // === Expression Errors ===
    /// Unsupported expression type.
    UnsupportedExpr(String),

    /// Invalid literal value.
    InvalidLiteral(String),

    /// Invalid binary operation.
    InvalidBinaryOp(String),

    /// Invalid unary operation.
    InvalidUnaryOp(String),

    // === Variable Errors ===
    /// Undefined variable.
    UndefinedVariable(String),

    /// Variable already defined in current scope.
    VariableAlreadyDefined(String),

    /// Cannot assign to immutable variable.
    ImmutableAssignment(String),

    // === Function Errors ===
    /// Undefined function.
    UndefinedFunction(String),

    /// Wrong number of arguments.
    WrongArgumentCount {
        /// Expected argument count.
        expected: usize,
        /// Found argument count.
        found: usize,
        /// Function name.
        function: String,
    },

    /// Type mismatch in function arguments.
    ArgumentTypeMismatch {
        /// Argument position (0-indexed).
        position: usize,
        /// Expected type name.
        expected: String,
        /// Found type name.
        found: String,
    },

    // === Type Errors ===
    /// Type mismatch.
    TypeMismatch {
        /// Expected type name.
        expected: String,
        /// Found type name.
        found: String,
    },

    /// A bare sum constructor has no unique declaration owner (E431).
    AmbiguousConstructor {
        /// The unqualified constructor spelling.
        name: verum_common::Text,
        /// Exact owners retained from constructor declarations.
        owners: verum_common::List<verum_common::Text>,
    },

    /// A known record declaration does not contain the selected field.
    MissingRecordField {
        /// Source-owned record.
        owner: String,
        /// Field selected by the program.
        field: String,
    },

    /// Cannot infer type.
    TypeInference(String),

    /// Invalid type for operation.
    InvalidTypeForOperation {
        /// Type name.
        ty: String,
        /// Operation name.
        operation: String,
    },

    /// A `static_assert` did not hold, or could not be evaluated.
    ///
    /// Both cases are failures: an assertion the compiler cannot evaluate
    /// has not been checked, and passing it silently is what let 154 calls
    /// in the conformance corpus assert nothing for so long.
    StaticAssertionFailed {
        /// What went wrong, plus the assertion's message when it has one.
        detail: String,
    },

    // === Pattern Errors ===
    /// Unsupported pattern.
    UnsupportedPattern(String),

    /// Pattern does not cover all cases.
    NonExhaustivePattern(String),

    // === Control Flow Errors ===
    /// Break outside of loop.
    BreakOutsideLoop,

    /// Continue outside of loop.
    ContinueOutsideLoop,

    /// Return outside of function.
    ReturnOutsideFunction,

    /// Invalid jump target.
    InvalidJumpTarget(String),

    // === Register Errors ===
    /// Register allocation failed.
    RegisterAllocationFailed,

    /// Register overflow (too many registers needed).
    RegisterOverflow {
        /// Number of registers needed.
        needed: usize,
        /// Maximum available registers.
        max: usize,
    },
    /// Every encodable static storage slot already belongs to a declaration.
    StaticSlotLimit(verum_common::Text),

    // === Context System Errors ===
    /// CTX-HIJACK-TRIPWIRE-1 (T0240): a method call's receiver names a
    /// DECLARED context type, but the enclosing function's `using [...]`
    /// clause (after the T0229 module-level desugar) does not include
    /// it.  Without this tripwire the call falls through
    /// `compile_method_call`'s static-resolution rungs and silently
    /// binds a same-name global (the E2E-CONTEXT-FLOAT-VALUE-1 class:
    /// `Logger.log` bound to the stdlib math `log`, computing a natural
    /// logarithm of a Text pointer) — silent wrong behaviour in release.
    ///
    /// Diagnostic code: `E0702` (embedded in the Display output so every
    /// stringification path carries it; mirrored in
    /// `verum_diagnostics::codes::E0702`).
    ContextOutsideUsingScope {
        /// The declared context the receiver names.
        context: String,
        /// The function compiling the call site.
        function: String,
        /// The method being called on the context.
        method: String,
    },

    // === Variant Resolution Errors ===
    /// T0545 (name-resolution §3.3 strict qualified access / §3.4
    /// totality): payload-less `Type.Member` access where `Type` is a
    /// sum type this codegen affirmatively knows and `Member` is not
    /// among its declared variants (nor any resolvable associated
    /// item).  Replaces the silent fabrication of an interned-string
    /// variant tag (`Http2Error.ZzzNotAVariant` →
    /// `MakeVariant { tag: 58770 }`, matching no arm at runtime).
    /// Message shape mirrors the typechecker's
    /// `TypeError::UnknownVariantConstructor` and the pattern-side
    /// twin so every surfacing path carries the same grep-stable
    /// prefix.
    UnknownVariantConstructor {
        /// The sum type the qualifier resolved to.
        type_name: String,
        /// The member that is not one of its variants.
        variant: String,
        /// Comma-joined declared variant names.
        available: String,
    },

    /// T0545 companion: payload-less `Type.Member` access where
    /// `Type` is a KNOWN non-sum type (record/newtype/…) — nothing
    /// can be constructed from it, and every associated-item
    /// resolution rung missed (`ErrorCode.EnhanceYourCalm` class:
    /// a record of consts accessed as if it were an enum).
    NotASumType {
        /// The non-sum type the qualifier resolved to.
        type_name: String,
        /// The member that was requested.
        member: String,
        /// Comma-joined associated items registered for the type.
        associated: String,
    },

    // === Internal Errors ===
    /// Internal compiler error.
    Internal(String),

    /// Feature not yet implemented.
    NotImplemented(String),

    /// Declaration evidence cannot be erased even in lenient bootstrap mode.
    InvalidSourceSignature(String),
    /// A declaration substitution failed before it could establish its type.
    SourceSubstitution(crate::mono::SubstitutionError),
    /// A qualified source mount has no unique declaring callable.
    InvalidSourceMount(Vec<String>),
}

impl CodegenError {
    /// Creates a new codegen error.
    pub fn new(kind: CodegenErrorKind) -> Self {
        Self {
            kind,
            span: None,
            context: None,
        }
    }

    /// Creates an error with a span.
    pub fn with_span(kind: CodegenErrorKind, span: Span) -> Self {
        Self {
            kind,
            span: Some(span),
            context: None,
        }
    }

    /// Keep the innermost real source location when propagating a lowering error.
    pub(super) fn at_source(mut self, span: Span) -> Self {
        if self.span.is_none() && span.start < span.end {
            self.span = Some(span);
        }
        self
    }

    /// Adds context to the error.
    pub fn with_context(mut self, ctx: impl Into<String>) -> Self {
        self.context = Some(ctx.into());
        self
    }

    /// Creates an unsupported expression error.
    pub fn unsupported_expr(desc: impl Into<String>) -> Self {
        Self::new(CodegenErrorKind::UnsupportedExpr(desc.into()))
    }

    /// Creates an undefined variable error.
    pub fn undefined_variable(name: impl Into<String>) -> Self {
        Self::new(CodegenErrorKind::UndefinedVariable(name.into()))
    }

    /// Creates an undefined function error.
    pub fn undefined_function(name: impl Into<String>) -> Self {
        Self::new(CodegenErrorKind::UndefinedFunction(name.into()))
    }

    /// Creates an internal error.
    pub fn internal(msg: impl Into<String>) -> Self {
        Self::new(CodegenErrorKind::Internal(msg.into()))
    }

    /// Creates a not implemented error.
    pub fn not_implemented(feature: impl Into<String>) -> Self {
        Self::new(CodegenErrorKind::NotImplemented(feature.into()))
    }

    /// Structured diagnostic code for error kinds that have one.
    ///
    /// The VBC codegen layer owns its codes (verum_vbc cannot depend on
    /// verum_diagnostics — layering); the same constants are registered
    /// in `verum_diagnostics::codes` for the canonical error-code table,
    /// and `verum_compiler::phases::vbc_codegen` consumes this accessor
    /// to build properly-coded diagnostics instead of the generic E0701.
    pub fn code(&self) -> Option<&'static str> {
        match &self.kind {
            // CTX-HIJACK-TRIPWIRE-1 (T0240).
            CodegenErrorKind::ContextOutsideUsingScope { .. } => Some("E0702"),
            _ => None,
        }
    }
}

/// Extension trait for converting `Option<T>` into
/// `CodegenResult<T>` via [`CodegenOptionExt::or_internal`].
///
/// Mirrors the same pattern as `verum_codegen::llvm::error::OptionExt`
/// — the codegen path has its own `CodegenError` enum, so it gets
/// its own helper trait.  Replaces the verbose
///
/// ```text
/// .ok_or_else(|| CodegenError::internal("<msg>"))
/// ```
///
/// pattern repeated 175+ times across `crates/verum_vbc/src/codegen/`
/// with the much shorter
///
/// ```text
/// .or_internal("<msg>")?
/// ```
///
/// while preserving the "internal compiler error: <msg>" diagnostic.
pub trait CodegenOptionExt<T> {
    /// Convert `None` into a `CodegenError::Internal(<msg>)`.
    fn or_internal(self, msg: &str) -> CodegenResult<T>;

    /// Like [`or_internal`](Self::or_internal) but the message is
    /// produced lazily by `f` — only invoked on the None error path.
    /// Use when the message contains `format!()` interpolation that
    /// would be wasted work on the (overwhelmingly common) Some path.
    fn or_internal_else<F: FnOnce() -> String>(self, f: F) -> CodegenResult<T>;
}

impl<T> CodegenOptionExt<T> for Option<T> {
    #[inline]
    fn or_internal(self, msg: &str) -> CodegenResult<T> {
        self.ok_or_else(|| CodegenError::internal(msg))
    }

    #[inline]
    fn or_internal_else<F: FnOnce() -> String>(self, f: F) -> CodegenResult<T> {
        self.ok_or_else(|| CodegenError::internal(f()))
    }
}

impl CodegenError {

    /// Returns the undefined function name if this is an UndefinedFunction error.
    ///
    /// This is used for forward reference detection during stdlib compilation.
    /// Returns `Some(function_path)` if the error is `UndefinedFunction`, `None` otherwise.
    pub fn undefined_function_name(&self) -> Option<&str> {
        match &self.kind {
            CodegenErrorKind::UndefinedFunction(name) => Some(name),
            _ => None,
        }
    }

    /// Classifies this error into a "lenient skip" category.
    ///
    /// Used by `compile_item_lenient` and the stdlib hygiene baseline tests
    /// to distinguish:
    ///
    ///  * `BugClass` — error indicates a real codebase defect (an import
    ///  gap, wrong arity, mismatched signature, missing trait impl).
    ///  Surfacing path: warn-level trace today, hard error eventually
    ///  (#166 close-out).
    ///  * `Irreducible` — error indicates the Tier-0 interpreter genuinely
    ///  cannot compile the construct (FFI prototype, GPU shader,
    ///  not-yet-implemented language feature). Surfacing path: debug
    ///  trace; baseline tests already exclude these by fixture choice.
    ///
    /// The split is conservative: errors that *might* be either category
    /// (notably `Internal`) classify as `BugClass` so they stay loud.
    pub fn skip_class(&self) -> SkipClass {
        match &self.kind {
            // Genuine interpreter limitations — these fire when a function
            // body references an LLVM intrinsic, an unimplemented expression
            // kind, or a feature stubbed out in the codegen path. The
            // function is silently absent at runtime; users who call it
            // get a `FunctionNotFound` panic which is the expected and
            // documented contract.
            CodegenErrorKind::UnsupportedExpr(_)
            | CodegenErrorKind::UnsupportedPattern(_)
            | CodegenErrorKind::NotImplemented(_) => SkipClass::Irreducible,

            // Everything else is a real defect that should be fixed:
            //  * UndefinedFunction / UndefinedVariable — import gap
            //  * WrongArgumentCount / ArgumentTypeMismatch — caller / impl
            //  drift
            //  * TypeMismatch / TypeInference / InvalidTypeForOperation —
            //  type system regression
            //  * NonExhaustivePattern — coverage regression
            //  * BreakOutsideLoop / ContinueOutsideLoop /
            //  ReturnOutsideFunction — parser bug
            //  * InvalidLiteral / InvalidBinaryOp / InvalidUnaryOp —
            //  desugaring bug
            //  * RegisterAllocationFailed / RegisterOverflow — codegen
            //  resource exhaustion
            //  * ImmutableAssignment / VariableAlreadyDefined / InvalidJumpTarget
            //  — borrowck / lowering bug
            //  * Internal — by definition a bug
            // A compile-time assertion that failed — or that could not
            // be evaluated — must halt the build in EVERY mode; see
            // `SkipClass::Fatal`.
            CodegenErrorKind::StaticAssertionFailed { .. }
            | CodegenErrorKind::AmbiguousConstructor { .. }
            | CodegenErrorKind::MissingRecordField { .. }
            | CodegenErrorKind::StaticSlotLimit(_)
            | CodegenErrorKind::InvalidSourceSignature(_)
            | CodegenErrorKind::SourceSubstitution(_)
            | CodegenErrorKind::InvalidSourceMount(_) => SkipClass::Fatal,
            _ => SkipClass::BugClass,
        }
    }
}

/// Classification used by lenient-skip diagnostics in
/// `compile_item_lenient` to distinguish recoverable interpreter
/// limitations from bug-class drops.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SkipClass {
    /// The error indicates a real defect (import gap, arity mismatch,
    /// type-system regression, codegen resource exhaustion). Currently
    /// surfaced as a warn-level trace; #166 closes by promoting these to
    /// hard errors.
    BugClass,

    /// The error must never be skipped, in any mode. Reserved for
    /// constructs whose whole purpose is to REFUSE compilation: a
    /// `static_assert` that failed, or that could not be evaluated, has
    /// not been honoured, and dropping the enclosing function with a
    /// warning would leave the assertion looking satisfied. Lenient mode
    /// exists to tolerate constructs Tier-0 cannot express — not to
    /// tolerate a checked claim coming out false. An unresolved constructor
    /// owner likewise refuses compilation rather than selecting arbitrary code.
    Fatal,

    /// The error indicates the Tier-0 interpreter cannot compile the
    /// construct (FFI prototype, unimplemented language feature, GPU
    /// kernel). Skipping is the documented contract: callers get a
    /// `FunctionNotFound` panic at runtime.
    Irreducible,
}

impl SkipClass {
    /// Short label used in trace messages. Stable for grep/regex
    /// scraping in CI logs.
    pub fn label(self) -> &'static str {
        match self {
            SkipClass::BugClass => "bug-class",
            SkipClass::Irreducible => "irreducible",
            // Present for completeness: a `Fatal` error halts the build,
            // so it never reaches a `[lenient] SKIP` trace line.
            SkipClass::Fatal => "fatal",
        }
    }
}

impl fmt::Display for CodegenError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.kind)?;
        if let Some(ref ctx) = self.context {
            write!(f, " ({})", ctx)?;
        }
        Ok(())
    }
}

impl fmt::Display for CodegenErrorKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsupportedExpr(e) => write!(f, "unsupported expression: {}", e),
            Self::InvalidLiteral(l) => write!(f, "invalid literal: {}", l),
            Self::InvalidBinaryOp(op) => write!(f, "invalid binary operation: {}", op),
            Self::InvalidUnaryOp(op) => write!(f, "invalid unary operation: {}", op),
            Self::UndefinedVariable(name) => write!(f, "undefined variable: {}", name),
            Self::VariableAlreadyDefined(name) => {
                write!(f, "variable already defined: {}", name)
            }
            Self::ImmutableAssignment(name) => {
                write!(f, "cannot assign to immutable variable: {}", name)
            }
            Self::UndefinedFunction(name) => write!(f, "undefined function: {}", name),
            Self::WrongArgumentCount {
                expected,
                found,
                function,
            } => {
                write!(
                    f,
                    "wrong number of arguments for {}: expected {}, found {}",
                    function, expected, found
                )
            }
            Self::ArgumentTypeMismatch {
                position,
                expected,
                found,
            } => {
                write!(
                    f,
                    "type mismatch for argument {}: expected {}, found {}",
                    position, expected, found
                )
            }
            Self::TypeMismatch { expected, found } => {
                write!(f, "type mismatch: expected {}, found {}", expected, found)
            }
            Self::MissingRecordField { owner, field } =>
                write!(f, "record '{owner}' has no field '{field}'"),
            Self::AmbiguousConstructor { name, owners } => write!(f,
                "E431: bare constructor '{}' is ambiguous between {}; qualify the owning type",
                name, owners.iter().map(verum_common::Text::as_str).collect::<verum_common::List<_>>().join(", ")),
            Self::TypeInference(msg) => write!(f, "cannot infer type: {}", msg),
            Self::InvalidTypeForOperation { ty, operation } => {
                write!(f, "invalid type {} for operation {}", ty, operation)
            }
            Self::StaticAssertionFailed { detail } => {
                write!(f, "static assertion failed: {detail}")
            }
            Self::UnsupportedPattern(p) => write!(f, "unsupported pattern: {}", p),
            Self::NonExhaustivePattern(p) => write!(f, "non-exhaustive pattern: {}", p),
            Self::BreakOutsideLoop => write!(f, "break statement outside of loop"),
            Self::ContinueOutsideLoop => write!(f, "continue statement outside of loop"),
            Self::ReturnOutsideFunction => write!(f, "return statement outside of function"),
            Self::InvalidJumpTarget(t) => write!(f, "invalid jump target: {}", t),
            Self::RegisterAllocationFailed => write!(f, "register allocation failed"),
            Self::StaticSlotLimit(name) => write!(f, "all 65536 VBC static storage slots are in use while declaring `{name}`"),
            Self::RegisterOverflow { needed, max } => {
                write!(
                    f,
                    "register overflow: need {} registers, maximum is {}",
                    needed, max
                )
            }
            Self::ContextOutsideUsingScope {
                context,
                function,
                method,
            } => {
                // The E0702 token is embedded here on purpose: several
                // consumers stringify CodegenError (anyhow wrapping in
                // pipeline/vbc_codegen.rs, lenient-skip traces, test
                // runners matching @expected-error), and the code must
                // survive every one of them.
                write!(
                    f,
                    "error[E0702]: context `{ctx}` method call `{ctx}.{m}` in fn `{func}` \
                     outside its `using` scope — the enclosing function does not declare \
                     `using [{ctx}]` (module-level `using` counts), so this call would \
                     fall through to unrelated same-name globals (the T0229 hijack \
                     class) instead of the provided context value; add `using [{ctx}]` \
                     to fn `{func}` or move the call inside a `provide {ctx} = ...` scope",
                    ctx = context,
                    m = method,
                    func = function,
                )
            }
            Self::UnknownVariantConstructor {
                type_name,
                variant,
                available,
            } => {
                // T0545: prefix pinned — the typechecker twin
                // (`TypeError::UnknownVariantConstructor`), the
                // pattern-side diagnostic, and pipeline/audit.rs all
                // key on "Unknown variant constructor".
                write!(
                    f,
                    "Unknown variant constructor '{}' on sum type '{}'. \
                     Available variants: [{}]",
                    variant, type_name, available
                )
            }
            Self::NotASumType {
                type_name,
                member,
                associated,
            } => {
                write!(
                    f,
                    "'{}' is not a sum type — no variant '{}' can be \
                     constructed from it. Associated items: [{}]",
                    type_name, member, associated
                )
            }
            Self::Internal(msg) => write!(f, "internal compiler error: {}", msg),
            Self::NotImplemented(feature) => write!(f, "not yet implemented: {}", feature),
            Self::InvalidSourceMount(messages) => write!(f, "invalid source mount: {}", messages.join("\n  ")),
            Self::InvalidSourceSignature(message) => write!(f, "invalid source signature: {message}"),
            Self::SourceSubstitution(error) => write!(f, "invalid source signature: {error}"),
        }
    }
}

impl std::error::Error for CodegenError {}

#[cfg(test)]
mod tests {
    use super::*;

    /// Skip-class contract: bug-class causes (import gaps, arity drift,
    /// type-system regressions) MUST classify as `BugClass` so they stay
    /// loud — eventual #166 close-out promotes them to hard errors.
    /// `Irreducible` is reserved for the genuinely-unsupported set
    /// (FFI prototype, unimplemented language feature) where skipping
    /// is the documented Tier-0 contract.
    #[test]
    fn skip_class_classifies_bug_class() {
        let cases: Vec<CodegenErrorKind> = vec![
            CodegenErrorKind::UndefinedFunction("foo".into()),
            CodegenErrorKind::UndefinedVariable("x".into()),
            CodegenErrorKind::WrongArgumentCount {
                expected: 2,
                found: 3,
                function: "f".into(),
            },
            CodegenErrorKind::ArgumentTypeMismatch {
                position: 0,
                expected: "Int".into(),
                found: "Text".into(),
            },
            CodegenErrorKind::TypeMismatch {
                expected: "Int".into(),
                found: "Text".into(),
            },
            CodegenErrorKind::TypeInference("ambiguous".into()),
            CodegenErrorKind::NonExhaustivePattern("Maybe".into()),
            CodegenErrorKind::Internal("ICE".into()),
            CodegenErrorKind::RegisterOverflow {
                needed: 999,
                max: 256,
            },
            CodegenErrorKind::ImmutableAssignment("x".into()),
            CodegenErrorKind::BreakOutsideLoop,
            CodegenErrorKind::InvalidLiteral("0xFFFG".into()),
            // CTX-HIJACK-TRIPWIRE-1 (T0240): the tripwire is loud by
            // design — a lenient-skip that silences it would re-open the
            // silent-hijack channel it exists to close.
            CodegenErrorKind::ContextOutsideUsingScope {
                context: "Logger".into(),
                function: "caller".into(),
                method: "log".into(),
            },
            // T0545: fabricated-variant replacements are loud by
            // design — an Irreducible classification would silently
            // drop the body and re-open the silent-garbage channel
            // (`MakeVariant { tag: <interned-string id> }`) they
            // exist to close.
            CodegenErrorKind::UnknownVariantConstructor {
                type_name: "Http2Error".into(),
                variant: "ZzzNotAVariant".into(),
                available: "NeedMore, BadFrame".into(),
            },
            CodegenErrorKind::NotASumType {
                type_name: "ErrorCode".into(),
                member: "EnhanceYourCalm".into(),
                associated: "new, value, NO_ERROR".into(),
            },
        ];
        for k in cases {
            let err = CodegenError::new(k);
            assert_eq!(
                err.skip_class(),
                SkipClass::BugClass,
                "{} must classify as BugClass — these surface fixable defects",
                err
            );
        }
    }

    #[test]
    fn skip_class_classifies_irreducible() {
        let cases: Vec<CodegenErrorKind> = vec![
            CodegenErrorKind::UnsupportedExpr("inline_asm".into()),
            CodegenErrorKind::UnsupportedPattern("regex".into()),
            CodegenErrorKind::NotImplemented("@gpu kernel".into()),
        ];
        for k in cases {
            let err = CodegenError::new(k);
            assert_eq!(
                err.skip_class(),
                SkipClass::Irreducible,
                "{} must classify as Irreducible — Tier-0 cannot lower these",
                err
            );
        }
    }

    #[test]
    fn skip_class_label_is_grep_stable() {
        assert_eq!(SkipClass::BugClass.label(), "bug-class");
        assert_eq!(SkipClass::Irreducible.label(), "irreducible");
    }

    /// CTX-HIJACK-TRIPWIRE-1 (T0240): the E0702 code must survive every
    /// stringification path — pinned both on the structured accessor and
    /// embedded in the Display output (vtest @expected-error matches by
    /// substring on stderr; the pipeline wraps via anyhow/format!).
    #[test]
    fn context_outside_using_scope_carries_e0702() {
        let err = CodegenError::new(CodegenErrorKind::ContextOutsideUsingScope {
            context: "Logger".into(),
            function: "caller".into(),
            method: "log".into(),
        });
        assert_eq!(err.code(), Some("E0702"));
        let rendered = format!("{}", err);
        assert!(
            rendered.contains("E0702")
                && rendered.contains("Logger")
                && rendered.contains("caller")
                && rendered.contains("using [Logger]"),
            "Display must embed the code, context, function, and the fix hint: {}",
            rendered
        );
        // Codes are the exception, not the rule — the generic kinds stay
        // uncoded and keep the E0701 wrapper in the pipeline.
        assert_eq!(CodegenError::internal("x").code(), None);
    }
}
