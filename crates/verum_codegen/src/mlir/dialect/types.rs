//! Verum dialect types.
//!
//! Custom MLIR types for Verum language constructs. These types are
//! represented using MLIR's opaque type system with custom parsing/printing.
//!
//! # Type Hierarchy
//!
//! ```text
//! VerumType
//! ├── RefType<T, tier> - CBGR three-tier reference
//! ├── ArrayType<T, N> - Fixed-size array
//! ├── SliceType<T> - Dynamically sized view
//! ├── ListType<T> - Semantic list (Vec equivalent)
//! ├── MapType<K, V> - Semantic map (HashMap equivalent)
//! ├── SetType<T> - Semantic set (HashSet equivalent)
//! ├── TextType - Semantic text (String equivalent)
//! ├── MaybeType<T> - Optional value (Option equivalent)
//! ├── FutureType<T> - Async future
//! ├── ContextType - Context value for DI
//! └── HeapType<T> - Heap-allocated value (Box equivalent)
//! ```

use crate::mlir::error::{MlirError, Result};
use verum_ast::{Type as AstType, TypeKind, checked_const, ty::GenericArg};
use verum_common::{Heap, List, Text};
use verum_mlir::{Context, ir::Type};
use verum_vbc::types::{MAX_TYPE_REF_DEPTH, MAX_TYPE_REF_NODES};

/// Reference tier for CBGR three-tier system.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum RefTier {
    /// Tier 0: Full CBGR protection (~15ns overhead)
    Managed = 0,

    /// Tier 1: Checked references (0ns after escape analysis proof)
    Checked = 1,

    /// Tier 2: Unsafe references (0ns, manual safety proof)
    Unsafe = 2,
}

impl RefTier {
    /// Create from integer value.
    pub fn from_u8(value: u8) -> Option<Self> {
        match value {
            0 => Some(Self::Managed),
            1 => Some(Self::Checked),
            2 => Some(Self::Unsafe),
            _ => None,
        }
    }

    /// Get the overhead in nanoseconds.
    pub fn overhead_ns(&self) -> u32 {
        match self {
            Self::Managed => 15,
            Self::Checked => 0,
            Self::Unsafe => 0,
        }
    }

    /// Check if this tier requires runtime checks.
    pub fn requires_runtime_check(&self) -> bool {
        matches!(self, Self::Managed)
    }
}

impl std::fmt::Display for RefTier {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Managed => write!(f, "managed"),
            Self::Checked => write!(f, "checked"),
            Self::Unsafe => write!(f, "unsafe"),
        }
    }
}

/// Verum type representation.
///
/// Wraps MLIR types with Verum-specific semantics.
#[derive(Debug, Clone)]
pub enum VerumType {
    /// Primitive integer type.
    Int { bits: u32, signed: bool },

    /// Floating point type.
    Float { bits: u32 },

    /// Boolean type.
    Bool,

    /// Unit type.
    Unit,

    /// Character type.
    Char,

    /// Reference type with CBGR tier.
    Ref(RefType),

    /// Fixed-size array, including the empty array.
    Array(ArrayType),

    /// Slice with a runtime extent.
    Slice(SliceType),

    /// List collection type.
    List(ListType),

    /// Map collection type.
    Map(MapType),

    /// Set collection type.
    Set(SetType),

    /// Text string type.
    Text(TextType),

    /// Maybe/Optional type.
    Maybe(MaybeType),

    /// Future type for async.
    Future(FutureType),

    /// Context type for DI.
    Context(ContextType),

    /// Heap-allocated type.
    Heap(HeapType),

    /// Tuple type.
    Tuple(TupleType),

    /// Function type.
    Function(FunctionType),

    /// Record/struct type.
    Record(RecordType),

    /// Variant/enum type.
    Variant(VariantType),

    /// Opaque type (for FFI or unknown types).
    Opaque { name: Text },
}

impl VerumType {
    /// Get the MLIR type string representation.
    pub fn to_mlir_type_string(&self) -> Text {
        match self {
            Self::Int { bits, signed } => {
                if *signed {
                    Text::from(format!("i{}", bits))
                } else {
                    Text::from(format!("ui{}", bits))
                }
            }
            Self::Float { bits } => Text::from(format!("f{}", bits)),
            Self::Bool => Text::from("i1"),
            Self::Unit => Text::from("()"),
            Self::Char => Text::from("i32"), // Unicode code point
            Self::Ref(r) => r.to_mlir_type_string(),
            Self::Array(a) => a.to_mlir_type_string(),
            Self::Slice(s) => s.to_mlir_type_string(),
            Self::List(l) => l.to_mlir_type_string(),
            Self::Map(m) => m.to_mlir_type_string(),
            Self::Set(s) => s.to_mlir_type_string(),
            Self::Text(t) => t.to_mlir_type_string(),
            Self::Maybe(m) => m.to_mlir_type_string(),
            Self::Future(f) => f.to_mlir_type_string(),
            Self::Context(c) => c.to_mlir_type_string(),
            Self::Heap(h) => h.to_mlir_type_string(),
            Self::Tuple(t) => t.to_mlir_type_string(),
            Self::Function(f) => f.to_mlir_type_string(),
            Self::Record(r) => r.to_mlir_type_string(),
            Self::Variant(v) => v.to_mlir_type_string(),
            Self::Opaque { name } => Text::from(format!("!verum.opaque<{}>", name)),
        }
    }

    /// Convert to MLIR Type.
    pub fn to_mlir_type<'c>(&self, ctx: &'c Context) -> Result<Type<'c>> {
        let type_str = self.to_mlir_type_string();
        Type::parse(ctx, type_str.as_str()).ok_or_else(|| {
            MlirError::type_translation(type_str.clone(), "failed to parse MLIR type")
        })
    }

    /// Create Int type.
    pub fn int(bits: u32, signed: bool) -> Self {
        Self::Int { bits, signed }
    }

    /// Create i64 (default Int).
    pub fn i64() -> Self {
        Self::Int {
            bits: 64,
            signed: true,
        }
    }

    /// Create f64 (default Float).
    pub fn f64() -> Self {
        Self::Float { bits: 64 }
    }

    /// Create Bool type.
    pub fn bool() -> Self {
        Self::Bool
    }

    /// Create Unit type.
    pub fn unit() -> Self {
        Self::Unit
    }
}

/// CBGR reference type.
#[derive(Debug, Clone)]
pub struct RefType {
    /// The inner type being referenced.
    pub inner: Box<VerumType>,

    /// Reference tier (0=managed, 1=checked, 2=unsafe).
    pub tier: RefTier,

    /// Whether this is a mutable reference.
    pub mutable: bool,
}

impl RefType {
    /// Create a new reference type.
    pub fn new(inner: VerumType, tier: RefTier, mutable: bool) -> Self {
        Self {
            inner: Box::new(inner),
            tier,
            mutable,
        }
    }

    /// Create a managed (tier 0) reference.
    pub fn managed(inner: VerumType, mutable: bool) -> Self {
        Self::new(inner, RefTier::Managed, mutable)
    }

    /// Create a checked (tier 1) reference.
    pub fn checked(inner: VerumType, mutable: bool) -> Self {
        Self::new(inner, RefTier::Checked, mutable)
    }

    /// Create an unsafe (tier 2) reference.
    pub fn unsafe_ref(inner: VerumType, mutable: bool) -> Self {
        Self::new(inner, RefTier::Unsafe, mutable)
    }

    /// Get MLIR type string representation.
    ///
    /// References are lowered to LLVM struct types per
    /// `core/mem/fat_ref.vr` / `core/mem/thin_ref.vr`:
    /// - ThinRef: { ptr, i32 generation, i32 epoch_and_caps } = 16 bytes
    /// - FatRef:  { ptr, i32 generation, i32 epoch_and_caps,
    ///              i64 metadata, i32 offset_from_base, i32 reserved } = 32 bytes
    pub fn to_mlir_type_string(&self) -> Text {
        // For now, represent as a pointer type with metadata
        // The actual structure depends on CBGR tier
        let _inner_str = self.inner.to_mlir_type_string();
        match self.tier {
            RefTier::Managed => {
                // ThinRef structure: { ptr, gen: i32, epoch_caps: i32 }
                Text::from(format!("!llvm.struct<(ptr, i32, i32)>",))
            }
            RefTier::Checked | RefTier::Unsafe => {
                // Just a pointer for checked/unsafe
                Text::from("!llvm.ptr")
            }
        }
    }
}

/// A fixed array value. LLVM dialect assembly carries a 64-bit element count.
#[derive(Debug, Clone)]
pub struct ArrayType {
    pub element: Heap<VerumType>,
    pub length: u64,
}

impl ArrayType {
    pub fn to_mlir_type_string(&self) -> Text {
        let element = self.element.to_mlir_type_string();
        // LLVM prints nested types without repeating the dialect prefix.
        let inner = element
            .as_str()
            .strip_prefix("!llvm.")
            .unwrap_or(element.as_str());
        Text::from(format!("!llvm.array<{} x {inner}>", self.length))
    }
}

/// A borrowed, dynamically sized sequence in the AST dialect. A memref
/// describes the view here, without authorizing a native or GPU call ABI.
#[derive(Debug, Clone)]
pub struct SliceType {
    pub element: Heap<VerumType>,
}

impl SliceType {
    pub fn to_mlir_type_string(&self) -> Text {
        // A slice of fixed rows retains each static dimension in order.
        // An LLVM array cannot itself be a memref element.
        let mut result = Text::from("memref<?x");
        let mut element = self.element.as_ref();
        while let VerumType::Array(array) = element {
            result.push_str(&format!("{}x", array.length));
            element = array.element.as_ref();
        }
        result.push_str(element.to_mlir_type_string().as_str());
        result.push('>');
        result
    }
}

/// List type (semantic Vec).
#[derive(Debug, Clone)]
pub struct ListType {
    /// Element type.
    pub element: Box<VerumType>,
}

impl ListType {
    /// Create a new list type.
    pub fn new(element: VerumType) -> Self {
        Self {
            element: Box::new(element),
        }
    }

    /// Get MLIR type string.
    pub fn to_mlir_type_string(&self) -> Text {
        // Lists are represented as opaque pointers to CBGR-tracked structures
        Text::from("!llvm.ptr")
    }
}

/// Map type (semantic HashMap).
#[derive(Debug, Clone)]
pub struct MapType {
    /// Key type.
    pub key: Box<VerumType>,

    /// Value type.
    pub value: Box<VerumType>,
}

impl MapType {
    /// Create a new map type.
    pub fn new(key: VerumType, value: VerumType) -> Self {
        Self {
            key: Box::new(key),
            value: Box::new(value),
        }
    }

    /// Get MLIR type string.
    pub fn to_mlir_type_string(&self) -> Text {
        Text::from("!llvm.ptr")
    }
}

/// Set type (semantic HashSet).
#[derive(Debug, Clone)]
pub struct SetType {
    /// Element type.
    pub element: Box<VerumType>,
}

impl SetType {
    /// Create a new set type.
    pub fn new(element: VerumType) -> Self {
        Self {
            element: Box::new(element),
        }
    }

    /// Get MLIR type string.
    pub fn to_mlir_type_string(&self) -> Text {
        Text::from("!llvm.ptr")
    }
}

/// Text type (semantic String).
#[derive(Debug, Clone)]
pub struct TextType;

impl TextType {
    /// Create a new text type.
    pub fn new() -> Self {
        Self
    }

    /// Get MLIR type string.
    ///
    /// Text is represented as { ptr: i8*, len: i64 }
    pub fn to_mlir_type_string(&self) -> Text {
        Text::from("!llvm.struct<(ptr, i64)>")
    }
}

impl Default for TextType {
    fn default() -> Self {
        Self::new()
    }
}

/// Maybe type (semantic Option).
#[derive(Debug, Clone)]
pub struct MaybeType {
    /// Inner type.
    pub inner: Box<VerumType>,
}

impl MaybeType {
    /// Create a new maybe type.
    pub fn new(inner: VerumType) -> Self {
        Self {
            inner: Box::new(inner),
        }
    }

    /// Get MLIR type string.
    ///
    /// Maybe is represented as { tag: i1, value: T }
    pub fn to_mlir_type_string(&self) -> Text {
        let inner_str = self.inner.to_mlir_type_string();
        Text::from(format!("!llvm.struct<(i1, {})>", inner_str))
    }
}

/// Future type for async.
#[derive(Debug, Clone)]
pub struct FutureType {
    /// Result type.
    pub result: Box<VerumType>,
}

impl FutureType {
    /// Create a new future type.
    pub fn new(result: VerumType) -> Self {
        Self {
            result: Box::new(result),
        }
    }

    /// Get MLIR type string.
    pub fn to_mlir_type_string(&self) -> Text {
        // Futures are opaque pointers to state machines
        Text::from("!llvm.ptr")
    }
}

/// Context type for dependency injection.
#[derive(Debug, Clone)]
pub struct ContextType {
    /// Context name.
    pub name: Text,
}

impl ContextType {
    /// Create a new context type.
    pub fn new(name: impl Into<Text>) -> Self {
        Self { name: name.into() }
    }

    /// Get MLIR type string.
    pub fn to_mlir_type_string(&self) -> Text {
        // Contexts are opaque pointers
        Text::from("!llvm.ptr")
    }
}

/// Heap type (semantic Box).
#[derive(Debug, Clone)]
pub struct HeapType {
    /// Inner type.
    pub inner: Box<VerumType>,
}

impl HeapType {
    /// Create a new heap type.
    pub fn new(inner: VerumType) -> Self {
        Self {
            inner: Box::new(inner),
        }
    }

    /// Get MLIR type string.
    pub fn to_mlir_type_string(&self) -> Text {
        Text::from("!llvm.ptr")
    }
}

/// Tuple type.
#[derive(Debug, Clone)]
pub struct TupleType {
    /// Element types.
    pub elements: Vec<VerumType>,
}

impl TupleType {
    /// Create a new tuple type.
    pub fn new(elements: Vec<VerumType>) -> Self {
        Self { elements }
    }

    /// Get MLIR type string.
    pub fn to_mlir_type_string(&self) -> Text {
        if self.elements.is_empty() {
            return Text::from("()");
        }

        let elements_str: Vec<String> = self
            .elements
            .iter()
            .map(|t| t.to_mlir_type_string().to_string())
            .collect();

        Text::from(format!("!llvm.struct<({})>", elements_str.join(", ")))
    }
}

/// Function type.
#[derive(Debug, Clone)]
pub struct FunctionType {
    /// Parameter types.
    pub params: Vec<VerumType>,

    /// Return type.
    pub result: Box<VerumType>,

    /// Whether this is async.
    pub is_async: bool,

    /// Required contexts.
    pub contexts: Vec<Text>,
}

impl FunctionType {
    /// Create a new function type.
    pub fn new(params: Vec<VerumType>, result: VerumType) -> Self {
        Self {
            params,
            result: Box::new(result),
            is_async: false,
            contexts: Vec::new(),
        }
    }

    /// Mark as async.
    pub fn with_async(mut self) -> Self {
        self.is_async = true;
        self
    }

    /// Add context requirements.
    pub fn with_contexts(mut self, contexts: Vec<Text>) -> Self {
        self.contexts = contexts;
        self
    }

    /// Get MLIR type string.
    pub fn to_mlir_type_string(&self) -> Text {
        let params_str: Vec<String> = self
            .params
            .iter()
            .map(|t| t.to_mlir_type_string().to_string())
            .collect();

        let result_str = self.result.to_mlir_type_string();

        Text::from(format!("({}) -> {}", params_str.join(", "), result_str))
    }
}

/// Record/struct type.
#[derive(Debug, Clone)]
pub struct RecordType {
    /// Type name.
    pub name: Text,

    /// Field names and types.
    pub fields: Vec<(Text, VerumType)>,
}

impl RecordType {
    /// Create a new record type.
    pub fn new(name: impl Into<Text>, fields: Vec<(Text, VerumType)>) -> Self {
        Self {
            name: name.into(),
            fields,
        }
    }

    /// Get MLIR type string.
    pub fn to_mlir_type_string(&self) -> Text {
        let fields_str: Vec<String> = self
            .fields
            .iter()
            .map(|(_, t)| t.to_mlir_type_string().to_string())
            .collect();

        Text::from(format!("!llvm.struct<({})>", fields_str.join(", ")))
    }
}

/// Variant/enum type.
#[derive(Debug, Clone)]
pub struct VariantType {
    /// Type name.
    pub name: Text,

    /// Variant names and optional payload types.
    pub variants: Vec<(Text, Option<VerumType>)>,
}

impl VariantType {
    /// Create a new variant type.
    pub fn new(name: impl Into<Text>, variants: Vec<(Text, Option<VerumType>)>) -> Self {
        Self {
            name: name.into(),
            variants,
        }
    }

    /// Get MLIR type string.
    ///
    /// Variants are represented as { tag: i32, payload: max_payload_size }
    pub fn to_mlir_type_string(&self) -> Text {
        // Simplified: tag + pointer to payload
        Text::from("!llvm.struct<(i32, ptr)>")
    }
}

/// Type translator from Verum AST types to MLIR types.
pub struct TypeTranslator<'c> {
    context: &'c Context,
}

impl<'c> TypeTranslator<'c> {
    /// Create a new type translator.
    pub fn new(context: &'c Context) -> Self {
        Self { context }
    }

    /// Translate one AST type within the same depth and component bounds
    /// used by VBC. Siblings share the budget, including generic arguments.
    pub fn translate(&self, ast_type: &AstType) -> Result<VerumType> {
        let mut remaining = MAX_TYPE_REF_NODES;
        self.translate_bounded(ast_type, 0, &mut remaining)
    }

    fn translate_bounded(
        &self,
        ast_type: &AstType,
        depth: usize,
        remaining: &mut usize,
    ) -> Result<VerumType> {
        if depth >= MAX_TYPE_REF_DEPTH || *remaining == 0 {
            let reason = if depth >= MAX_TYPE_REF_DEPTH {
                format!("type depth limit {MAX_TYPE_REF_DEPTH} exceeded")
            } else {
                format!("type component limit {MAX_TYPE_REF_NODES} exceeded")
            };
            return Err(MlirError::type_translation("AST", reason));
        }
        *remaining -= 1;
        let mut child = |ty: &AstType| self.translate_bounded(ty, depth + 1, remaining);
        match &ast_type.kind {
            // The parser gives bare primitives their own nodes. A path is
            // still possible for an alias or a projected type argument.
            TypeKind::Int => Ok(VerumType::i64()),
            TypeKind::Float => Ok(VerumType::f64()),
            TypeKind::Bool => Ok(VerumType::Bool),
            TypeKind::Char => Ok(VerumType::Char),
            TypeKind::Text => Ok(VerumType::Text(TextType::new())),
            TypeKind::Path(path) => self.translate_named_type(&path.to_string()),
            TypeKind::Reference { mutable, inner } => {
                Ok(VerumType::Ref(RefType::managed(child(inner)?, *mutable)))
            }
            TypeKind::Tuple(elements) => {
                let mut types = List::new();
                for element in elements {
                    types.push(child(element)?);
                }
                Ok(VerumType::Tuple(TupleType::new(types.into())))
            }
            TypeKind::Array { element, size } => {
                let length = Self::array_length(size.as_deref())?;
                Ok(VerumType::Array(ArrayType {
                    element: Heap::new(child(element)?),
                    length,
                }))
            }
            TypeKind::Slice(element) => Ok(VerumType::Slice(SliceType {
                element: Heap::new(child(element)?),
            })),
            TypeKind::Function {
                params,
                return_type,
                ..
            } => {
                let mut types = List::new();
                for param in params {
                    types.push(child(param)?);
                }
                Ok(VerumType::Function(FunctionType::new(
                    types.into(),
                    child(return_type)?,
                )))
            }
            TypeKind::Generic { base, args } => {
                let TypeKind::Path(path) = &base.kind else {
                    return Err(MlirError::type_translation(
                        "generic",
                        "expected a type path",
                    ));
                };
                self.translate_generic_type(path.last_segment_name(), args, child)
            }
            TypeKind::Inferred => Ok(VerumType::Opaque {
                name: Text::from("inferred"),
            }),
            TypeKind::Never => Ok(VerumType::Opaque {
                name: Text::from("never"),
            }),
            TypeKind::Unit => Ok(VerumType::Unit),
            // The rejected subtree may itself exceed the depth limit.
            // Do not recursively debug-print it in the diagnostic.
            _ => Err(MlirError::type_translation(
                format!("type at {:?}", ast_type.span),
                "unsupported type kind",
            )),
        }
    }

    fn array_length(size: Option<&verum_ast::Expr>) -> Result<u64> {
        let size =
            size.ok_or_else(|| MlirError::type_translation("array", "missing array extent"))?;
        let count = checked_const::evaluate_closed_integer(size).map_err(|error| {
            use checked_const::EvalError;
            let reason = match error {
                EvalError::InvalidArithmetic(_) => "invalid or overflowing arithmetic",
                EvalError::Limit(_) => "constant evaluation limit exceeded",
                _ => "expected a closed Int expression",
            };
            MlirError::type_translation(
                "array",
                format!("invalid array extent at {:?}: {reason}", size.span),
            )
        })?;
        u64::try_from(count).map_err(|_| {
            MlirError::type_translation(
                "array",
                format!("array extent must be nonnegative, got {count}"),
            )
        })
    }

    /// Translate a named type (Int, Float, Bool, Text, etc.).
    ///
    /// Recognised primitive aliases follow the canonical registry in
    /// `verum_common::well_known_types::NUMERIC_ALIAS_MATRIX` — every
    /// alias spelling (canonical Verum / legacy uppercase-short /
    /// Rust-style lowercase) maps to its width-tagged MLIR primitive.
    /// Drift between this site and the canonical registry surfaces as
    /// `VerumType::Opaque` MLIR lowering instead of the correct
    /// integer width, which produces wrong native code at every
    /// arithmetic operation on the un-mapped alias.
    fn translate_named_type(&self, name: &str) -> Result<VerumType> {
        match name {
            // 64-bit signed (canonical bare + width-tagged + Rust-style)
            "Int" | "Int64" | "I64" | "i64" => Ok(VerumType::i64()),
            // 8-bit signed
            "Int8" | "I8" | "i8" => Ok(VerumType::int(8, true)),
            // 16-bit signed
            "Int16" | "I16" | "i16" => Ok(VerumType::int(16, true)),
            // 32-bit signed
            "Int32" | "I32" | "i32" => Ok(VerumType::int(32, true)),
            // 128-bit signed
            "Int128" | "I128" | "i128" => Ok(VerumType::int(128, true)),
            // Pointer-width signed (64-bit on every supported target)
            "IntSize" | "ISize" | "Isize" | "isize" => Ok(VerumType::int(64, true)),

            // 64-bit unsigned (canonical bare + width-tagged + Rust-style)
            "UInt" | "UInt64" | "U64" | "u64" => Ok(VerumType::int(64, false)),
            // 8-bit unsigned (Byte is the canonical alias)
            "UInt8" | "Byte" | "U8" | "u8" => Ok(VerumType::int(8, false)),
            // 16-bit unsigned
            "UInt16" | "U16" | "u16" => Ok(VerumType::int(16, false)),
            // 32-bit unsigned
            "UInt32" | "U32" | "u32" => Ok(VerumType::int(32, false)),
            // 128-bit unsigned
            "UInt128" | "U128" | "u128" => Ok(VerumType::int(128, false)),
            // Pointer-width unsigned
            "USize" | "UIntSize" | "Usize" | "usize" => Ok(VerumType::int(64, false)),

            // 64-bit float (canonical bare + width-tagged + Rust-style)
            "Float" | "Float64" | "F64" | "f64" => Ok(VerumType::f64()),
            // 32-bit float
            "Float32" | "F32" | "f32" => Ok(VerumType::Float { bits: 32 }),

            "Bool" | "bool" => Ok(VerumType::Bool),

            "Text" => Ok(VerumType::Text(TextType::new())),

            "Char" | "char" => Ok(VerumType::Char),

            "()" | "Unit" => Ok(VerumType::Unit),

            _ => Ok(VerumType::Opaque {
                name: Text::from(name),
            }),
        }
    }

    /// Translate the type slots of the generic constructors known here.
    fn translate_generic_type(
        &self,
        base: &str,
        args: &[GenericArg],
        mut child: impl FnMut(&AstType) -> Result<VerumType>,
    ) -> Result<VerumType> {
        let mut argument = |arg: &GenericArg| {
            if let GenericArg::Type(ty) = arg {
                return child(ty);
            }
            // Brackets in generic arguments parse as expressions even in
            // List<[T; N]>. Check the extent syntax before the shared type
            // projection clones it, then charge the projected type as usual.
            if let GenericArg::Const(expr) = arg
                && matches!(expr.kind, verum_ast::ExprKind::Array(_))
                && checked_const::validate_i64_expression(expr).is_ok()
                && let Some(ty) = arg.type_for_declared_slot()
            {
                return child(&ty);
            }
            Err(MlirError::type_translation(
                base,
                "expected a type argument",
            ))
        };

        Ok(match (base, args) {
            ("List", [element]) => VerumType::List(ListType::new(argument(element)?)),
            ("Map", [key, value]) => VerumType::Map(MapType::new(argument(key)?, argument(value)?)),
            ("Set", [element]) => VerumType::Set(SetType::new(argument(element)?)),
            ("Maybe", [inner]) => VerumType::Maybe(MaybeType::new(argument(inner)?)),
            ("Heap", [inner]) => VerumType::Heap(HeapType::new(argument(inner)?)),
            ("Future", [result]) => VerumType::Future(FutureType::new(argument(result)?)),
            ("Future", []) => VerumType::Future(FutureType::new(VerumType::Unit)),
            ("List" | "Map" | "Set" | "Maybe" | "Heap" | "Future", _) => {
                return Err(MlirError::type_translation(
                    base,
                    "incorrect type argument count",
                ));
            }
            _ => VerumType::Opaque {
                name: Text::from(base),
            },
        })
    }

    /// Convert VerumType to MLIR Type.
    pub fn to_mlir_type(&self, verum_type: &VerumType) -> Result<Type<'c>> {
        verum_type.to_mlir_type(self.context)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_ref_tier() {
        assert_eq!(RefTier::Managed.overhead_ns(), 15);
        assert_eq!(RefTier::Checked.overhead_ns(), 0);
        assert!(RefTier::Managed.requires_runtime_check());
        assert!(!RefTier::Checked.requires_runtime_check());
    }

    #[test]
    fn test_verum_type_strings() {
        assert_eq!(VerumType::i64().to_mlir_type_string().as_str(), "i64");
        assert_eq!(VerumType::f64().to_mlir_type_string().as_str(), "f64");
        assert_eq!(VerumType::bool().to_mlir_type_string().as_str(), "i1");
    }

    #[test]
    fn test_list_type() {
        let list = ListType::new(VerumType::i64());
        assert_eq!(list.to_mlir_type_string().as_str(), "!llvm.ptr");
    }

    #[test]
    fn test_ref_type() {
        let managed = RefType::managed(VerumType::i64(), false);
        assert!(managed.to_mlir_type_string().contains("struct"));

        let checked = RefType::checked(VerumType::i64(), false);
        assert_eq!(checked.to_mlir_type_string().as_str(), "!llvm.ptr");
    }
}
