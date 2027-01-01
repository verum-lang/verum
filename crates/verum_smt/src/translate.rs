//! Translation from Verum AST to Z3 expressions.
//!
//! This module handles the conversion of Verum expressions, types, and
//! refinement predicates into Z3's internal representation for solving.
//!
//! ## Features
//!
//! - **Full type mapping**: All Verum primitive and compound types
//! - **Expression translation**: Arithmetic, logical, comparison operations
//! - **Refinement predicates**: Support for complex refinement constraints
//! - **Quantifiers**: forall and exists (partial support)
//! - **Function calls**: Built-in functions (abs, min, max, pow)
//! - **Field access**: Array length, vector size
//! - **Tensor support**: Full Z3 Array theory implementation
//!
//! ## Translation Strategy
//!
//! The translator maintains a binding environment mapping variable names to Z3 AST nodes.
//! Verum refinement predicates use the special variable `it` to refer to the value being constrained.
//!
//! ### Type Mapping
//!
//! | Verum Type | Z3 Sort | Notes |
//! |------------|---------|-------|
//! | `Int` | `Int` | Unbounded integers |
//! | `Float` | `Real` | Real numbers (approximation) |
//! | `Bool` | `Bool` | Boolean values |
//! | `Text` | Uninterpreted | Limited support |
//! | Refinement `T{p}` | Base type + constraint | Predicate becomes assertion |
//! | `Tensor<T, [N, M]>` | `Array[Int -> Array[Int -> T]]` | Nested array theory |
//!
//! ### Tensor Support (Z3 Array Theory)
//!
//! Tensors are translated to nested Z3 Arrays:
//!
//! - **1D tensor**: `Tensor<i32, [N]>` → `Array[Int -> Int]`
//! - **2D tensor**: `Tensor<f32, [N, M]>` → `Array[Int -> Array[Int -> Real]]`
//! - **3D tensor**: `Tensor<bool, [N, M, K]>` → `Array[Int -> Array[Int -> Array[Int -> Bool]]]`
//!
//! #### Element Access
//!
//! - `tensor[i]` → `Array::select(tensor, i)`
//! - `tensor[i][j]` → `Array::select(Array::select(tensor, i), j)`
//! - `tensor[i][j][k]` → Nested select operations
//!
//! #### Dimension Constraints
//!
//! For each dimension, symbolic or concrete size constraints are generated:
//! - Concrete: `let tensor: Tensor<i32, [10, 20]>` → sizes are `10` and `20`
//! - Symbolic: `let tensor: Tensor<i32, [N, M]>` → `N` and `M` are Int constants
//!
//! #### Bounds Checking
//!
//! Index bounds are verified: `0 <= i && i < dimension_size`
//!
//! ### Supported Operations
//!
//! - **Arithmetic**: +, -, *, /, % (modulo)
//! - **Comparison**: ==, !=, <, <=, >, >=
//! - **Logical**: &&, ||, !
//! - **Functions**: abs, min, max, pow
//! - **If-then-else**: `cond ? then_val : else_val` → `(ite cond then_val else_val)`
//! - **Array/Tensor access**: `arr[i]` → `Array::select(arr, i)`

use crate::context::Context;
use verum_ast::{
    BinOp, Expr, ExprKind, Literal, LiteralKind, Pattern, PatternKind, Type, TypeKind,
};
use verum_common::ToText;
use verum_common::well_known_types::type_names as wkt_type_names;
use verum_common::{Heap, List, Map, Maybe, Text};
use z3::ast::{
    Array, Ast, BV, Bool, Dynamic, Float, Int, Real, RoundingMode, String as Z3String,
    exists_const, forall_const,
};
use z3::{FuncDecl, Pattern as Z3Pattern, Sort, Symbol};

/// The base for two exact 64-bit limbs in the unbounded SMT Int sort.
pub(crate) fn integer_radix() -> Int {
    (Int::from_u64(u64::MAX) + Int::from_i64(1)).simplify()
}

/// Lexicographic order on all the mathematical integers encoded by IntLit.
/// The upper half of U128 follows every signed value. Within that half,
/// comparing the stored negative values already preserves magnitude order.
pub(crate) fn integer_order_key(lit: &verum_ast::IntLit) -> (bool, i128) {
    let high = lit.value < 0 && matches!(&lit.suffix, Some(verum_ast::literal::IntSuffix::U128));
    (high, lit.value)
}

/// Preserve the AST's signed value, except for an explicit U128 bit pattern.
/// An untagged positive magnitude above i128::MAX must be distinguished or
/// rejected before the parser stores it in IntLit. Its span cannot do this.
pub(crate) fn exact_integer(lit: &verum_ast::IntLit) -> Int {
    let (unsigned_high, value) = integer_order_key(lit);
    if !unsigned_high && let Ok(small) = i64::try_from(value) {
        return Int::from_i64(small);
    }

    // value = signed_or_unsigned(high) * 2^64 + unsigned(low).
    // No negation of i128::MIN and no floating-point conversion.
    let bytes = value.to_be_bytes();
    let mut high = [0; 8];
    let mut low = [0; 8];
    high.copy_from_slice(&bytes[..8]);
    low.copy_from_slice(&bytes[8..]);
    let high = if unsigned_high {
        Int::from_u64(u64::from_be_bytes(high))
    } else {
        Int::from_i64(i64::from_be_bytes(high))
    };
    (high * integer_radix() + Int::from_u64(u64::from_be_bytes(low))).simplify()
}

/// Embed a finite binary64 value in the mathematical Real domain. Use the
/// stored bits, including subnormals, rather than a rounded decimal spelling.
/// Real arithmetic does not model IEEE rounding, signed zero or special values.
pub fn exact_real(value: f64) -> Result<Real, TranslationError> {
    let ratio = num_rational::BigRational::from_float(value).ok_or_else(|| {
        TranslationError::UnsupportedLiteral(Text::from(format!(
            "non-finite Float {value} has no Real representation, use IEEE floating-point semantics"
        )))
    })?;
    Real::from_rational_str(&ratio.numer().to_string(), &ratio.denom().to_string())
        .ok_or_else(|| TranslationError::UnsupportedLiteral("invalid binary64 rational".to_text()))
}

// ============================================================================
// IEEE 754 Floating-Point Theory Configuration
// ============================================================================

/// Configuration options for SMT translation.
///
/// Controls how various Verum types and expressions are translated to Z3,
/// particularly around floating-point precision and special value handling.
#[derive(Debug, Clone)]
pub struct TranslationConfig {
    /// Use IEEE 754 FPA (Floating-Point Arithmetic) theory for float types.
    ///
    /// When `true`:
    /// - Float types are translated to Z3's IEEE 754 double-precision sort (11 exponent, 53 significand bits)
    /// - Arithmetic operations use proper FPA semantics with rounding modes
    /// - NaN, infinity, and subnormal values are handled precisely
    /// - Verification is more precise but potentially slower
    ///
    /// When `false` (default):
    /// - Float types are approximated as Real numbers
    /// - Faster solving but may miss floating-point edge cases
    /// - Suitable for programs that don't rely on precise FP semantics
    pub precise_floats: bool,

    /// Default rounding mode for FPA operations when `precise_floats` is enabled.
    ///
    /// Defaults to `RoundNearestTiesToEven` (IEEE 754 default).
    pub default_rounding_mode: FloatRoundingMode,

    /// Float precision to use: Float32 (single) or Float64 (double).
    ///
    /// Defaults to Float64 for maximum precision.
    pub float_precision: FloatPrecision,
}

/// A short, stable tag naming a type's SHAPE for an uninterpreted
/// sort (`Verum!<tag>`). Two values of the same shape share a sort —
/// two `List` fields are both `Verum!List` — so the solver knows they
/// are the same KIND of opaque thing without being told anything
/// about it.
///
/// Module-level because it is the shared authority for BOTH
/// translators: `create_var` (Z3-AST side) and
/// `expr_to_smtlib::type_to_sort_and_name` (reflection side) must
/// spell the same sort for the same type or their symbols conflict.
pub(crate) fn type_kind_tag(kind: &TypeKind) -> &'static str {
    match kind {
        TypeKind::Unit => "Unit",
        TypeKind::Never => "Never",
        TypeKind::Char => "Char",
        TypeKind::Generic { .. } => "Generic",
        TypeKind::Tuple(_) => "Tuple",
        TypeKind::Function { .. } => "Function",
        TypeKind::Reference { .. } => "Reference",
        TypeKind::Pointer { .. } => "Pointer",
        _ => "Opaque",
    }
}

impl Default for TranslationConfig {
    fn default() -> Self {
        Self {
            precise_floats: false,
            default_rounding_mode: FloatRoundingMode::NearestTiesToEven,
            float_precision: FloatPrecision::Float64,
        }
    }
}

impl TranslationConfig {
    /// Create a configuration with precise IEEE 754 float support enabled.
    pub fn with_precise_floats() -> Self {
        // Phase-not-realised tracing: `TranslationConfig::with_precise_floats`
        // produces a config with `precise_floats = true`, but the
        // production verification path at refinement.rs:173, 579 and
        // proof_search.rs:2666, 4746, 7712 calls `Translator::new(context)`
        // (default config: precise_floats = false / Real-approximation),
        // never `Translator::with_config(context, config)`. Embedders
        // selecting `with_precise_floats()` get a config struct, but to
        // reach the FPA encoding they must also construct the Translator
        // via `with_config`. The standard refinement / proof-search
        // entry points don't expose this hookup.
        //

        // Surface a debug trace at config construction so embedders see
        // the gap rather than silently believing IEEE 754 FPA semantics
        // were applied to their floats during refinement verification.
        tracing::debug!(
            "TranslationConfig::with_precise_floats() — config produced with \
             precise_floats=true, but production verification paths construct \
             Translator via `Translator::new(context)` (default Real-approximation), \
             not `Translator::with_config(context, config)`. Embedders selecting \
             this preset must also thread the config through to the Translator \
             constructor. Forward-looking: a future refinement-path API surface \
             should accept TranslationConfig and forward it."
        );
        Self {
            precise_floats: true,
            ..Default::default()
        }
    }

    /// Create a configuration for fast approximate float handling.
    pub fn approximate() -> Self {
        Self {
            precise_floats: false,
            ..Default::default()
        }
    }

    /// Set the default rounding mode.
    pub fn with_rounding_mode(mut self, mode: FloatRoundingMode) -> Self {
        self.default_rounding_mode = mode;
        self
    }

    /// Set the float precision.
    pub fn with_precision(mut self, precision: FloatPrecision) -> Self {
        self.float_precision = precision;
        self
    }
}

/// IEEE 754 rounding modes for floating-point operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FloatRoundingMode {
    /// Round to nearest, ties to even (IEEE 754 default)
    NearestTiesToEven,
    /// Round to nearest, ties away from zero
    NearestTiesToAway,
    /// Round toward positive infinity
    TowardPositive,
    /// Round toward negative infinity
    TowardNegative,
    /// Round toward zero (truncation)
    TowardZero,
}

impl FloatRoundingMode {
    /// Convert to Z3 RoundingMode AST node.
    pub fn to_z3_rounding_mode(&self) -> RoundingMode {
        match self {
            FloatRoundingMode::NearestTiesToEven => RoundingMode::round_nearest_ties_to_even(),
            FloatRoundingMode::NearestTiesToAway => RoundingMode::round_nearest_ties_to_away(),
            FloatRoundingMode::TowardPositive => RoundingMode::round_towards_positive(),
            FloatRoundingMode::TowardNegative => RoundingMode::round_towards_negative(),
            FloatRoundingMode::TowardZero => RoundingMode::round_towards_zero(),
        }
    }
}

/// Floating-point precision options.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FloatPrecision {
    /// IEEE 754 single precision (32-bit): 8 exponent bits, 24 significand bits
    Float32,
    /// IEEE 754 double precision (64-bit): 11 exponent bits, 53 significand bits
    Float64,
}

impl FloatPrecision {
    /// Get the Z3 Sort for this precision.
    pub fn to_z3_sort(&self) -> Sort {
        match self {
            FloatPrecision::Float32 => Sort::float32(),
            FloatPrecision::Float64 => Sort::double(),
        }
    }

    /// Get exponent and significand bit widths.
    pub fn bit_widths(&self) -> (u32, u32) {
        match self {
            FloatPrecision::Float32 => (8, 24),
            FloatPrecision::Float64 => (11, 53),
        }
    }
}

/// Types of floating-point special value checks.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FloatCheck {
    /// Check if value is NaN (Not a Number)
    IsNaN,
    /// Check if value is infinite (+/- infinity)
    IsInfinite,
    /// Check if value is a normal number (not zero, subnormal, infinite, or NaN)
    IsNormal,
    /// Check if value is subnormal (denormalized)
    IsSubnormal,
    /// Check if value is zero (+0 or -0)
    IsZero,
    /// Check if value is negative
    IsNegative,
    /// Check if value is positive
    IsPositive,
}

/// One implication may contain both s.len() and an independent integer
/// called length_s. Keep derived symbols and their facts local to the pair.
#[derive(Debug)]
struct LocalLengths {
    symbols: Map<Text, Int>,
    facts: List<Bool>,
}

/// Translator for converting Verum AST to Z3.
///
/// The translator maintains a mapping from variable names to Z3 AST nodes,
/// allowing refinement predicates like `Int{> 0}` to reference variables.
///
/// ## Floating-Point Support
///
/// The translator supports two modes for floating-point values:
///
/// 1. **Approximate mode** (default): Floats are translated to Z3 Real numbers.
///  Faster solving but may miss IEEE 754 edge cases.
///
/// 2. **Precise mode**: Floats use Z3's FPA (Floating-Point Arithmetic) theory.
///  Handles NaN, infinity, subnormal values, and rounding modes accurately.
///
/// Configure via `TranslationConfig::with_precise_floats()`.
///
/// ## Bounds Checking
///
/// Tensor dimension constraints are NOT automatically enforced during translation.
/// Instead, bounds checking constraints should be generated separately using
/// `create_dimension_constraints` and `create_bounds_constraint`, then asserted
/// at the verification level (e.g., in `verum_verification` or `verum_smt::refinement`).
///
/// This separation allows:
/// - Fine-grained control over when bounds are checked
/// - Different verification strategies (eager vs lazy checking)
/// - Conditional bounds checking based on optimization level
#[derive(Debug)]
pub struct Translator<'ctx> {
    context: &'ctx Context,
    /// Variable bindings: name -> Z3 expression
    bindings: Map<Text, Dynamic>,
    /// Translation configuration
    config: TranslationConfig,
    /// Stdlib uninterpreteds seen so far.
    ///
    /// When `translate_call` / `translate_method_call` lowers a call to
    /// a recognised stdlib function (e.g. `len`, `count`) to an
    /// uninterpreted Z3 Int constant, it records the constant's name
    /// here. `drain_stdlib_axioms` then returns one `Bool` assertion
    /// per entry (e.g. `(length_xs >= 0)`) so callers can push the
    /// standard invariants — "collection length is non-negative",
    /// etc. — onto the solver before checking the goal.
    length_constants: std::cell::RefCell<std::collections::BTreeSet<String>>,
    local_lengths: Option<Heap<std::cell::RefCell<LocalLengths>>>,

    /// Pre-built axioms queued during translation that need to be
    /// asserted on the solver alongside the length non-negativity
    /// invariants. Used e.g. for `xs ++ ys` where we emit
    /// `length_{xs++ys} == length_{xs} + length_{ys}` so Z3 can reason
    /// about list-concatenation length additivity without a dedicated
    /// List sort.
    pending_axioms: std::cell::RefCell<Vec<z3::ast::Bool>>,

    /// Newtype / tuple type name → the SORT of each position.
    ///
    /// The positional counterpart of `record_fields`: without it a
    /// projection out of a newtype is declared to return `Int`, and a
    /// newtype over a record then yields an ill-sorted application that
    /// makes Z3 reject the module's entire reflection block.
    positional_sorts: std::cell::RefCell<std::collections::HashMap<String, Vec<String>>>,

    /// Signatures of known user functions (name → list of parameter
    /// sort names, return sort name). Populated by the caller from
    /// the module's `FunctionDecl`s so the UF-fallback arm in
    /// `translate_call` can emit the correct Z3 sort signature for
    /// Bool-returning, Real-returning, etc. user functions —
    /// otherwise every call defaults to `Int` and Z3 treats the
    /// reflection-axiom's declaration and the call-site's
    /// declaration as distinct (conflicting) symbols.
    callee_signatures: std::cell::RefCell<std::collections::HashMap<String, (Vec<String>, String)>>,
    /// Record type → field → (sort, named type when the field's own
    /// type is opaque). Lets a field access translate to the SAME
    /// projection symbol, at the SAME sort, that the reflection
    /// translator emits — see `field_projection`.
    record_fields: std::cell::RefCell<
        std::collections::HashMap<String, std::collections::HashMap<String, (String, Option<String>)>>,
    >,
    /// Value name → its named type. Populated from the declared
    /// parameter types of the obligation under proof.
    value_types: std::cell::RefCell<std::collections::HashMap<String, String>>,
    /// The SORT NAME of a value in scope — see `register_value_sort`.
    value_sorts: std::cell::RefCell<std::collections::HashMap<String, String>>,

    /// Variant-type registry — variant type name → constructor
    /// names. Used by the quantifier translator to emit
    /// exhaustiveness constraints `∀c: T. (c == T.A || … ) → body`
    /// automatically when the quantifier binds a variant-typed
    /// variable. Without this the quantifier scope drops the
    /// exhaustiveness hypothesis that's added at the theorem-param
    /// layer, and `forall c: T. P(c)` claims fail even when
    /// enumeration closes them.
    variant_registry: std::cell::RefCell<std::collections::HashMap<String, Vec<String>>>,
}

/// Build the canonical length-constant name for an expression.
///
/// Uses the pretty-printer to normalise across spans and whitespace
/// variants, AFTER stripping any redundant parenthesisation. Two
/// writings of the same logical expression — `xs ++ ys` and
/// `(xs ++ ys)` — must map to the same length symbol, otherwise the
/// concat-length axioms we emit don't unify across groupings.
fn length_key_for_expr(e: &Expr) -> String {
    format!("length_{}", verum_ast::pretty::format_expr(strip_paren(e)))
}

/// Peel off leading `Paren` wrappers. Semantically transparent — the
/// parens only affect surface syntax, not the value the expression
/// denotes — but the AST preserves them, so tactic and translator
/// code that wants to peer inside a grouping has to unwrap first.
fn strip_paren(e: &Expr) -> &Expr {
    let mut cur = e;
    while let ExprKind::Paren(inner) = &cur.kind {
        cur = inner.as_ref();
    }
    cur
}

impl<'ctx> Translator<'ctx> {
    /// Create a new translator with default configuration.
    pub fn new(context: &'ctx Context) -> Self {
        Self {
            context,
            bindings: Map::new(),
            config: TranslationConfig::default(),
            length_constants: std::cell::RefCell::new(std::collections::BTreeSet::new()),
            local_lengths: None,
            pending_axioms: std::cell::RefCell::new(Vec::new()),
            callee_signatures: std::cell::RefCell::new(std::collections::HashMap::new()),
            record_fields: std::cell::RefCell::new(std::collections::HashMap::new()),
            value_types: std::cell::RefCell::new(std::collections::HashMap::new()),
            value_sorts: std::cell::RefCell::new(std::collections::HashMap::new()),
            positional_sorts: std::cell::RefCell::new(std::collections::HashMap::new()),
            variant_registry: std::cell::RefCell::new(std::collections::HashMap::new()),
        }
    }

    /// Create a new translator with the specified configuration.
    pub fn with_config(context: &'ctx Context, config: TranslationConfig) -> Self {
        Self {
            context,
            bindings: Map::new(),
            config,
            length_constants: std::cell::RefCell::new(std::collections::BTreeSet::new()),
            local_lengths: None,
            pending_axioms: std::cell::RefCell::new(Vec::new()),
            callee_signatures: std::cell::RefCell::new(std::collections::HashMap::new()),
            record_fields: std::cell::RefCell::new(std::collections::HashMap::new()),
            value_types: std::cell::RefCell::new(std::collections::HashMap::new()),
            value_sorts: std::cell::RefCell::new(std::collections::HashMap::new()),
            positional_sorts: std::cell::RefCell::new(std::collections::HashMap::new()),
            variant_registry: std::cell::RefCell::new(std::collections::HashMap::new()),
        }
    }

    pub(crate) fn for_subsumption(context: &'ctx Context) -> Self {
        let scope = LocalLengths {
            symbols: Map::new(),
            facts: List::new(),
        };
        Self {
            local_lengths: Some(Heap::new(std::cell::RefCell::new(scope))),
            ..Self::new(context)
        }
    }

    fn quantifier_scope(&self) -> Self {
        if self.local_lengths.is_some() {
            Self::for_subsumption(self.context)
        } else {
            Self::new(self.context)
        }
    }

    // A length depending on a bound value needs a function of that
    // value. Neither drop its facts nor lift a constant outside the binder.
    fn check_bound_facts(&self) -> Result<(), TranslationError> {
        if let Some(local) = &self.local_lengths
            && (!local.borrow().facts.is_empty() || !self.pending_axioms.borrow().is_empty())
        {
            return Err(TranslationError::QuantifierError(
                "subsumption needs binder-local auxiliary facts".to_text(),
            ));
        }
        Ok(())
    }

    /// Do not assume ownership of unrelated synthetic symbols. Such facts
    /// require their own binding contract before either verdict is safe.
    pub(crate) fn subsumption_facts(&self) -> Option<List<Bool>> {
        if !self.pending_axioms.borrow().is_empty() {
            return None;
        }
        let mut local = self.local_lengths.as_ref()?.borrow_mut();
        Some(std::mem::take(&mut local.facts))
    }

    /// Drain the stdlib axioms accumulated during translation so callers
    /// can push them onto the solver. Each returned `Bool` is a
    /// universally-true invariant of the primitive — currently just
    /// "length / size / count constants are non-negative" — that the
    /// SMT solver can use to close goals like `len(xs) >= 0` without
    /// requiring the author to state the fact explicitly.
    pub fn drain_stdlib_axioms(&self) -> Vec<z3::ast::Bool> {
        let mut consts = self.length_constants.borrow_mut();
        let mut pending = self.pending_axioms.borrow_mut();
        let mut out = Vec::with_capacity(consts.len() + pending.len());
        for name in consts.iter() {
            let k = Int::new_const(name.as_str());
            out.push(k.ge(Int::from_i64(0)));
        }
        consts.clear();
        out.append(&mut pending);
        out
    }

    fn length_constant(&self, name: &str) -> Int {
        let Some(scope) = &self.local_lengths else {
            self.length_constants.borrow_mut().insert(name.to_string());
            return Int::new_const(name);
        };
        let mut local = scope.borrow_mut();
        let key = name.to_text();
        if let Some(symbol) = local.symbols.get(&key) {
            return symbol.clone();
        }
        let symbol = Int::fresh_const("verum:length");
        local.facts.push(symbol.ge(Int::from_i64(0)));
        local.symbols.insert(key, symbol.clone());
        symbol
    }

    fn record_length_fact(&self, fact: Bool) {
        if let Some(scope) = &self.local_lengths {
            scope.borrow_mut().facts.push(fact);
        } else {
            self.pending_axioms.borrow_mut().push(fact);
        }
    }

    fn real_is_nan_app(&self, val: &Real) -> Bool {
        let decl = z3::FuncDecl::new(
            "verum_ieee_is_nan",
            &[&z3::Sort::real()],
            &z3::Sort::bool(),
        );
        decl.apply(&[val])
            .as_bool()
            .expect("verum_ieee_is_nan FuncDecl returns Bool")
    }

    /// Register a known user-function signature so the UF fallback
    /// in `translate_call` emits the correct Z3 `FuncDecl` sort
    /// signature. `param_sorts` and `ret_sort` are SMT-LIB sort
    /// names (`"Int"`, `"Bool"`, `"Real"`, etc.); any other value
    /// falls back to `Int` when resolved.
    pub fn register_callee_signature(
        &self,
        name: &str,
        param_sorts: Vec<String>,
        ret_sort: String,
    ) {
        self.callee_signatures
            .borrow_mut()
            .insert(name.to_string(), (param_sorts, ret_sort));
    }

    /// Copy all callee signatures from `other` into `self`. Used
    /// when the quantifier translator creates a fresh inner
    /// translator — without this copy the inner context would lose
    /// all Bool/Real user-function signatures and fall back to the
    /// Int default, breaking `exists x. is_prime(x)`-style goals.
    pub fn copy_callee_signatures_from(&self, other: &Translator<'_>) {
        let src = other.callee_signatures.borrow();
        let mut dst = self.callee_signatures.borrow_mut();
        for (k, v) in src.iter() {
            dst.insert(k.clone(), v.clone());
        }
        // Record layouts and value types travel too: a quantifier
        // body may project a field of a bound or captured value.
        {
            let rs = other.record_fields.borrow();
            let mut rd = self.record_fields.borrow_mut();
            for (k, v) in rs.iter() {
                rd.insert(k.clone(), v.clone());
            }
            let vs = other.value_types.borrow();
            let mut vd = self.value_types.borrow_mut();
            for (k, v) in vs.iter() {
                vd.insert(k.clone(), v.clone());
            }
        }
        // Propagate variant registry too — the quantifier bound
        // variable might be typed as a variant.
        let vs = other.variant_registry.borrow();
        let mut vd = self.variant_registry.borrow_mut();
        for (k, v) in vs.iter() {
            vd.insert(k.clone(), v.clone());
        }
    }

    /// Register a record type's field layout.
    ///
    /// Without it a field access has no way to know the field's sort
    /// and every field became an `Int` constant — which is why a
    /// `Bool` field could not be used as a proposition at all
    /// ("expected boolean expression"), and why the goal side and the
    /// reflection side named the same field differently and never met.
    /// Register a NEWTYPE or tuple type's positions, each by its SORT
    /// name.
    ///
    /// A positional projection used to be declared as returning `Int`
    /// no matter what the position held, so a newtype over a RECORD
    /// produced `(Verum!proj!Plain!bytes (Verum!tuple!Verum!NTP!0 a))`
    /// — a record projection applied to an integer. Z3 refuses the
    /// whole block for that, silently, and every reflected definition
    /// in the module goes with it (T0965).
    pub fn register_positional_type(&self, type_name: &str, position_sorts: Vec<String>) {
        self.positional_sorts
            .borrow_mut()
            .insert(type_name.to_string(), position_sorts);
    }

    pub fn register_record_type(
        &self,
        type_name: &str,
        fields: std::collections::HashMap<String, (String, Option<String>)>,
    ) {
        self.record_fields
            .borrow_mut()
            .insert(type_name.to_string(), fields);
    }

    /// The sort a `K.A`-shaped path constant carries: `K`'s opaque
    /// sort when `K` is one of the module's variant types, and nothing
    /// otherwise, which leaves the caller's `Int` default in place.
    ///
    /// A `K.A` path is a variant CONSTANT. Every one of them used to be
    /// an `Int` constant, so a goal comparing a `Verum!K` parameter
    /// against one was ill-sorted — and on the AXIOM side that made Z3
    /// reject the entire reflection block, silencing every axiom in the
    /// module (T0902). `RefinementReflectionRegistry::path_const_sort`
    /// applies the same rule to the declaration, over the same set of
    /// type names, because the two must spell one constant one way.
    ///
    /// The set is `variant_registry`, which the engine already fills
    /// for quantifier exhaustiveness — a second copy would be one more
    /// thing to keep in step.
    /// Report a qualified path that could not be resolved to a variant
    /// sort and is about to become an `Int` constant.
    ///
    /// The same name at two sorts in one Z3 context is what Z3 calls an
    /// "ambiguous constant reference", and it is invisible in the
    /// verdict — the goal is simply decided against constants carrying
    /// none of the type's facts.  Set `VERUM_TRACE_PATHSORT` to see
    /// which translator did it; the backtrace names the caller, which
    /// is the whole question when several translators share a context.
    fn trace_path_sort_fallback(key: &str) {
        if std::env::var("VERUM_TRACE_PATHSORT").is_ok() {
            eprintln!(
                "[pathsort] `{}` has no variant sort -> Int\n{}",
                key,
                std::backtrace::Backtrace::force_capture()
            );
        }
    }

    fn variant_path_sort(&self, segments: &[String]) -> Option<z3::Sort> {
        let head = segments.first()?;
        if segments.len() < 2 || !self.variant_registry.borrow().contains_key(head) {
            return None;
        }
        Some(Self::sort_from_name(&crate::solver_symbols::opaque_sort(
            head,
        )))
    }

    /// Register the SORT a value in scope carries, by name.
    pub fn register_value_sort(&self, value: &str, sort_name: &str) {
        self.value_sorts
            .borrow_mut()
            .insert(value.to_string(), sort_name.to_string());
    }

    /// Register the named type of a value in scope (a parameter of the
    /// obligation under proof).
    pub fn register_value_type(&self, value: &str, type_name: &str) {
        self.value_types
            .borrow_mut()
            .insert(value.to_string(), type_name.to_string());
    }

    /// The named type of a member-bearing expression: a registered
    /// value carries its declared type, a field carries the record's
    /// field type.
    fn member_type_name(&self, expr: &Expr) -> Option<String> {
        match &expr.kind {
            ExprKind::Path(p) => {
                let name = if matches!(
                    p.segments.as_slice(),
                    [verum_ast::PathSegment::SelfValue]
                ) {
                    "self"
                } else {
                    p.as_ident()?.as_str()
                };
                self.value_types.borrow().get(name).cloned()
            }
            ExprKind::Field { expr: obj, field } => {
                let t = self.member_type_name(obj)?;
                self.record_fields
                    .borrow()
                    .get(&t)?
                    .get(field.as_str())?
                    .1
                    .clone()
            }
            ExprKind::Paren(inner) => self.member_type_name(inner),
            _ => None,
        }
    }

    /// Translate `recv.field` as an application of the canonical
    /// projection symbol, when the receiver's record layout is known.
    ///
    /// The symbol name and sorts are byte-identical to what
    /// `expr_to_smtlib` emits for the same access, so a reflected
    /// definition and a goal mentioning the same field meet on one
    /// symbol instead of two.
    fn field_projection(&self, recv: &Expr, field_name: &str) -> Option<Dynamic> {
        let type_name = self.member_type_name(recv)?;
        let (field_sort, _) = self
            .record_fields
            .borrow()
            .get(&type_name)?
            .get(field_name)?
            .clone();
        let recv_dyn = self.translate_expr(recv).ok()?;
        // The domain is the receiver's ACTUAL sort, not the sort its
        // declared type would suggest. Assuming the latter is how this
        // produced an ill-typed application: `FuncDecl::apply` returns
        // a null AST for one, and the z3 wrapper unwraps it — an
        // abort, from inside a translator whose whole contract is to
        // refuse rather than to guess. Taking the sort from the value
        // makes the application well-typed by construction; the type
        // NAME still comes from the layout, so the symbol matches the
        // one the reflection side emits.
        let recv_sort = recv_dyn.get_sort();
        let ret_sort = match field_sort.as_str() {
            "Bool" => Sort::bool(),
            "Int" => Sort::int(),
            "Real" => Sort::real(),
            "String" => Sort::string(),
            other => Sort::uninterpreted(Symbol::String(other.to_string())),
        };
        let decl = FuncDecl::new(
            Symbol::String(crate::solver_symbols::projection(&type_name, field_name)),
            &[&recv_sort],
            &ret_sort,
        );
        Some(decl.apply(&[&recv_dyn]))
    }

    /// Register a variant type on the translator so quantifier
    /// translation emits exhaustiveness constraints for bound
    /// variables typed as that variant.
    pub fn register_variant_type(&self, type_name: &str, ctors: Vec<String>) {
        self.variant_registry
            .borrow_mut()
            .insert(type_name.to_string(), ctors);
    }

    /// Both coverage and distinctness must address the same nominal constants.
    pub(crate) fn variant_constants<'a>(
        type_name: &str,
        constructors: impl Iterator<Item = &'a str>,
    ) -> List<Dynamic> {
        let sort = Self::sort_from_name(&crate::solver_symbols::opaque_sort(type_name));
        constructors
            .map(|ctor| Dynamic::new_const(format!("path_{type_name}.{ctor}").as_str(), &sort))
            .collect()
    }

    /// If `ty` is a single-segment `TypeKind::Path` naming a
    /// registered variant, return the Bool expression
    /// `x == T.A || x == T.B || ...` for the bound variable
    /// `var_name`. Returns None when `ty` isn't a variant
    /// reference or no registry entry exists — caller should
    /// skip exhaustiveness in that case.
    pub fn build_variant_exhaustiveness(
        &self,
        ty: &verum_ast::ty::Type,
        bound_var: &Dynamic,
    ) -> Option<Bool> {
        let type_name = match &ty.kind {
            verum_ast::ty::TypeKind::Path(p) => p.as_ident()?.name.as_str().to_string(),
            _ => return None,
        };
        let ctors = self.variant_registry.borrow().get(&type_name)?.clone();
        if ctors.is_empty() {
            return None;
        }

        // Build x == path_T.A || x == path_T.B || ...
        //
        // EVERY constant here carries the type's own sort.  Built at
        // `Int` — as this was, for both the variable and the
        // constructors — the disjunction constrains a DIFFERENT `x`
        // than the quantifier binds, so the constraint was correct,
        // injected in the right place, and about the wrong object.
        //
        // It also put `path_Color.Red` into the context at two sorts
        // at once, the variant one from `translate_expr` and the `Int`
        // one from here.  Z3's own words for the result:
        //
        //     ambiguous constant reference, more than one constant
        //     with the same sort … to disambiguate path_Color.Red
        //
        // The bound variable arrives as the `Dynamic` the caller
        // actually quantifies over, so there is no second chance to
        // disagree about its sort (T1050).
        let constructors = Self::variant_constants(&type_name, ctors.iter().map(|name| name.as_str()));
        let equalities: List<Bool> = constructors.iter().map(|ctor| bound_var.eq(ctor)).collect();
        let refs: Vec<&Bool> = equalities.iter().collect();
        Some(Bool::or(&refs))
    }

    /// Resolve an SMT-LIB sort name to a Z3 `Sort` object.
    /// Anything not recognised becomes `Int` — matching what the
    /// reflection registry does when it has no better information.
    /// The Z3 sort a sort NAME denotes.
    ///
    /// The names come from `expr_to_smtlib::type_to_sort`, which is what
    /// writes them into a reflected function's defining axiom. When the
    /// two disagree, the same function is declared twice under
    /// different signatures and the axiom never bears on the goal —
    /// read verbatim out of a dumped query (T0901):
    ///
    /// ```text
    /// (declare-fun p_two (Verum!Box) Bool)   from the axiom
    /// (declare-fun p_two (Int) Bool)         from the goal
    /// ```
    fn sort_from_name(name: &str) -> z3::Sort {
        if name.starts_with("Verum!") {
            return z3::Sort::uninterpreted(z3::Symbol::String(name.to_string()));
        }
        match name {
            "Bool" => z3::Sort::bool(),
            "Real" => z3::Sort::real(),
            "String" => z3::Sort::string(),
            _ => z3::Sort::int(),
        }
    }

    /// Emit the length-additivity axiom for every `Concat` node in
    /// `expr`'s subtree. For `(xs ++ ys) ++ zs` this emits two
    /// axioms, one for the outer concat and one for the inner — so
    /// Z3 can reason about nested compositions like
    /// `len((xs ++ ys) ++ zs) == len(xs ++ (ys ++ zs))` without
    /// unfolding user-level append.
    ///
    /// In addition, when we see a 2-level concat (`(a ++ b) ++ c` or
    /// `a ++ (b ++ c)`), we queue the length-level associativity
    /// identity: `length_((a++b)++c) == length_(a++(b++c))` in the
    /// form of the transitive rewrite. Since both sides expand to
    /// `la + lb + lc` under the additivity axioms above, the
    /// linear-arithmetic solver closes associativity claims without
    /// a dedicated List theory.
    fn emit_concat_length_axioms(&self, expr: &Expr) {
        // Track which (whole) length keys we've already emitted an
        // axiom for inside this one walk so we never re-enter the
        // same subtree twice. Otherwise alt-grouping emission
        // recurses back into the original shape and the walk never
        // terminates.
        let mut seen: std::collections::HashSet<String> = std::collections::HashSet::new();
        self.emit_concat_length_axioms_inner(expr, &mut seen);
    }

    fn emit_concat_length_axioms_inner(
        &self,
        expr: &Expr,
        seen: &mut std::collections::HashSet<String>,
    ) {
        let stripped = strip_paren(expr);
        if let ExprKind::Binary {
            op: BinOp::Concat,
            left,
            right,
        } = &stripped.kind
        {
            let whole_len = length_key_for_expr(stripped);
            if !seen.insert(whole_len.clone()) {
                return;
            }
            let left_len = length_key_for_expr(left);
            let right_len = length_key_for_expr(right);
            let w = self.length_constant(&whole_len);
            let l = self.length_constant(&left_len);
            let r = self.length_constant(&right_len);
            self.record_length_fact(w.eq(&(l + r)));

            // Descend into both operands — nested concat needs the
            // inner axioms visible to the solver too.
            self.emit_concat_length_axioms_inner(left, seen);
            self.emit_concat_length_axioms_inner(right, seen);

            // Associativity at the length level: for `(a ++ b) ++ c`
            // also emit axioms for `a ++ (b ++ c)`. Because both
            // groupings reduce to `la + lb + lc` under the direct
            // additivity axioms, Z3's linear arithmetic unifies
            // them at the length level — no explicit concat-assoc
            // axiom needed.
            self.emit_concat_length_alt_grouping(left, right, expr.span, seen);
        }
    }

    /// A match contributes to a proof only when every arm has a sound test.
    /// A dropped arm, an unconditional guard or a free payload name can all
    /// turn a false proposition into a tautology.
    fn translate_match(
        &self,
        scrutinee: &Expr,
        arms: &List<verum_ast::pattern::MatchArm>,
    ) -> Result<Dynamic, TranslationError> {
        use verum_ast::PathSegment;
        use verum_common::Set;

        let unsupported = |reason: &str| TranslationError::UnsupportedExpr(reason.to_text());
        let subject = match self.translate_expr(scrutinee) {
            Ok(s) => s,
            Err(orig_err) => {
                // If every arm matches `Maybe.{Some,None}` or `Result.{Ok,Err}`
                // (plus optional wildcard), an opaque scrutinee such as
                // `self.out_edges_ref(v)` can soundly be modeled as a canonical
                // uninterpreted constant of sort `Verum!Maybe` / `Verum!Result`,
                // forcing BOTH branches to satisfy the postcondition.
                let mut seen_maybe = false;
                let mut seen_result = false;
                for arm in arms {
                    let mut p = &arm.pattern;
                    while let PatternKind::Paren(inner) = &p.kind {
                        p = inner;
                    }
                    if let PatternKind::Variant { path, .. } = &p.kind {
                        match path.segments.as_slice() {
                            [PathSegment::Name(o), PathSegment::Name(c)]
                                if o.as_str() == "Maybe"
                                    && matches!(c.as_str(), "Some" | "None") =>
                            {
                                seen_maybe = true;
                            }
                            [PathSegment::Name(c)] if matches!(c.as_str(), "Some" | "None") => {
                                seen_maybe = true;
                            }
                            [PathSegment::Name(o), PathSegment::Name(c)]
                                if o.as_str() == "Result"
                                    && matches!(c.as_str(), "Ok" | "Err") =>
                            {
                                seen_result = true;
                            }
                            [PathSegment::Name(c)] if matches!(c.as_str(), "Ok" | "Err") => {
                                seen_result = true;
                            }
                            _ => {}
                        }
                    }
                }
                let sort_name = if seen_maybe && !seen_result {
                    Some("Verum!Maybe")
                } else if seen_result && !seen_maybe {
                    Some("Verum!Result")
                } else {
                    None
                };
                match sort_name {
                    Some(sn) => {
                        let key = format!(
                            "match_subj_{}",
                            verum_ast::pretty::format_expr(strip_paren(scrutinee))
                        );
                        let sort = Sort::uninterpreted(Symbol::String(sn.to_string()));
                        z3::FuncDecl::new(key.as_str(), &[], &sort).apply(&[])
                    }
                    None => return Err(orig_err),
                }
            }
        };
        let mut tests = List::with_capacity(arms.len());
        let mut booleans = [false; 2];
        let mut maybe_arms = [false; 2]; // [Some, None]
        let mut result_arms = [false; 2]; // [Ok, Err]
        let mut constructors = Set::new();
        let mut variant_type = None;
        let mut has_default = false;

        // Validate before translating any arm body. In particular, never
        // resolve a binder against a homonymous outer hypothesis.
        for arm in arms {
            if arm.guard.is_some() {
                return Err(unsupported("guarded match arm requires checked guard semantics"));
            }
            if arm.with_clause.is_some() {
                return Err(unsupported("match arm with dependent obligations"));
            }
            let mut pattern = &arm.pattern;
            while let PatternKind::Paren(inner) = &pattern.kind {
                pattern = inner;
            }
            // Exhaustive discriminant encoding for `Maybe.Some(x)` / `Maybe.None`
            // and `Result.Ok(x)` / `Result.Err(e)` when bound payload names do not
            // shadow outer bindings (preventing hypothesis capture).
            if let PatternKind::Variant { path, data } = &pattern.kind {
                let ctor_pair = match path.segments.as_slice() {
                    [PathSegment::Name(owner), PathSegment::Name(ctor)] => {
                        Some((owner.as_str(), ctor.as_str()))
                    }
                    [PathSegment::Name(ctor)]
                        if matches!(ctor.as_str(), "Some" | "None" | "Ok" | "Err") =>
                    {
                        let owner = if matches!(ctor.as_str(), "Some" | "None") {
                            "Maybe"
                        } else {
                            "Result"
                        };
                        Some((owner, ctor.as_str()))
                    }
                    _ => None,
                };
                if let Some((owner @ ("Maybe" | "Result"), ctor)) = ctor_pair {
                    let payload_ok = match (ctor, data) {
                        ("None", None) => true,
                        ("Some" | "Ok" | "Err", Some(verum_ast::pattern::VariantPatternData::Tuple(pats)))
                            if pats.len() == 1 =>
                        {
                            match &pats[0].kind {
                                PatternKind::Wildcard => true,
                                PatternKind::Ident { name, subpattern: None, .. } => {
                                    !self.bindings.contains_key(&name.name)
                                }
                                _ => false,
                            }
                        }
                        _ => false,
                    };
                    if payload_ok {
                        let subj_sort = subject.get_sort();
                        let bool_sort = Sort::bool();
                        let pred_name = match (owner, ctor) {
                            ("Maybe", "Some") => {
                                maybe_arms[0] = true;
                                "is_some"
                            }
                            ("Maybe", "None") => {
                                maybe_arms[1] = true;
                                "is_none"
                            }
                            ("Result", "Ok") => {
                                result_arms[0] = true;
                                "is_ok"
                            }
                            ("Result", "Err") => {
                                result_arms[1] = true;
                                "is_err"
                            }
                            _ => unreachable!(),
                        };
                        let pred = FuncDecl::new(pred_name, &[&subj_sort], &bool_sort);
                        let test_bool = pred
                            .apply(&[&subject])
                            .as_bool()
                            .ok_or_else(|| unsupported("discriminant predicate is not boolean"))?;
                        if owner == "Maybe" {
                            let some_f = FuncDecl::new("is_some", &[&subj_sort], &bool_sort);
                            let none_f = FuncDecl::new("is_none", &[&subj_sort], &bool_sort);
                            if let (Some(sb), Some(nb)) = (
                                some_f.apply(&[&subject]).as_bool(),
                                none_f.apply(&[&subject]).as_bool(),
                            ) {
                                self.pending_axioms.borrow_mut().push(sb.iff(&nb.not()));
                            }
                        } else {
                            let ok_f = FuncDecl::new("is_ok", &[&subj_sort], &bool_sort);
                            let err_f = FuncDecl::new("is_err", &[&subj_sort], &bool_sort);
                            if let (Some(ob), Some(eb)) = (
                                ok_f.apply(&[&subject]).as_bool(),
                                err_f.apply(&[&subject]).as_bool(),
                            ) {
                                self.pending_axioms.borrow_mut().push(ob.iff(&eb.not()));
                            }
                        }
                        tests.push(Some(test_bool));
                        continue;
                    }
                }
            }
            let key = match &pattern.kind {
                PatternKind::Wildcard => {
                    has_default = true;
                    tests.push(None);
                    continue;
                }
                PatternKind::Ident { .. } => {
                    return Err(unsupported("match binding requires lexical scope"));
                }
                PatternKind::Literal(literal) => {
                    match &literal.kind {
                        LiteralKind::Bool(value) => booleans[usize::from(*value)] = true,
                        LiteralKind::Int(_) => {}
                        _ => return Err(unsupported("match literal without an exact SMT encoding")),
                    }
                    self.translate_literal(literal)?
                }
                PatternKind::Variant { data: Some(_), .. } => {
                    return Err(unsupported("match payload requires a checked projection"));
                }
                PatternKind::Variant { path, data: None }
                | PatternKind::Record { path, .. } => {
                    if let PatternKind::Record { fields, rest, .. } = &pattern.kind {
                        if !fields.is_empty() || *rest {
                            return Err(unsupported("record match requires checked field projections"));
                        }
                    }
                    let [PathSegment::Name(owner), PathSegment::Name(ctor)] = path.segments.as_slice() else {
                        return Err(unsupported("match variant requires a qualified constructor"));
                    };
                    let owner = owner.as_str();
                    let ctor = ctor.as_str();
                    let registered = self.variant_registry.borrow();
                    let Some(known) = registered.get(owner) else {
                        return Err(unsupported("match variant type is not registered"));
                    };
                    if !known.iter().any(|name| name == ctor) {
                        return Err(unsupported("match constructor is not registered for this type"));
                    }
                    let sort = Self::sort_from_name(&crate::solver_symbols::opaque_sort(owner));
                    if subject.get_sort() != sort {
                        return Err(unsupported("match variant does not belong to the scrutinee type"));
                    }
                    variant_type = Some(owner);
                    constructors.insert(ctor);
                    self.translate_expr(&Expr::new(ExprKind::Path(path.clone()), pattern.span))?
                }
                _ => return Err(unsupported("match pattern without an exact SMT encoding")),
            };
            let test = subject.safe_eq(&key).map_err(|_| {
                TranslationError::TypeMismatch("match pattern and scrutinee have different sorts".to_text())
            })?;
            tests.push(Some(test));
        }

        // A refutable last arm is a valid default only after coverage has
        // been established for the exact sort of the scrutinee.
        let exhaustive_variant = variant_type.is_some_and(|owner| {
            self.variant_registry.borrow().get(owner).is_some_and(|known| {
                !known.is_empty() && known.iter().all(|ctor| constructors.contains(&ctor.as_str()))
            })
        });
        if !has_default
            && booleans != [true, true]
            && maybe_arms != [true, true]
            && result_arms != [true, true]
            && !exhaustive_variant
        {
            return Err(unsupported("match arms are not known to be exhaustive"));
        }
        let mut chain: Option<Dynamic> = None;
        for (arm, test) in arms.iter().zip(tests.iter()).rev() {
            let body = self.translate_expr(&arm.body)?;
            if let Some(fallback) = &chain {
                if body.get_sort() != fallback.get_sort() {
                    return Err(TranslationError::TypeMismatch(
                        "match arms have different sorts".to_text(),
                    ));
                }
            }
            chain = Some(match (test, chain) {
                (Some(condition), Some(fallback)) => condition.ite(&body, &fallback),
                _ => body,
            });
        }
        chain.ok_or_else(|| unsupported("match with no arms"))
    }

    /// If `expr` is a single-segment path like `xs`, return the Int
    /// constant the default translator would emit for it. Returns
    /// None for any more complex shape — for those the caller
    /// should not attempt value-level concat-identity axiomatisation.
    fn path_ident_as_int(&self, expr: &Expr) -> Option<Int> {
        let stripped = strip_paren(expr);
        if let ExprKind::Path(p) = &stripped.kind {
            if let Some(id) = p.as_ident() {
                return Some(Int::new_const(id.as_str()));
            }
        }
        None
    }

    /// Walk the subtree looking for `ExprKind::Array(ArrayExpr::List(xs))`
    /// nodes and queue `length_<pretty> == xs.len()` axioms. This is
    /// what lets `len([]) == 0`, `len([1,2,3]) == 3`, and by
    /// transitivity `len([] ++ xs) == len(xs)` close through pure
    /// linear arithmetic. Descends through Paren and Concat so the
    /// walker doesn't miss `xs ++ []` literals nested inside larger
    /// expressions.
    fn emit_array_literal_length_axioms(&self, expr: &Expr) {
        let stripped = strip_paren(expr);
        match &stripped.kind {
            ExprKind::Array(verum_ast::expr::ArrayExpr::List(xs)) => {
                let key = length_key_for_expr(stripped);
                let len_sym = self.length_constant(&key);
                let n = Int::from_i64(xs.len() as i64);
                self.record_length_fact(len_sym.eq(&n));
            }
            ExprKind::Binary {
                op: BinOp::Concat,
                left,
                right,
            } => {
                self.emit_array_literal_length_axioms(left);
                self.emit_array_literal_length_axioms(right);
            }
            _ => {}
        }
    }

    /// Given a concat `left ++ right`, enumerate neighbour groupings
    /// and emit their length axioms. `seen` is shared across the
    /// whole walk so each distinct grouping is emitted at most once.
    fn emit_concat_length_alt_grouping(
        &self,
        left: &Expr,
        right: &Expr,
        span: verum_common::span::Span,
        seen: &mut std::collections::HashSet<String>,
    ) {
        // Case: `(a ++ b) ++ c` — regroup as `a ++ (b ++ c)`.
        if let ExprKind::Binary {
            op: BinOp::Concat,
            left: a,
            right: b,
        } = &strip_paren(left).kind
        {
            let alt_inner = Expr::new(
                ExprKind::Binary {
                    op: BinOp::Concat,
                    left: Box::new((**b).clone()),
                    right: Box::new(right.clone()),
                },
                span,
            );
            let alt = Expr::new(
                ExprKind::Binary {
                    op: BinOp::Concat,
                    left: Box::new((**a).clone()),
                    right: Box::new(alt_inner),
                },
                span,
            );
            self.emit_concat_length_axioms_inner(&alt, seen);
        }
        // Case: `a ++ (b ++ c)` — regroup as `(a ++ b) ++ c`.
        if let ExprKind::Binary {
            op: BinOp::Concat,
            left: b,
            right: c,
        } = &strip_paren(right).kind
        {
            let alt_inner = Expr::new(
                ExprKind::Binary {
                    op: BinOp::Concat,
                    left: Box::new(left.clone()),
                    right: Box::new((**b).clone()),
                },
                span,
            );
            let alt = Expr::new(
                ExprKind::Binary {
                    op: BinOp::Concat,
                    left: Box::new(alt_inner),
                    right: Box::new((**c).clone()),
                },
                span,
            );
            self.emit_concat_length_axioms_inner(&alt, seen);
        }
    }

    /// Get the current configuration.
    pub fn config(&self) -> &TranslationConfig {
        &self.config
    }

    /// Check if precise floats mode is enabled.
    pub fn uses_precise_floats(&self) -> bool {
        self.config.precise_floats
    }

    /// Get the default Z3 rounding mode based on configuration.
    fn get_rounding_mode(&self) -> RoundingMode {
        self.config.default_rounding_mode.to_z3_rounding_mode()
    }

    /// Get the Z3 sort for float types based on configuration.
    fn get_float_sort(&self) -> Sort {
        if self.config.precise_floats {
            self.config.float_precision.to_z3_sort()
        } else {
            Sort::real()
        }
    }

    fn named_float_precision(&self, name: &str) -> FloatPrecision {
        match wkt_type_names::numeric_bit_width(name) {
            Some(32) => FloatPrecision::Float32,
            Some(64) if name != wkt_type_names::FLOAT => FloatPrecision::Float64,
            _ => self.config.float_precision,
        }
    }

    fn named_float_sort(&self, name: &str) -> Sort {
        if self.config.precise_floats {
            self.named_float_precision(name).to_z3_sort()
        } else {
            Sort::real()
        }
    }

    fn translate_float_literal(
        &self,
        value: f64,
        precision: FloatPrecision,
    ) -> Result<Dynamic, TranslationError> {
        if self.config.precise_floats {
            let fp = match precision {
                FloatPrecision::Float32 => Float::from_f32(value as f32),
                FloatPrecision::Float64 => Float::from_f64(value),
            };
            Ok(Dynamic::from_ast(&fp))
        } else {
            let value = match precision {
                FloatPrecision::Float32 => f64::from(value as f32),
                FloatPrecision::Float64 => value,
            };
            Ok(Dynamic::from_ast(&exact_real(value)?))
        }
    }

    /// Bind a variable to a Z3 expression.
    ///
    /// This allows refinement predicates to reference variables by name.
    /// The special variable `it` is commonly used in refinement types.
    pub fn bind(&mut self, name: Text, value: Dynamic) {
        self.bindings.insert(name, value);
    }

    /// Get a bound variable.
    pub fn get(&self, name: &str) -> Maybe<&Dynamic> {
        self.bindings.get(&name.to_text())
    }

    /// Unbind a variable.
    pub fn unbind(&mut self, name: &str) -> Maybe<Dynamic> {
        self.bindings.remove(&name.to_text())
    }

    /// Check if a variable is bound.
    pub fn contains(&self, name: &str) -> bool {
        self.bindings.contains_key(&name.to_text())
    }

    /// Get the context reference.
    pub fn context(&self) -> &'ctx Context {
        self.context
    }

    /// Get all binding names.
    ///
    /// Returns an iterator over all currently bound variable names.
    /// This is useful for cloning translator state in dependent type checking.
    pub fn binding_names(&self) -> impl Iterator<Item = Text> + '_ {
        self.bindings.keys().cloned()
    }

    /// Get all bindings as an iterator.
    ///
    /// Returns an iterator over (name, value) pairs for all bindings.
    pub fn bindings_iter(&self) -> impl Iterator<Item = (&Text, &Dynamic)> {
        self.bindings.iter()
    }

    /// Get the number of bound variables.
    pub fn binding_count(&self) -> usize {
        self.bindings.len()
    }

    /// Clear all bindings.
    ///
    /// Removes all variable bindings, returning the translator to an empty state.
    pub fn clear_bindings(&mut self) {
        self.bindings.clear();
    }

    /// Translate an Verum expression to Z3.
    ///
    /// This is the main entry point for expression translation.
    /// It recursively translates the expression tree into Z3 AST nodes.
    /// Translate an expression but force identifier-heads to the Bool
    /// sort. Used by propositional operator translation so that a bare
    /// `P && Q` with no inferred types encodes as two fresh Bool
    /// constants rather than running aground on the Int-default.
    fn translate_expr_as_bool(&self, expr: &Expr) -> Result<Bool, TranslationError> {
        match &expr.kind {
            ExprKind::Path(path) => {
                if let Some(ident) = path.as_ident() {
                    let name = ident.as_str();
                    if let Maybe::Some(var) = self.bindings.get(&name.to_text()) {
                        if let Some(b) = var.as_bool() {
                            return Ok(b);
                        }
                    }
                    match name {
                        "true" | "True" => return Ok(Bool::from_bool(true)),
                        "false" | "False" => return Ok(Bool::from_bool(false)),
                        _ => {}
                    }
                    return Ok(Bool::new_const(name));
                }
                // Fall through for non-ident paths — let the regular
                // translator try (e.g. qualified paths), then cast.
                let d = self.translate_expr(expr)?;
                d.as_bool().ok_or_else(|| {
                    TranslationError::TypeMismatch(Text::from(format!(
                        "expected Bool but got non-boolean path: {:?}",
                        path
                    )))
                })
            }
            ExprKind::Paren(inner) => self.translate_expr_as_bool(inner),
            _ => {
                // For everything else, go through the normal translator
                // and demand the result be Bool.
                let d = self.translate_expr(expr)?;
                d.as_bool().ok_or_else(|| {
                    TranslationError::TypeMismatch(Text::from("expected boolean expression"))
                })
            }
        }
    }

    pub fn translate_expr(&self, expr: &Expr) -> Result<Dynamic, TranslationError> {
        match &expr.kind {
            ExprKind::Literal(lit) => self.translate_literal(lit),

            ExprKind::Path(path) => {
                // A single-segment `PathSegment::SelfValue` is the AST
                // shape of the `self` binder used in refinement
                // predicates (`Int { self > 0 }`). The refinement check
                // flows such predicates through `verify_refinement`,
                // which binds the value under the conventional name
                // `"it"`. Map `self` to that binding so the predicate
                // translates against the correct Z3 symbol instead of
                // tripping the "unsupported path" error below. If no
                // `it` binding exists, fall back to a fresh `self` Int
                // const — safe because in that context the refinement
                // isn't tied to any particular value.
                if path.segments.len() == 1 {
                    if matches!(&path.segments[0], verum_ast::PathSegment::SelfValue) {
                        if let Maybe::Some(var) = self.bindings.get(&"it".to_text()) {
                            return Ok(var.clone());
                        }
                        if let Maybe::Some(var) = self.bindings.get(&"self".to_text()) {
                            return Ok(var.clone());
                        }
                        let int_var = Int::new_const("self");
                        return Ok(Dynamic::from_ast(&int_var));
                    }
                }
                // Handle simple identifiers and 'it' for refinement predicates
                if let Some(ident) = path.as_ident() {
                    let name = ident.as_str();

                    // Check if it's a bound variable
                    if let Maybe::Some(var) = self.bindings.get(&name.to_text()) {
                        return Ok(var.clone());
                    }

                    // Check for boolean constants. Both casings are
                    // accepted: `true`/`false` is the Verum keyword form,
                    // `True`/`False` appears in prop-logic contexts mirrored
                    // from mainstream proof assistants and in imported
                    // stdlib names; the translator treats them as
                    // interchangeable Z3 Bool literals rather than fresh
                    // uninterpreted Int constants.
                    match name {
                        "true" | "True" => {
                            let bool_val = Bool::from_bool(true);
                            return Ok(Dynamic::from_ast(&bool_val));
                        }
                        "false" | "False" => {
                            let bool_val = Bool::from_bool(false);
                            return Ok(Dynamic::from_ast(&bool_val));
                        }
                        // IEEE-754 floating-point sentinels in Real mode:
                        // `NAN` satisfies `is_nan(NAN)` (so `it != it` holds on
                        // NaN returns, while contracts omitting `it != it`
                        // still reject returning `NAN`). `INFINITY` and
                        // `NEG_INFINITY` are non-NaN signed extremes.
                        "NAN" => {
                            let nan = Real::new_const("NAN");
                            self.pending_axioms
                                .borrow_mut()
                                .push(self.real_is_nan_app(&nan));
                            return Ok(Dynamic::from_ast(&nan));
                        }
                        "INFINITY" => {
                            let inf = Real::new_const("INFINITY");
                            let bound = Real::from_rational(1_000_000_000, 1);
                            let mut axioms = self.pending_axioms.borrow_mut();
                            axioms.push(inf.ge(&bound));
                            axioms.push(self.real_is_nan_app(&inf).not());
                            return Ok(Dynamic::from_ast(&inf));
                        }
                        "NEG_INFINITY" => {
                            let ninf = Real::new_const("NEG_INFINITY");
                            let bound = Real::from_rational(-1_000_000_000, 1);
                            let mut axioms = self.pending_axioms.borrow_mut();
                            axioms.push(ninf.le(&bound));
                            axioms.push(self.real_is_nan_app(&ninf).not());
                            return Ok(Dynamic::from_ast(&ninf));
                        }
                        _ => {}
                    }

                    // A value whose sort this obligation registered gets
                    // THAT sort. Every variable used to be an Int, so a
                    // goal applied a function declared over `Verum!Box`
                    // to an Int and Z3 aborted the process (T0901).
                    if let Some(sort_name) = self.value_sorts.borrow().get(name).cloned() {
                        let sort = Self::sort_from_name(&sort_name);
                        return Ok(z3::ast::Dynamic::new_const(name, &sort));
                    }
                    let int_var = Int::new_const(name);
                    Ok(Dynamic::from_ast(&int_var))
                } else {
                    // Multi-segment path like `Color.Red`. Encode
                    // as a uninterpreted Int keyed by the joined
                    // segment names — span-insensitive, so the
                    // same path across call sites and axiom sites
                    // denotes the same Z3 constant. This is what
                    // makes variant-constructor references
                    // (`Color.Red`, `Result.Ok`, …) unifiable
                    // with the disjointness axioms the verifier
                    // pre-asserts on the solver.
                    let segs: Vec<String> = path
                        .segments
                        .iter()
                        .map(|s| match s {
                            verum_ast::PathSegment::Name(id) => id.name.as_str().to_string(),
                            verum_ast::PathSegment::SelfValue => "self".to_string(),
                            verum_ast::PathSegment::Super => "super".to_string(),
                            verum_ast::PathSegment::Cog => "cog".to_string(),
                            verum_ast::PathSegment::Relative => ".".to_string(),
                        })
                        .collect();
                    let key = format!("path_{}", segs.join("."));
                    if segs.len() == 2 && segs[0] == "Maybe" && segs[1] == "None" {
                        return Ok(self.translate_maybe_none_ctor());
                    }
                    if let Some(sort) = self.variant_path_sort(&segs) {
                        return Ok(z3::ast::Dynamic::new_const(key.as_str(), &sort));
                    }
                    Self::trace_path_sort_fallback(key.as_str());
                    let int_var = Int::new_const(key.as_str());
                    Ok(Dynamic::from_ast(&int_var))
                }
            }

            ExprKind::Binary { op, left, right } => self.translate_binary_op(*op, left, right),

            ExprKind::Unary { op, expr } => self.translate_unary_op(*op, expr),

            ExprKind::Call { func, args, .. } => self.translate_call(func, args),

            ExprKind::Paren(inner) => self.translate_expr(inner),

            ExprKind::Field { expr, field } => {
                // Handle field access like vec.length
                let field_name = field.as_str();

                match field_name {
                    "length" | "len" | "size" => {
                        // Span-insensitive canonical key so `xs.len`
                        // produces the same Z3 symbol whenever it is
                        // referenced.
                        let base_name = format!("length_{}", verum_ast::pretty::format_expr(expr));
                        let int_var = self.length_constant(&base_name);
                        self.emit_concat_length_axioms(expr);
                        self.emit_array_literal_length_axioms(expr);
                        Ok(Dynamic::from_ast(&int_var))
                    }
                    _ => {
                        // Distinguish two syntactic-identical cases:
                        //

                        //  (a) variant-constructor reference:
                        //  `Color.Red` where `Color` is a
                        //  declared variant type — this should
                        //  canonicalise to the same Z3 symbol
                        //  that the module's variant-
                        //  disjointness axioms use.
                        //

                        //  (b) record-field access:
                        //  `p.x` where `p` is a record value.
                        //

                        // The AST distinguishes them only at the
                        // *receiver* position: case (a) has a bare
                        // Path, case (b) has a Path that was bound
                        // as a value. Without a type-layer signal
                        // here we can't tell them apart fully, but
                        // we can apply a syntactic heuristic: if
                        // the receiver is a single-segment Path
                        // whose first character is uppercase — the
                        // Verum convention for type names — route
                        // as a qualified-path reference (`path_T.X`),
                        // matching the variant-axiom naming scheme.
                        //

                        // This means `p.x` where `p` starts with a
                        // lower-case letter still goes through the
                        // record-field path (same keys as before);
                        // `Color.Red` routes through the path
                        // scheme and unifies with disjointness.
                        let receiver_stripped = strip_paren(expr);
                        let is_type_qualified = matches!(
                            &receiver_stripped.kind,
                            ExprKind::Path(p)
                                if p.segments.len() == 1
                                && matches!(
                                    &p.segments[0],
                                    verum_ast::PathSegment::Name(id)
                                    if id.name.as_str()
                                        .chars()
                                        .next()
                                        .map(|c| c.is_uppercase())
                                        .unwrap_or(false)
                                )
                        );
                        if is_type_qualified {
                            let type_name = match &receiver_stripped.kind {
                                ExprKind::Path(p) => match &p.segments[0] {
                                    verum_ast::PathSegment::Name(id) => {
                                        id.name.as_str().to_string()
                                    }
                                    _ => String::new(),
                                },
                                _ => String::new(),
                            };
                            // A primitive's limit constant has a VALUE, and
                            // the language knows it. Translating `Int.MAX`
                            // to a free symbol let the solver choose a
                            // negative model for it and report a violation
                            // on code that returns it under a `>= 0`
                            // refinement — a false red produced entirely by
                            // the translation.
                            if let Some(v) = wkt_type_names::integer_limit(&type_name, field_name) {
                                let limit = exact_integer(&verum_ast::IntLit::new(v));
                                return Ok(Dynamic::from_ast(&limit));
                            }
                            if let Some(f) = wkt_type_names::float_constant(&type_name, field_name) {
                                return self.translate_float_literal(
                                    f,
                                    self.named_float_precision(&type_name),
                                );
                            }
                            // The same constant the Path arm builds, and
                            // it takes its sort from the same authority:
                            // `Color.Red` parses as a FIELD here and as a
                            // PATH there depending on the surrounding
                            // expression, and a constant whose sort
                            // depends on how it was parsed is two
                            // constants.
                            let key = format!("path_{}.{}", type_name, field_name);
                            if type_name == "Maybe" && field_name == "None" {
                                return Ok(self.translate_maybe_none_ctor());
                            }
                            let segs = vec![type_name.clone(), field_name.to_string()];
                            if let Some(sort) = self.variant_path_sort(&segs) {
                                return Ok(z3::ast::Dynamic::new_const(key.as_str(), &sort));
                            }
                            Self::trace_path_sort_fallback(key.as_str());
                            let int_var = Int::new_const(key.as_str());
                            return Ok(Dynamic::from_ast(&int_var));
                        }
                        // Regular record-field access. When the
                        // receiver's layout is registered, this is a
                        // projection at the field's DECLARED sort,
                        // named exactly as the reflection translator
                        // names it. The legacy Int constant below is
                        // the fallback for a receiver whose type the
                        // obligation never declared — it cannot know
                        // the sort, and guessing Int there is what
                        // made a Bool field unusable as a proposition.
                        if let Some(projected) = self.field_projection(receiver_stripped, field_name)
                        {
                            return Ok(projected);
                        }
                        let key = format!(
                            "field_{}__{}",
                            verum_ast::pretty::format_expr(receiver_stripped),
                            field_name
                        );
                        let int_var = Int::new_const(key.as_str());
                        Ok(Dynamic::from_ast(&int_var))
                    }
                }
            }

            ExprKind::MethodCall {
                receiver,
                method,
                args,
                ..
            } => {
                // Handle method calls like vec.len()
                let method_name = method.as_str();

                match method_name {
                    "len" | "length" | "size" | "count" if args.is_empty() => {
                        // Same span-insensitivity fix as the field-
                        // access arm above.
                        let base_name =
                            format!("length_{}", verum_ast::pretty::format_expr(receiver));
                        let int_var = self.length_constant(&base_name);
                        self.emit_concat_length_axioms(receiver);
                        self.emit_array_literal_length_axioms(receiver);
                        Ok(Dynamic::from_ast(&int_var))
                    }

                    // Array / map read: arr.at(i) / arr.get(i)
                    // Encoded as a uninterpreted `Int` keyed on
                    // `<receiver>_at_<index>`, with `<receiver>` the
                    // pretty-printed surface of the *whole* receiver
                    // expression. Two mentions of `arr.at(i)` with
                    // the same receiver and index produce the same
                    // Z3 symbol; paired with the read-through axiom
                    // queued in the `update` / `insert` arm below,
                    // this closes `ensures arr.update(i, v).at(i) == v`
                    // and similar maps of the update/get contract.
                    "at" | "get" if args.len() == 1 => {
                        // Recursively translate the receiver. For
                        // `arr.update(i, v).at(i)` the receiver is
                        // itself a `MethodCall{update}` that queues
                        // the read-through axiom — we must call
                        // `translate_expr` on it so the axiom fires,
                        // otherwise the `.at(i)` Z3 symbol has no
                        // binding and Z3 treats it as unconstrained.
                        let _ = self.translate_expr(receiver);
                        let key = format!(
                            "atget_{}_{}",
                            verum_ast::pretty::format_expr(strip_paren(receiver)),
                            verum_ast::pretty::format_expr(strip_paren(&args[0]))
                        );
                        let int_var = Int::new_const(key.as_str());
                        Ok(Dynamic::from_ast(&int_var))
                    }

                    // Array / map write: arr.update(i, v) /
                    //  map.insert(i, v)
                    // The whole `MethodCall` AST would pretty-print
                    // to something like `arr.update(i, v)`. That
                    // exact string is the key both `.at(i)` on this
                    // result and we use here must agree on, so we
                    // compose it via the surface-printer and use the
                    // result uniformly.
                    "update" | "insert" | "set" if args.len() == 2 => {
                        // Build a MethodCall expression matching `expr`
                        // exactly and pretty-print it. That's the
                        // shape `.at()` will see when translating
                        // the chained `.at(i)` call below.
                        let whole_ast = Expr::new(
                            ExprKind::MethodCall {
                                receiver: verum_common::Heap::new(receiver.as_ref().clone()),
                                method: method.clone(),
                                type_args: List::new(),
                                args: args.clone(),
                            },
                            receiver.span,
                        );
                        let whole_pretty = verum_ast::pretty::format_expr(&whole_ast);
                        // Queue the axiom `atget_{whole}_{i} == v`.
                        if let Ok(v_dyn) = self.translate_expr(&args[1]) {
                            if let Some(v_int) = v_dyn.as_int() {
                                let at_key = format!(
                                    "atget_{}_{}",
                                    whole_pretty,
                                    verum_ast::pretty::format_expr(strip_paren(&args[0]))
                                );
                                let at_var = Int::new_const(at_key.as_str());
                                self.pending_axioms.borrow_mut().push(at_var.eq(&v_int));
                            }
                        }
                        // The value of the update expression itself is
                        // an opaque Int, keyed by the pretty form so
                        // two occurrences share a Z3 symbol.
                        let updated_var =
                            Int::new_const(format!("arrval_{}", whole_pretty).as_str());
                        Ok(Dynamic::from_ast(&updated_var))
                    }

                    // Result / Maybe discriminant predicates. Paired with
                    // constructor axioms queued by `Result.Ok` / `Result.Err`
                    // / `Maybe.Some` / `Maybe.None`, this discharges
                    // `ensures result.is_ok() => P` without assuming it.
                    "is_ok" | "is_err" | "is_some" | "is_none" if args.is_empty() => {
                        let recv = self.translate_expr(receiver)?;
                        let sort = recv.get_sort();
                        let bool_sort = Sort::bool();
                        let pred = FuncDecl::new(method_name, &[&sort], &bool_sort);
                        let app = pred.apply(&[&recv]);
                        if matches!(method_name, "is_ok" | "is_err") {
                            let ok_f = FuncDecl::new("is_ok", &[&sort], &bool_sort);
                            let err_f = FuncDecl::new("is_err", &[&sort], &bool_sort);
                            if let (Some(ok_b), Some(err_b)) = (
                                ok_f.apply(&[&recv]).as_bool(),
                                err_f.apply(&[&recv]).as_bool(),
                            ) {
                                self.pending_axioms
                                    .borrow_mut()
                                    .push(ok_b.iff(&err_b.not()));
                            }
                        } else {
                            let some_f = FuncDecl::new("is_some", &[&sort], &bool_sort);
                            let none_f = FuncDecl::new("is_none", &[&sort], &bool_sort);
                            if let (Some(some_b), Some(none_b)) = (
                                some_f.apply(&[&recv]).as_bool(),
                                none_f.apply(&[&recv]).as_bool(),
                            ) {
                                self.pending_axioms
                                    .borrow_mut()
                                    .push(some_b.iff(&none_b.not()));
                            }
                        }
                        Ok(app)
                    }

                    "to_text" if args.is_empty() => {
                        let recv = self.translate_expr(receiver)?;
                        if recv.as_string().is_some() {
                            return Ok(recv);
                        }
                        Err(TranslationError::UnsupportedFunction(Text::from(
                            "method: to_text",
                        )))
                    }

                    // Qualified Result / Maybe constructor calls parsed as
                    // `MethodCall` (e.g. `Result.Ok(())`, `Result.Err(err)`).
                    "Ok" | "Err" | "Some"
                        if args.len() == 1
                            && matches!(
                                &receiver.kind,
                                ExprKind::Path(p)
                                    if p.as_ident().is_some_and(|id| {
                                        (id.as_str() == "Result"
                                            && matches!(method_name, "Ok" | "Err"))
                                            || (id.as_str() == "Maybe" && method_name == "Some")
                                    })
                            ) =>
                    {
                        Ok(self.translate_result_or_maybe_ctor(method_name, &args[0]))
                    }

                    _ => Err(TranslationError::UnsupportedFunction(Text::from(format!(
                        "method: {}",
                        method_name
                    )))),
                }
            }

            // If-then-else expression: translated to Z3 ite
            ExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => self.translate_if(condition, then_branch, else_branch),

            // Index expressions for array access
            ExprKind::Index { expr, index } => self.translate_index(expr, index),

            // Cast expressions - extract the inner expression
            ExprKind::Cast { expr, .. } => self.translate_expr(expr),

            // Tuple expressions - create Z3 datatype tuples
            ExprKind::Tuple(exprs) => self.translate_tuple(exprs),

            // Match expressions — translate to an ite-chain. For
            //

            //  match x {
            //  pat₁ => body₁,
            //  pat₂ => body₂,
            //  _ => bodyₙ,
            //  }
            //

            // we emit `ite(x == pat₁_expr, body₁,
            //  ite(x == pat₂_expr, body₂, bodyₙ))`.
            // Patterns that translate to expressions are: Literal,
            // Ident-of-a-variant-constructor, Wildcard (always
            // matches), and Ident (binds but doesn't constrain).
            // Anything more structured (Record, Tuple, Slice, …)
            // leaves the arm out of the chain — conservative, which
            // can only weaken the postcondition. Soundness preserved
            // because Z3 just doesn't learn the discharged claim
            // and falls back to a counterexample-driven failure.
            ExprKind::Match {
                expr: scrutinee,
                arms,
            } => self.translate_match(scrutinee, arms),

            // Tuple-field access `p.0`, `p.1`, … . We don't use a Z3
            // tuple sort (see `translate_tuple` — tuples are encoded
            // as opaque Ints) so element access is emitted as a
            // canonical uninterpreted `Int` symbol keyed on the
            // whole `expr.N` surface text. Multiple mentions of
            // `p.0` collapse to the same Z3 const — exactly the
            // property needed for postconditions like
            //  ensures result.0 + result.1 == x
            // to use the same symbol on both sides.
            // `a.0` is a projection, and it is now spelled as one: an
            // application of `solver_symbols::tuple_projection` to the
            // receiver, exactly as a named field is.
            //
            // It used to be an `Int` constant keyed on the receiver's
            // PRETTY-PRINTED SOURCE (`tuple_idx_{}_{}`). Two costs, and
            // the second is the one that mattered: `a.0` and `(a).0`
            // were different constants, and the reflection side had no
            // rule for `TupleIndex` at all — so a reflected body
            // containing one could not be rendered, and a definition
            // that never renders can never reach the goal that needs
            // it. A newtype's payload is the shape the showcase's hash
            // comparison is written in (T0965).
            ExprKind::TupleIndex { expr, index } => {
                let recv = self.translate_expr(strip_paren(expr))?;
                let recv_sort = recv.get_sort();
                let recv_sort_name = format!("{}", recv_sort);
                // The position's own sort, not `Int`. A newtype over a
                // RECORD projects to that record, and declaring the
                // projection as Int-returning made every use of it
                // ill-sorted — which Z3 answers by rejecting the whole
                // reflection block, silently (T0965).
                let ret_sort = self
                    .positional_sorts
                    .borrow()
                    .get(recv_sort_name.trim_start_matches("Verum!"))
                    .and_then(|ps| ps.get(*index as usize).cloned())
                    .map(|s| Self::sort_from_name(&s))
                    .unwrap_or_else(Sort::int);
                let decl = FuncDecl::new(
                    Symbol::String(crate::solver_symbols::tuple_projection(
                        &recv_sort_name,
                        *index as usize,
                    )),
                    &[&recv_sort],
                    &ret_sort,
                );
                Ok(decl.apply(&[&recv]))
            }

            // Interpolated string expressions - concatenate parts and expressions
            ExprKind::InterpolatedString {
                handler,
                parts,
                exprs: interp_exprs,
            } => {
                let parts_vec: Vec<String> = parts.iter().map(|p| p.to_string()).collect();
                self.translate_interpolated_string(handler, &parts_vec[..], interp_exprs)
            }

            // Ignoring a local declaration can capture an outer assumption.
            ExprKind::Block(block) => {
                if block.stmts.is_empty() && let Some(tail) = &block.expr {
                    self.translate_expr(tail)
                } else {
                    Err(TranslationError::UnsupportedExpr(
                        "block requires a pure tail expression".to_text(),
                    ))
                }
            }

            // Attenuate expressions - pass through to context (capability attenuation is compile-time)
            ExprKind::Attenuate { context, .. } => {
                // Attenuate expressions restrict capability, recursively process the context
                // For SMT translation, capability attenuation is a compile-time concept, so we just translate the context
                self.translate_expr(context)
            }

            // Universal quantifier: forall x: T. predicate(x)
            // Pi type `(x: A) -> B(x)`: return type depends on input value.
            // Translated to Z3 `forall_const()` with Pattern::new() for MBQI instantiation.
            ExprKind::Forall { bindings, body } => self.translate_forall(bindings, body),

            // Existential quantifier: exists x: T. predicate(x)
            // Sigma type `(x: A, B(x))`: second component depends on first value.
            // Translated to Z3 `exists_const()` for existential quantification.
            // Quantifier expressions: forall/exists translated to Z3 quantified formulas
            ExprKind::Exists { bindings, body } => self.translate_exists(bindings, body),

            // Unsupported expression kinds
            _ => Err(TranslationError::UnsupportedExpr(Text::from(format!(
                "{:?}",
                expr.kind
            )))),
        }
    }

    /// Translate an if-then-else expression.
    fn translate_if(
        &self,
        condition: &verum_ast::expr::IfCondition,
        then_branch: &verum_ast::Block,
        else_branch: &Option<Box<Expr>>,
    ) -> Result<Dynamic, TranslationError> {
        use verum_ast::expr::ConditionKind;

        // Extract the first condition expression (SMT doesn't support let-patterns or multiple conditions)
        if condition.conditions.len() != 1 {
            return Err(TranslationError::UnsupportedExpr(
                "SMT only supports single-condition if expressions".to_text(),
            ));
        }

        let cond_expr = match &condition.conditions[0] {
            ConditionKind::Expr(expr) => expr,
            ConditionKind::Let { .. } => {
                return Err(TranslationError::UnsupportedExpr(
                    "if-let patterns not supported in SMT".to_text(),
                ));
            }
        };

        let cond_z3 = self.translate_expr(cond_expr)?;
        let cond_bool = cond_z3
            .as_bool()
            .ok_or_else(|| TranslationError::TypeMismatch("condition must be boolean".to_text()))?;

        let (Some(tail), Some(other)) = (&then_branch.expr, else_branch) else {
            return Err(TranslationError::UnsupportedExpr(
                "if expression requires both branch values".to_text(),
            ));
        };
        if !then_branch.stmts.is_empty() {
            return Err(TranslationError::UnsupportedExpr(
                "if branch requires a pure tail expression".to_text(),
            ));
        }
        let then_value = self.translate_expr(tail)?;
        let else_value = self.translate_expr(other)?;

        // Create if-then-else based on types
        if let (Some(then_int), Some(else_int)) = (then_value.as_int(), else_value.as_int()) {
            let result = cond_bool.ite(&then_int, &else_int);
            Ok(Dynamic::from_ast(&result))
        } else if let (Some(then_bool), Some(else_bool)) =
            (then_value.as_bool(), else_value.as_bool())
        {
            let result = cond_bool.ite(&then_bool, &else_bool);
            Ok(Dynamic::from_ast(&result))
        } else if let (Some(then_real), Some(else_real)) =
            (then_value.as_real(), else_value.as_real())
        {
            let result = cond_bool.ite(&then_real, &else_real);
            Ok(Dynamic::from_ast(&result))
        } else if then_value.get_sort() == else_value.get_sort() {
            Ok(cond_bool.ite(&then_value, &else_value))
        } else {
            Err(TranslationError::TypeMismatch(
                "if branches must have same type".to_text(),
            ))
        }
    }

    /// Translate a tuple expression to Z3 datatype.
    ///
    /// For tuples, we create a Z3 datatype constructor:
    /// - Unit tuple `()` → true (boolean)
    /// - Tuple `(a, b, c)` → Tuple_3(field_0: T0, field_1: T1, field_2: T2)
    ///
    /// Z3 datatypes provide a structured way to represent product types.
    fn translate_tuple(&self, exprs: &[Expr]) -> Result<Dynamic, TranslationError> {
        if exprs.is_empty() {
            // Unit type - treat as true
            let bool_val = Bool::from_bool(true);
            return Ok(Dynamic::from_ast(&bool_val));
        }

        // Translate each tuple element
        let mut translated_exprs = List::new();
        for expr in exprs {
            translated_exprs.push(self.translate_expr(expr)?);
        }

        // For simplicity in SMT translation, encode tuples as nested pairs
        // or as uninterpreted functions
        // For now, create a symbolic tuple constant
        // A full datatype implementation would require more complex Z3 API usage

        // Use the first element's sort as a representative
        // In a full implementation, we'd create a proper datatype
        // For now, return the first element if singleton, or a symbolic value
        if translated_exprs.len() == 1 {
            Ok(translated_exprs[0].clone())
        } else {
            // Create a symbolic Int constant for multi-element tuples
            // This is a simplification for SMT verification purposes
            let const_name = format!("tuple_{}", exprs.len());
            let tuple_const = Int::new_const(const_name.as_str());
            Ok(Dynamic::from_ast(&tuple_const))
        }
    }

    /// Translate an interpolated string expression to Z3.
    ///
    /// Interpolated strings like `f"Hello {name}"` are translated to string concatenation:
    /// - Parts: ["Hello ", ""]
    /// - Exprs: [name]
    /// Result: concat("Hello ", to_str(name))
    ///
    /// For safe interpolations (sql, html, etc.), we model them as uninterpreted functions
    /// that take the interpolated parts and return a safe string.
    fn translate_interpolated_string(
        &self,
        handler: &str,
        parts: &[String],
        exprs: &[Expr],
    ) -> Result<Dynamic, TranslationError> {
        // For SMT translation, we model interpolated strings as string concatenation
        // using Z3's String theory

        if exprs.is_empty() {
            // No interpolations - just concatenate parts
            let result = parts.join("");
            let str_val = Z3String::from(result.as_str());
            return Ok(Dynamic::from_ast(&str_val));
        }

        // Build concatenation of parts and expressions
        // Pattern: part[0] + expr[0] + part[1] + expr[1] + ... + part[n]
        let mut string_parts: Vec<Z3String> = Vec::new();

        for (i, part) in parts.iter().enumerate() {
            // Add the string part if non-empty
            if !part.is_empty() {
                string_parts.push(Z3String::from(part.as_str()));
            }

            // Add the expression (if exists)
            if i < exprs.len() {
                let expr_z3 = self.translate_expr(&exprs[i])?;

                // Convert expression to string
                // For integers, use int-to-str function
                // For strings, use directly
                // For others, create symbolic string representation
                let expr_str = if let Some(str_val) = expr_z3.as_string() {
                    str_val
                } else if let Some(int_val) = expr_z3.as_int() {
                    // Use Z3 C API for int-to-string conversion.
                    // SAFETY: FFI call to Z3's C API.
                    //  - `ctx.get_z3_context()` returns the live
                    //  Z3_context pointer the high-level z3
                    //  binding owns; it is non-null and
                    //  borrow-checked through `ctx`.
                    //  - `int_val.get_z3_ast()` returns the live
                    //  Z3_ast for the Int.
                    //  - `Z3_mk_int_to_str` wraps the int in a
                    //  fresh AST node owned by the context;
                    //  we hand it to `Z3String::wrap(ctx, ast)`
                    //  which takes ownership and reference-
                    //  counts via `Z3_inc_ref` internally.
                    let ctx = int_val.get_ctx();
                    unsafe {
                        let str_ast =
                            z3_sys::Z3_mk_int_to_str(ctx.get_z3_context(), int_val.get_z3_ast());
                        if let Some(ast) = str_ast {
                            Z3String::wrap(ctx, ast)
                        } else {
                            // Fallback: create symbolic string
                            let symbolic_name = format!("str_of_int_{}", i);
                            Z3String::new_const(symbolic_name.as_str())
                        }
                    }
                } else {
                    // For other types, create a symbolic string representation
                    let symbolic_name = format!("str_of_expr_{}", i);
                    Z3String::new_const(symbolic_name.as_str())
                };

                string_parts.push(expr_str);
            }
        }

        // Concatenate all parts
        let result_str = if string_parts.is_empty() {
            Z3String::from("")
        } else if string_parts.len() == 1 {
            string_parts.into_iter().next().unwrap()
        } else {
            // Convert to references for concat
            let str_refs: Vec<&Z3String> = string_parts.iter().collect();
            Z3String::concat(&str_refs)
        };

        // For safe interpolation handlers (sql, html, etc.), wrap in an uninterpreted function
        if matches!(handler, "sql" | "html" | "uri" | "json" | "xml" | "gql") {
            // Create an uninterpreted function for safe handling
            let func_name = format!("{}_safe", handler);
            let string_sort = Sort::string();
            let func_decl = FuncDecl::new(Symbol::String(func_name), &[&string_sort], &string_sort);

            let safe_result = func_decl.apply(&[&result_str]);
            Ok(safe_result)
        } else {
            // Regular format string - return concatenated result
            Ok(Dynamic::from_ast(&result_str))
        }
    }

    /// Translate an index expression for array/tensor access.
    ///
    /// This implements Z3 Array select operations:
    /// - tensor[i] -> Array::select(tensor, i)
    /// - tensor[i][j] -> Array::select(Array::select(tensor, i), j)
    fn translate_index(&self, expr: &Expr, index: &Expr) -> Result<Dynamic, TranslationError> {
        // Translate the base expression (array/tensor)
        let base_z3 = self.translate_expr(expr)?;

        // Translate the index expression
        let index_z3 = self.translate_expr(index)?;

        // Get the index as an Int (Z3 arrays use Int indices)
        let index_int = index_z3.as_int().ok_or_else(|| {
            TranslationError::TypeMismatch("array index must be integer".to_text())
        })?;

        // Try to interpret the base as an array
        if let Some(array) = base_z3.as_array() {
            // Direct array select
            let result = array.select(&index_int);
            Ok(result)
        } else {
            // The base is not a Z3 array, and in practice it never is:
            // a plain identifier is declared as an `Int` constant and a
            // parameter typed `[Int; 4]` reaches `create_var`'s
            // catch-all as an OPAQUE sort, because this translator holds
            // Z3 sorts rather than Verum types. Demanding an array sort
            // here therefore refused EVERY ordinary indexing —
            // `Z3_mk_select` on a non-array is not well-typed, so
            // translation of the whole body failed, `result` was never
            // bound to it, and nothing about the function could be
            // proved. Measured, `xs[0] == xs[0]` did not verify: an
            // array element was not equal to itself.
            //
            // Read it as an uninterpreted FUNCTION of the container and
            // the index instead. That is sound: the solver is told
            // nothing about the value, only that one container and one
            // index name one value, which is exactly the semantics of
            // reading an immutable array. Reflexivity comes back, and
            // `xs[0] == xs[1]` stays unprovable because the two are
            // different applications.
            //
            // `solver_symbols::index` rather than a local `format!`,
            // because the reflection side emits the same symbol and a
            // definition that spells it differently can never meet the
            // goal that needs it — that is what the whole module exists
            // to prevent.
            // `solver_symbols::index` rather than a local `format!`,
            // because the reflection side emits the same symbol and a
            // definition that spells it differently can never meet the
            // goal that needs it — that is what the whole module exists
            // to prevent. The base's sort is part of the name: a
            // container arrives as `Int` or as an opaque sort depending
            // on how it was declared, and one name carrying two
            // signatures is a redeclaration in the module's SMT text.
            //
            // This also replaces a direct `Z3_mk_select` on a
            // non-array base, which could only ever fail — it was the
            // sole producer of "failed to create array select
            // operation", and that error was the whole defect.
            let base_sort = base_z3.get_sort();
            let int_sort = Sort::int();
            let decl = FuncDecl::new(
                Symbol::String(crate::solver_symbols::index(&format!("{}", base_sort))),
                &[&base_sort, &int_sort],
                &int_sort,
            );
            Ok(decl.apply(&[&base_z3, &Dynamic::from_ast(&index_int)]))
        }
    }

    /// Translate a literal value to Z3.
    fn translate_literal(&self, lit: &Literal) -> Result<Dynamic, TranslationError> {
        match &lit.kind {
            LiteralKind::Bool(b) => {
                let bool_val = Bool::from_bool(*b);
                Ok(Dynamic::from_ast(&bool_val))
            }

            LiteralKind::Int(i) => Ok(Dynamic::from_ast(&exact_integer(i))),

            LiteralKind::Float(f) => {
                use verum_ast::literal::FloatSuffix;
                let precision = match &f.suffix {
                    Some(FloatSuffix::F32) => FloatPrecision::Float32,
                    Some(FloatSuffix::F64) => FloatPrecision::Float64,
                    _ => self.config.float_precision,
                };
                self.translate_float_literal(f.value, precision)
            }

            LiteralKind::Text(s) => {
                // Translate string literals using Z3 String theory
                // Z3 supports string operations: length, concatenation, substring, contains, etc.
                let str_val = Z3String::from(s.as_str());
                Ok(Dynamic::from_ast(&str_val))
            }

            LiteralKind::Char(c) => {
                // Translate character literals as bounded integers (Unicode code points)
                // Unicode range: U+0000 to U+10FFFF (0 to 1,114,111)
                // This allows comparison, ordering, and arithmetic on characters
                let code_point = *c as u32 as i64;
                let char_val = Int::from_i64(code_point);
                Ok(Dynamic::from_ast(&char_val))
            }

            LiteralKind::ByteChar(b) => {
                // Translate byte character literals as bounded integers (0-255)
                let byte_val = Int::from_i64(*b as i64);
                Ok(Dynamic::from_ast(&byte_val))
            }

            LiteralKind::ByteString(bytes) => {
                // Translate byte string as an array of bounded integers (0-255)
                // For SMT verification, represent as a sequence/array
                let first_byte = Int::from_i64(bytes.first().copied().unwrap_or(0) as i64);
                Ok(Dynamic::from_ast(&first_byte))
            }

            LiteralKind::Tagged { tag, content } => {
                // Translate tagged literals as uninterpreted functions
                // e.g., d#"2025-11-05" → date("2025-11-05")
                // This allows verification of properties without full parsing

                // Create an uninterpreted function for the tag
                let func_name = format!("tagged_{}", tag);
                let string_sort = Sort::string();
                let func_decl =
                    FuncDecl::new(Symbol::String(func_name), &[&string_sort], &string_sort);

                // Apply the function to the content
                let content_str = Z3String::from(content.as_str());
                let result = func_decl.apply(&[&content_str]);
                Ok(result)
            }

            LiteralKind::Contract(content) => {
                // Contract literals represent logical predicates/constraints
                // e.g., contract#"it > 0" or contract#"requires x > 0"
                // These should ideally be parsed and translated as boolean expressions
                // For now, create a symbolic boolean constant to represent the contract
                // In a full implementation, we'd parse the contract content and translate it

                let contract_name = format!(
                    "contract_{}",
                    content
                        .chars()
                        .filter(|c| c.is_alphanumeric() || *c == '_')
                        .take(32)
                        .collect::<std::string::String>()
                );
                let contract_bool = Bool::new_const(contract_name.as_str());
                Ok(Dynamic::from_ast(&contract_bool))
            }

            LiteralKind::ContextAdaptive(ca_lit) => {
                // Context-adaptive literals change interpretation based on expected type
                // e.g., #FF5733 can be Color, u32, ByteArray, etc.
                // Translate based on the kind of adaptive literal
                use verum_ast::literal::ContextAdaptiveKind;

                match &ca_lit.kind {
                    ContextAdaptiveKind::Hex(value) => {
                        // Hex literals: treat as unsigned integers
                        // For values that fit in i64, use Int sort
                        if *value <= i64::MAX as u64 {
                            let int_val = Int::from_i64(*value as i64);
                            Ok(Dynamic::from_ast(&int_val))
                        } else {
                            // For larger values, create a symbolic constant
                            let const_name = format!("hex_{:x}", value);
                            let int_val = Int::new_const(const_name.as_str());
                            Ok(Dynamic::from_ast(&int_val))
                        }
                    }

                    ContextAdaptiveKind::Numeric(num_str) => {
                        // Numeric literals that adapt to context
                        // Try to parse as integer first, then float
                        if let Ok(i) = num_str.parse::<i64>() {
                            let int_val = Int::from_i64(i);
                            Ok(Dynamic::from_ast(&int_val))
                        } else if let Ok(f) = num_str.parse::<f64>() {
                            self.translate_float_literal(f, self.config.float_precision)
                        } else {
                            // Fall back to symbolic constant
                            let const_name = format!(
                                "numeric_{}",
                                num_str
                                    .chars()
                                    .filter(|c| c.is_alphanumeric() || *c == '_')
                                    .collect::<std::string::String>()
                            );
                            let int_val = Int::new_const(const_name.as_str());
                            Ok(Dynamic::from_ast(&int_val))
                        }
                    }

                    ContextAdaptiveKind::Identifier(ident) => {
                        // Identifier-style adaptive literals: @username, $variable
                        // Treat as string constants
                        let str_val = Z3String::from(ident.as_str());
                        Ok(Dynamic::from_ast(&str_val))
                    }
                }
            }

            LiteralKind::InterpolatedString(interp_str) => {
                // Interpolated strings are handled at the expression level (ExprKind::InterpolatedString)
                // When they appear as literals, they're not yet expanded
                // Create a symbolic string constant representing the interpolated result
                let const_name = format!(
                    "interp_{}_{}",
                    interp_str.prefix,
                    interp_str
                        .content
                        .chars()
                        .filter(|c| c.is_alphanumeric() || *c == '_')
                        .take(32)
                        .collect::<std::string::String>()
                );
                let str_val = Z3String::new_const(const_name.as_str());
                Ok(Dynamic::from_ast(&str_val))
            }

            LiteralKind::Composite(comp_lit) => {
                // Composite literals: domain-specific structured data
                // e.g., mat#"[[1, 2], [3, 4]]", vec#"<1, 2, 3>", chem#"H2O"
                // Translate as uninterpreted functions that construct values
                use verum_ast::literal::CompositeType;

                let func_name = format!("composite_{}", comp_lit.tag);

                match comp_lit.composite_type() {
                    Some(CompositeType::Matrix) | Some(CompositeType::Vector) => {
                        // For matrices and vectors, create an array-like representation
                        // Create a symbolic array constant
                        let const_name = format!(
                            "{}_{}",
                            comp_lit.tag,
                            comp_lit
                                .content
                                .chars()
                                .filter(|c| c.is_alphanumeric() || *c == '_')
                                .take(32)
                                .collect::<std::string::String>()
                        );
                        // Use Array sort for structured data
                        let array_const =
                            Array::new_const(const_name.as_str(), &Sort::int(), &Sort::int());
                        Ok(Dynamic::from_ast(&array_const))
                    }

                    Some(CompositeType::Chemistry)
                    | Some(CompositeType::Music)
                    | Some(CompositeType::Interval) => {
                        // For other composite types, use uninterpreted functions
                        let string_sort = Sort::string();
                        let func_decl =
                            FuncDecl::new(Symbol::String(func_name), &[&string_sort], &string_sort);

                        let content_str = Z3String::from(comp_lit.content.as_str());
                        let result = func_decl.apply(&[&content_str]);
                        Ok(result)
                    }

                    None => {
                        // Unknown composite type - create generic uninterpreted function
                        let string_sort = Sort::string();
                        let func_decl =
                            FuncDecl::new(Symbol::String(func_name), &[&string_sort], &string_sort);

                        let content_str = Z3String::from(comp_lit.content.as_str());
                        let result = func_decl.apply(&[&content_str]);
                        Ok(result)
                    }
                }
            }
        }
    }

    /// Translate a binary operation to Z3.
    fn translate_binary_op(
        &self,
        op: BinOp,
        left: &Expr,
        right: &Expr,
    ) -> Result<Dynamic, TranslationError> {
        // Propositional operators ({&&, ||, ->, <->, !}) require boolean
        // operands. If either sub-expression is a bare identifier with no
        // inferred type — the translator's default is `Int::new_const` —
        // we'd get a spurious TypeMismatch on `P && Q` even though P/Q
        // are clearly propositions. Resolve the impedance mismatch by
        // re-translating both sides as fresh Bool constants for those
        // four operators, mirroring the convention in any predicative
        // type theory.
        if matches!(op, BinOp::And | BinOp::Or | BinOp::Imply | BinOp::Iff) {
            let left_bool = self.translate_expr_as_bool(left)?;
            let right_bool = self.translate_expr_as_bool(right)?;
            return self.translate_bool_binop(op, &left_bool, &right_bool);
        }

        // List / sequence concatenation. We don't model lists as a
        // dedicated Z3 sort, so `xs ++ ys` lowers to an uninterpreted
        // Int constant (span-insensitive canonical name) plus the
        // length-additivity axiom `length_{xs++ys} == length_{xs} +
        // length_{ys}`. That's enough to close the common proofs of
        // shape `len(xs ++ ys) == len(xs) + len(ys)` without a
        // bespoke List theory.
        if matches!(op, BinOp::Concat) {
            // Canonical length keys for the whole concat and its parts.
            // Keeping the key format consistent with `len(...)`
            // translator means that both `len(xs ++ ys)` and the
            // `xs ++ ys` subexpression map to the same Z3 symbol, so
            // the length-additivity axiom we queue here lines up
            // with the length lookups downstream code will perform.
            let left_len = length_key_for_expr(left);
            let right_len = length_key_for_expr(right);
            let whole = Expr::new(
                ExprKind::Binary {
                    op: BinOp::Concat,
                    left: Box::new(left.clone()),
                    right: Box::new(right.clone()),
                },
                left.span,
            );
            let concat_len = length_key_for_expr(&whole);

            let l = self.length_constant(&left_len);
            let r = self.length_constant(&right_len);
            let c = self.length_constant(&concat_len);
            self.record_length_fact(c.eq(&(l + r)));

            // List identity axioms at the value level: `xs ++ []`
            // and `[] ++ xs` equal `xs` themselves, not just in
            // length. When we detect an empty-list operand, queue
            // `concat_val_whole == concat_val_non_empty` (we still
            // identify the operands via opaque Int syms because we
            // don't model lists as a dedicated sort).
            let left_is_empty = matches!(
                &strip_paren(left).kind,
                ExprKind::Array(verum_ast::expr::ArrayExpr::List(xs)) if xs.is_empty()
            );
            let right_is_empty = matches!(
                &strip_paren(right).kind,
                ExprKind::Array(verum_ast::expr::ArrayExpr::List(xs)) if xs.is_empty()
            );
            let concat_val = Int::new_const(format!("concat_val_{}", concat_len).as_str());
            if left_is_empty {
                // Assert the concat-value equals whatever Z3 symbol
                // the non-empty operand translates to. For a bare
                // path like `xs`, that's the `Int::new_const("xs")`
                // that the default translator emits — we replicate
                // the key here so the two sides unify.
                if let Some(rv) = self.path_ident_as_int(right) {
                    self.pending_axioms.borrow_mut().push(concat_val.eq(&rv));
                }
            } else if right_is_empty {
                if let Some(lv) = self.path_ident_as_int(left) {
                    self.pending_axioms.borrow_mut().push(concat_val.eq(&lv));
                }
            }

            return Ok(Dynamic::from_ast(&concat_val));
        }

        let left_z3 = self.translate_expr(left)?;
        let right_z3 = self.translate_expr(right)?;

        // Equality / disequality between Bool-ish terms. The default
        // translate-then-unify flow sends bare identifiers through the
        // Int-default path, so `p == p` where `p : Bool` and `p &&
        // true == p` get caught in a Bool-vs-Int mismatch. Short-circuit
        // those cases: if either side already translated as Bool, force
        // both sides to Bool and dispatch through `translate_bool_binop`
        // so propositional identity-laws (`p && true == p`,
        // `p || false == p`) close cleanly.
        if matches!(op, BinOp::Eq | BinOp::Ne)
            && (left_z3.as_bool().is_some() || right_z3.as_bool().is_some())
        {
            let left_bool = self.translate_expr_as_bool(left)?;
            let right_bool = self.translate_expr_as_bool(right)?;
            return self.translate_bool_binop(op, &left_bool, &right_bool);
        }

        // Try to cast to integers first
        if let (Some(left_int), Some(right_int)) = (left_z3.as_int(), right_z3.as_int()) {
            match op {
                BinOp::Add => {
                    let result = left_int + right_int;
                    Ok(Dynamic::from_ast(&result))
                }
                BinOp::Sub => {
                    let result = left_int - right_int;
                    Ok(Dynamic::from_ast(&result))
                }
                BinOp::Mul => {
                    let result = left_int * right_int;
                    Ok(Dynamic::from_ast(&result))
                }
                BinOp::Div => {
                    let result = left_int / right_int;
                    Ok(Dynamic::from_ast(&result))
                }
                BinOp::Rem => {
                    let result = left_int.modulo(&right_int);
                    Ok(Dynamic::from_ast(&result))
                }
                BinOp::Eq => {
                    let result = left_int.eq(&right_int);
                    Ok(Dynamic::from_ast(&result))
                }
                BinOp::Ne => {
                    let result = left_int.eq(&right_int).not();
                    Ok(Dynamic::from_ast(&result))
                }
                BinOp::Lt => {
                    let result = left_int.lt(&right_int);
                    Ok(Dynamic::from_ast(&result))
                }
                BinOp::Le => {
                    let result = left_int.le(&right_int);
                    Ok(Dynamic::from_ast(&result))
                }
                BinOp::Gt => {
                    let result = left_int.gt(&right_int);
                    Ok(Dynamic::from_ast(&result))
                }
                BinOp::Ge => {
                    let result = left_int.ge(&right_int);
                    Ok(Dynamic::from_ast(&result))
                }
                // `&`, `|` and `^` are BITWISE in Verum — the logical pair
                // is `&&` and `||`. Calling them a type error on integers
                // described a language that does not exist, and the cost
                // was not a bad message: the whole body failed to
                // translate, so `result` was never bound to it and every
                // claim about the function became unprovable. Measured,
                // `{ let mut d = 0; d = d | (n ^ n); d }` with
                // `ensures result == 0` failed with `result = 2`.
                //
                // The width does not have to be known here, and that is
                // not luck. For AND/OR/XOR the sign-extension of the
                // narrow result equals the wide result of the
                // sign-extended operands: the high bits of a sign-extended
                // `a` are all `sign(a)`, so the high bits of the wide
                // answer are `sign(a) op sign(b)` — which is exactly the
                // sign bit of the narrow answer. 64 bits, the width of
                // `Int`, is therefore EXACT for every integer type Verum
                // has, `Byte` and `Int8` included.
                //
                // Shifts and `~` do NOT have that property (a left shift
                // overflows at the real width, a right shift depends on
                // signedness), and this translator holds Z3 sorts rather
                // than Verum types — it cannot tell `Int` from `Byte`. So
                // they are refused below, with that as the reason.
                BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                    const INT_BITS: u32 = 64;
                    let l = BV::from_int(&left_int, INT_BITS);
                    let r = BV::from_int(&right_int, INT_BITS);
                    let bits = match op {
                        BinOp::BitAnd => l.bvand(&r),
                        BinOp::BitOr => l.bvor(&r),
                        _ => l.bvxor(&r),
                    };
                    let res = bits.to_int(true);
                    // Exact 64-bit two's-complement mask bound: whenever either
                    // operand of `&` is a concrete non-negative 64-bit integer
                    // `m >= 0` (MSB = 0), every bit of `x & m` is a subset of
                    // `m`, so `0 <= (x & m) <= m` holds unconditionally.
                    if matches!(op, BinOp::BitAnd) {
                        if let Some(mask) = right_int.as_i64().filter(|&v| v >= 0) {
                            let mut axioms = self.pending_axioms.borrow_mut();
                            axioms.push(res.ge(&Int::from_i64(0)));
                            axioms.push(res.le(&Int::from_i64(mask)));
                        } else if let Some(mask) = left_int.as_i64().filter(|&v| v >= 0) {
                            let mut axioms = self.pending_axioms.borrow_mut();
                            axioms.push(res.ge(&Int::from_i64(0)));
                            axioms.push(res.le(&Int::from_i64(mask)));
                        }
                    }
                    Ok(Dynamic::from_ast(&res))
                }
                BinOp::And | BinOp::Or => Err(TranslationError::TypeMismatch(Text::from(
                    format!(
                        "operator {} is logical and requires boolean operands, got integers \
                         (the bitwise operators are `&`, `|` and `^`)",
                        op.as_str()
                    ),
                ))),
                BinOp::Shl | BinOp::Shr => Err(TranslationError::UnsupportedOp(Text::from(
                    format!(
                        "shift `{}` needs the operand's WIDTH and SIGNEDNESS, and this \
                         translator holds Z3 sorts rather than Verum types — `>>` is \
                         arithmetic on a signed operand and logical on an unsigned one, \
                         and `<<` overflows at the declared width (T0956)",
                        op.as_str()
                    ),
                ))),
                _ => Err(TranslationError::UnsupportedOp(op.as_str().to_text())),
            }
        } else if self.config.precise_floats {
            // Try IEEE 754 FPA operations when precise_floats is enabled
            if let (Some(left_float), Some(right_float)) =
                (left_z3.as_float(), right_z3.as_float())
            {
                return self.translate_float_binop(op, &left_float, &right_float);
            }

            // Fall through to Real or error
            if let (Some(left_real), Some(right_real)) = (left_z3.as_real(), right_z3.as_real()) {
                self.translate_real_binop(op, &left_real, &right_real)
            } else if let (Some(left_bool), Some(right_bool)) =
                (left_z3.as_bool(), right_z3.as_bool())
            {
                self.translate_bool_binop(op, &left_bool, &right_bool)
            } else {
                Err(TranslationError::TypeMismatch(Text::from(format!(
                    "incompatible types for binary operation {}",
                    op.as_str()
                ))))
            }
        } else if let (Some(left_real), Some(right_real)) = (left_z3.as_real(), right_z3.as_real())
        {
            // IEEE-754 NaN test idiom `x != x` / `it != it` on floats:
            // under the Z3 Real abstraction, `r != r` would collapse to
            // `false`, hiding NaN-allowing float refinements. Map reflexive
            // `e != e` to the canonical `is_nan(e)` predicate shared with
            // `is_nan(x)` calls and the `NAN` sentinel axiom.
            if matches!(op, BinOp::Ne) && left_real == right_real {
                return Ok(Dynamic::from_ast(&self.real_is_nan_app(&left_real)));
            }
            // Real number operations (approximate float mode)
            self.translate_real_binop(op, &left_real, &right_real)
        } else if let (Some(left_bool), Some(right_bool)) = (left_z3.as_bool(), right_z3.as_bool())
        {
            // Boolean operations
            self.translate_bool_binop(op, &left_bool, &right_bool)
        } else if matches!(op, BinOp::Eq | BinOp::Ne)
            && left_z3.get_sort() == right_z3.get_sort()
        {
            // EQUALITY needs no arithmetic. Two values of the SAME sort
            // can always be compared, whatever that sort is, and an
            // uninterpreted one is the case that matters: the
            // variant-disjointness axiom `Color.Red != Color.Green`
            // stopped translating the moment those constants got their
            // type's sort instead of `Int`, and it was DROPPED from the
            // solver context with a warning — so `is_red(Color.Green)`
            // became unprovable because nothing said Green is not Red
            // (T0902).
            //
            // The arms above stay ahead of this one: an Int equality
            // wants the Int comparison, not this generic one, because
            // the Int arm also handles the mixed-numeric coercions.
            let eq = left_z3.eq(&right_z3);
            let result = if matches!(op, BinOp::Ne) { eq.not() } else { eq };
            Ok(Dynamic::from_ast(&result))
        } else {
            Err(TranslationError::TypeMismatch(Text::from(format!(
                "incompatible types for binary operation {} \
                 (left is {:?}, right is {:?})",
                op.as_str(),
                left_z3.get_sort(),
                right_z3.get_sort(),
            ))))
        }
    }

    /// Translate a binary operation on Real values.
    fn translate_real_binop(
        &self,
        op: BinOp,
        left: &Real,
        right: &Real,
    ) -> Result<Dynamic, TranslationError> {
        match op {
            BinOp::Add => {
                let result = left.clone() + right.clone();
                Ok(Dynamic::from_ast(&result))
            }
            BinOp::Sub => {
                let result = left.clone() - right.clone();
                Ok(Dynamic::from_ast(&result))
            }
            BinOp::Mul => {
                let result = left.clone() * right.clone();
                Ok(Dynamic::from_ast(&result))
            }
            BinOp::Div => {
                let result = left.clone() / right.clone();
                Ok(Dynamic::from_ast(&result))
            }
            BinOp::Eq => {
                let result = left.eq(right);
                Ok(Dynamic::from_ast(&result))
            }
            BinOp::Ne => {
                let result = left.eq(right).not();
                Ok(Dynamic::from_ast(&result))
            }
            BinOp::Lt => {
                let result = left.lt(right);
                Ok(Dynamic::from_ast(&result))
            }
            BinOp::Le => {
                let result = left.le(right);
                Ok(Dynamic::from_ast(&result))
            }
            BinOp::Gt => {
                let result = left.gt(right);
                Ok(Dynamic::from_ast(&result))
            }
            BinOp::Ge => {
                let result = left.ge(right);
                Ok(Dynamic::from_ast(&result))
            }
            _ => Err(TranslationError::UnsupportedOp(op.as_str().to_text())),
        }
    }

    /// Translate a binary operation on Boolean values.
    fn translate_bool_binop(
        &self,
        op: BinOp,
        left: &Bool,
        right: &Bool,
    ) -> Result<Dynamic, TranslationError> {
        match op {
            BinOp::And => {
                let result = Bool::and(&[left, right]);
                Ok(Dynamic::from_ast(&result))
            }
            BinOp::Or => {
                let result = Bool::or(&[left, right]);
                Ok(Dynamic::from_ast(&result))
            }
            BinOp::Eq => {
                let result = left.eq(right);
                Ok(Dynamic::from_ast(&result))
            }
            BinOp::Ne => {
                let result = left.eq(right).not();
                Ok(Dynamic::from_ast(&result))
            }
            // Logical implication and bi-implication. Essential for
            // VC-building: proof-search wraps `hypothesis ⇒ goal` into a
            // `Binary { op: Imply, .. }` tree before handing the whole
            // formula to the translator, so without these arms the
            // solver never sees a translated validity obligation.
            BinOp::Imply => Ok(Dynamic::from_ast(&left.implies(right))),
            BinOp::Iff => Ok(Dynamic::from_ast(&left.iff(right))),
            _ => Err(TranslationError::UnsupportedOp(op.as_str().to_text())),
        }
    }

    /// Translate a binary operation on IEEE 754 Float values (FPA theory).
    ///
    /// Uses the configured rounding mode for arithmetic operations.
    /// Comparison operations are exact per IEEE 754 semantics.
    fn translate_float_binop(
        &self,
        op: BinOp,
        left: &Float,
        right: &Float,
    ) -> Result<Dynamic, TranslationError> {
        if left.get_sort() != right.get_sort() {
            return Err(TranslationError::TypeMismatch(Text::from(format!(
                "cannot apply {} to distinct floating-point sorts {} and {}",
                op.as_str(),
                left.get_sort(),
                right.get_sort(),
            ))));
        }
        let rm = self.get_rounding_mode();

        match op {
            // Arithmetic operations with rounding
            BinOp::Add => {
                let result = left.add_with_rounding_mode(right.clone(), &rm);
                Ok(Dynamic::from_ast(&result))
            }
            BinOp::Sub => {
                let result = left.sub_with_rounding_mode(right.clone(), &rm);
                Ok(Dynamic::from_ast(&result))
            }
            BinOp::Mul => {
                let result = left.mul_with_rounding_mode(right.clone(), &rm);
                Ok(Dynamic::from_ast(&result))
            }
            BinOp::Div => {
                let result = left.div_with_rounding_mode(right.clone(), &rm);
                Ok(Dynamic::from_ast(&result))
            }

            // Source equality uses fp.eq. Z3 term identity instead equates
            // NaNs and distinguishes the two signed zeros.
            BinOp::Eq => Ok(Dynamic::from_ast(&left.eq_fpa(right))),
            BinOp::Ne => Ok(Dynamic::from_ast(&left.eq_fpa(right).not())),
            BinOp::Lt => {
                let result = left.lt(right);
                Ok(Dynamic::from_ast(&result))
            }
            BinOp::Le => {
                let result = left.le(right);
                Ok(Dynamic::from_ast(&result))
            }
            BinOp::Gt => {
                let result = left.gt(right);
                Ok(Dynamic::from_ast(&result))
            }
            BinOp::Ge => {
                let result = left.ge(right);
                Ok(Dynamic::from_ast(&result))
            }

            _ => Err(TranslationError::UnsupportedOp(Text::from(format!(
                "unsupported float operation: {}",
                op.as_str()
            )))),
        }
    }

    /// Translate a unary operation to Z3.
    fn translate_unary_op(
        &self,
        op: verum_ast::UnOp,
        expr: &Expr,
    ) -> Result<Dynamic, TranslationError> {
        let expr_z3 = self.translate_expr(expr)?;

        match op {
            verum_ast::UnOp::Neg => {
                if let Some(int_val) = expr_z3.as_int() {
                    let result = -int_val;
                    Ok(Dynamic::from_ast(&result))
                } else if self.config.precise_floats {
                    // Try FPA negation first when precise floats enabled
                    if let Some(float_val) = expr_z3.as_float() {
                        let result = float_val.unary_neg();
                        return Ok(Dynamic::from_ast(&result));
                    }
                    if let Some(real_val) = expr_z3.as_real() {
                        let result = -real_val;
                        Ok(Dynamic::from_ast(&result))
                    } else {
                        Err(TranslationError::TypeMismatch(
                            "negation requires numeric type".to_text(),
                        ))
                    }
                } else if let Some(real_val) = expr_z3.as_real() {
                    let result = -real_val;
                    Ok(Dynamic::from_ast(&result))
                } else {
                    Err(TranslationError::TypeMismatch(
                        "negation requires numeric type".to_text(),
                    ))
                }
            }

            verum_ast::UnOp::Not => {
                if let Some(bool_val) = expr_z3.as_bool() {
                    let result = bool_val.not();
                    Ok(Dynamic::from_ast(&result))
                } else {
                    // Same reasoning as the propositional-operator arm in
                    // `translate_binary_op`: if the operand came in as a
                    // bare identifier the Int-default kicked in, but `!`
                    // clearly wants a Bool. Re-translate as Bool and
                    // retry before giving up.
                    let bool_operand = self.translate_expr_as_bool(expr)?;
                    Ok(Dynamic::from_ast(&bool_operand.not()))
                }
            }

            // `~` is not width-independent the way `&`/`|`/`^` are. On a
            // SIGNED operand it is — the high bits of `~a` are `~sign(a)`,
            // which is the sign bit of the narrow answer — but on an
            // unsigned one it is not: `~5` is 250 as a `Byte` and -6 as a
            // 64-bit `Int`. Deciding needs the operand's type, and this
            // translator holds Z3 sorts, so it refuses and says why
            // instead of guessing a width (T0956).
            verum_ast::UnOp::BitNot => Err(TranslationError::UnsupportedOp(Text::from(
                "`~` needs the operand's WIDTH and SIGNEDNESS: on an unsigned type the \
                 complement is taken at the declared width, and this translator holds Z3 \
                 sorts rather than Verum types (T0956)",
            ))),

            // CBGR reference and dereference operators are logically
            // transparent in refinement verification: memory-safety tiers
            // (`&T`, `&checked T`, `&unsafe T`, `*x`) do not change the
            // underlying logical value.
            verum_ast::UnOp::Deref
            | verum_ast::UnOp::Ref
            | verum_ast::UnOp::RefMut
            | verum_ast::UnOp::RefChecked
            | verum_ast::UnOp::RefCheckedMut
            | verum_ast::UnOp::RefUnsafe
            | verum_ast::UnOp::RefUnsafeMut
            | verum_ast::UnOp::Own
            | verum_ast::UnOp::OwnMut => Ok(expr_z3),

            _ => Err(TranslationError::UnsupportedOp(Text::from(format!(
                "{:?}",
                op
            )))),
        }
    }

    // ========================================================================
    // IEEE 754 Floating-Point Special Value Handling
    // ========================================================================

    /// Check if a floating-point expression has a special property (NaN, infinite, etc.).
    ///
    /// This method translates an expression and checks it against the specified
    /// floating-point property using Z3's FPA theory predicates.
    ///
    /// # Arguments
    ///
    /// * `expr` - The expression to check (must be a Float in precise mode)
    /// * `check` - The type of check to perform
    ///
    /// # Returns
    ///
    /// A Z3 Bool expression that is true iff the expression has the specified property.
    ///
    /// # Errors
    ///
    /// Returns an error if precise floats are disabled or the expression is not a float.
    pub fn translate_float_special_check(
        &self,
        expr: &Expr,
        check: FloatCheck,
    ) -> Result<Bool, TranslationError> {
        if !self.config.precise_floats {
            return Err(TranslationError::UnsupportedExpr(
                "float special value checks require precise_floats mode".to_text(),
            ));
        }

        let expr_z3 = self.translate_expr(expr)?;
        let float_val = expr_z3.as_float().ok_or_else(|| {
            TranslationError::TypeMismatch(
                "float special check requires floating-point expression".to_text(),
            )
        })?;

        Ok(self.check_float_property(&float_val, check))
    }

    /// Check a floating-point property on a Float AST node.
    fn check_float_property(&self, float: &Float, check: FloatCheck) -> Bool {
        match check {
            FloatCheck::IsNaN => float.is_nan(),
            FloatCheck::IsInfinite => float.is_infinite(),
            FloatCheck::IsNormal => float.is_normal(),
            FloatCheck::IsSubnormal => float.is_subnormal(),
            FloatCheck::IsZero => float.is_zero(),
            // Strict signs exclude both signed zeros, including when
            // a suffix overrides the default precision.
            FloatCheck::IsNegative => Bool::and(&[&float.is_negative(), &float.is_zero().not()]),
            FloatCheck::IsPositive => Bool::and(&[&float.is_positive(), &float.is_zero().not()]),
        }
    }

    /// Create a floating-point NaN value based on configuration.
    pub fn float_nan(&self) -> Result<Float, TranslationError> {
        if !self.config.precise_floats {
            return Err(TranslationError::UnsupportedExpr(
                "float NaN requires precise_floats mode".to_text(),
            ));
        }
        Ok(match self.config.float_precision {
            FloatPrecision::Float32 => Float::nan32(),
            FloatPrecision::Float64 => Float::nan64(),
        })
    }

    /// Create a floating-point positive infinity value.
    pub fn float_positive_infinity(&self) -> Result<Float, TranslationError> {
        if !self.config.precise_floats {
            return Err(TranslationError::UnsupportedExpr(
                "float infinity requires precise_floats mode".to_text(),
            ));
        }
        Ok(match self.config.float_precision {
            FloatPrecision::Float32 => Float::from_f32(f32::INFINITY),
            FloatPrecision::Float64 => Float::from_f64(f64::INFINITY),
        })
    }

    /// Create a floating-point negative infinity value.
    pub fn float_negative_infinity(&self) -> Result<Float, TranslationError> {
        if !self.config.precise_floats {
            return Err(TranslationError::UnsupportedExpr(
                "float infinity requires precise_floats mode".to_text(),
            ));
        }
        Ok(match self.config.float_precision {
            FloatPrecision::Float32 => Float::from_f32(f32::NEG_INFINITY),
            FloatPrecision::Float64 => Float::from_f64(f64::NEG_INFINITY),
        })
    }

    /// Create a symbolic floating-point variable.
    ///
    /// Returns a fresh FPA constant with the configured precision.
    pub fn new_float_const(&self, name: &str) -> Result<Float, TranslationError> {
        if !self.config.precise_floats {
            return Err(TranslationError::UnsupportedExpr(
                "float constants require precise_floats mode".to_text(),
            ));
        }
        Ok(match self.config.float_precision {
            FloatPrecision::Float32 => Float::new_const_float32(name),
            FloatPrecision::Float64 => Float::new_const_double(name),
        })
    }

    /// Get the absolute value of a floating-point expression.
    pub fn float_abs(&self, expr: &Expr) -> Result<Dynamic, TranslationError> {
        if !self.config.precise_floats {
            return Err(TranslationError::UnsupportedExpr(
                "float abs requires precise_floats mode".to_text(),
            ));
        }

        let expr_z3 = self.translate_expr(expr)?;
        let float_val = expr_z3.as_float().ok_or_else(|| {
            TranslationError::TypeMismatch("float abs requires floating-point expression".to_text())
        })?;

        let result = float_val.unary_abs();
        Ok(Dynamic::from_ast(&result))
    }

    /// Create a constraint that a float is finite (not NaN and not infinite).
    pub fn float_is_finite(&self, expr: &Expr) -> Result<Bool, TranslationError> {
        if !self.config.precise_floats {
            return Err(TranslationError::UnsupportedExpr(
                "float finite check requires precise_floats mode".to_text(),
            ));
        }

        let expr_z3 = self.translate_expr(expr)?;
        let float_val = expr_z3.as_float().ok_or_else(|| {
            TranslationError::TypeMismatch(
                "float finite check requires floating-point expression".to_text(),
            )
        })?;

        // Finite = not NaN and not infinite
        let not_nan = float_val.is_nan().not();
        let not_inf = float_val.is_infinite().not();
        Ok(Bool::and(&[&not_nan, &not_inf]))
    }

    /// Canonical SMT representation + discriminant axioms for `Result.Ok(x)`,
    /// `Result.Err(x)`, and `Maybe.Some(x)`. Uses the same `Verum!Result` /
    /// `Verum!Maybe` sort that `create_var` assigns to `Result<T, E>` / `Maybe<T>`.
    fn translate_result_or_maybe_ctor(&self, ctor: &str, payload: &Expr) -> Dynamic {
        let key = format!(
            "ctor_{}_{}",
            ctor,
            verum_ast::pretty::format_expr(strip_paren(payload))
        );
        let sort_tag = match ctor {
            "Ok" | "Err" => "Result",
            "Some" => "Maybe",
            _ => "Opaque",
        };
        let sort = Sort::uninterpreted(Symbol::String(crate::solver_symbols::opaque_sort(
            sort_tag,
        )));
        let dyn_val = Dynamic::new_const(key.as_str(), &sort);
        let bool_sort = Sort::bool();
        match ctor {
            "Ok" => {
                let ok_f = FuncDecl::new("is_ok", &[&sort], &bool_sort);
                let err_f = FuncDecl::new("is_err", &[&sort], &bool_sort);
                if let Some(b) = ok_f.apply(&[&dyn_val]).as_bool() {
                    self.pending_axioms.borrow_mut().push(b);
                }
                if let Some(b) = err_f.apply(&[&dyn_val]).as_bool() {
                    self.pending_axioms.borrow_mut().push(b.not());
                }
            }
            "Err" => {
                let ok_f = FuncDecl::new("is_ok", &[&sort], &bool_sort);
                let err_f = FuncDecl::new("is_err", &[&sort], &bool_sort);
                if let Some(b) = ok_f.apply(&[&dyn_val]).as_bool() {
                    self.pending_axioms.borrow_mut().push(b.not());
                }
                if let Some(b) = err_f.apply(&[&dyn_val]).as_bool() {
                    self.pending_axioms.borrow_mut().push(b);
                }
            }
            "Some" => {
                let some_f = FuncDecl::new("is_some", &[&sort], &bool_sort);
                let none_f = FuncDecl::new("is_none", &[&sort], &bool_sort);
                if let Some(b) = some_f.apply(&[&dyn_val]).as_bool() {
                    self.pending_axioms.borrow_mut().push(b);
                }
                if let Some(b) = none_f.apply(&[&dyn_val]).as_bool() {
                    self.pending_axioms.borrow_mut().push(b.not());
                }
            }
            _ => {}
        }
        dyn_val
    }

    /// Canonical SMT representation + discriminant axioms for `Maybe.None`.
    fn translate_maybe_none_ctor(&self) -> Dynamic {
        let sort = Sort::uninterpreted(Symbol::String(crate::solver_symbols::opaque_sort("Maybe")));
        let dyn_val = Dynamic::new_const("ctor_None", &sort);
        let bool_sort = Sort::bool();
        let some_f = FuncDecl::new("is_some", &[&sort], &bool_sort);
        let none_f = FuncDecl::new("is_none", &[&sort], &bool_sort);
        if let Some(b) = some_f.apply(&[&dyn_val]).as_bool() {
            self.pending_axioms.borrow_mut().push(b.not());
        }
        if let Some(b) = none_f.apply(&[&dyn_val]).as_bool() {
            self.pending_axioms.borrow_mut().push(b);
        }
        dyn_val
    }

    /// Translate a function call to Z3.
    fn translate_call(&self, func: &Expr, args: &[Expr]) -> Result<Dynamic, TranslationError> {
        // Qualified constructor calls parsed as `Field` (`Result.Ok(x)`, `Result.Err(x)`, `Maybe.Some(x)`).
        if args.len() == 1 {
            match &func.kind {
                ExprKind::Field { expr: recv, field }
                    if matches!(
                        &recv.kind,
                        ExprKind::Path(p)
                            if p.as_ident().is_some_and(|id| {
                                (id.as_str() == "Result"
                                    && matches!(field.as_str(), "Ok" | "Err"))
                                    || (id.as_str() == "Maybe" && field.as_str() == "Some")
                            })
                    ) =>
                {
                    return Ok(self.translate_result_or_maybe_ctor(field.as_str(), &args[0]));
                }
                ExprKind::Path(p) if p.segments.len() == 2 => {
                    if let (
                        verum_ast::PathSegment::Name(head),
                        verum_ast::PathSegment::Name(ctor),
                    ) = (&p.segments[0], &p.segments[1])
                        && ((head.as_str() == "Result"
                            && matches!(ctor.as_str(), "Ok" | "Err"))
                            || (head.as_str() == "Maybe" && ctor.as_str() == "Some"))
                    {
                        return Ok(self.translate_result_or_maybe_ctor(ctor.as_str(), &args[0]));
                    }
                }
                ExprKind::Path(p)
                    if p.as_ident()
                        .is_some_and(|id| matches!(id.as_str(), "Ok" | "Err" | "Some")) =>
                {
                    let ctor = p.as_ident().unwrap().as_str();
                    return Ok(self.translate_result_or_maybe_ctor(ctor, &args[0]));
                }
                _ => {}
            }
        }
        // Handle known functions
        if let ExprKind::Path(path) = &func.kind {
            if let Some(ident) = path.as_ident() {
                let func_name = ident.as_str();

                match func_name {
                    // IEEE-754 floating-point classifiers
                    "is_nan" if args.len() == 1 => {
                        let arg = self.translate_expr(&args[0])?;
                        if let Some(real_val) = arg.as_real() {
                            return Ok(Dynamic::from_ast(&self.real_is_nan_app(&real_val)));
                        }
                        if let Some(float_val) = arg.as_float() {
                            return Ok(Dynamic::from_ast(&float_val.is_nan()));
                        }
                        Err(TranslationError::TypeMismatch(
                            "is_nan requires numeric floating-point argument".to_text(),
                        ))
                    }

                    "is_infinite" if args.len() == 1 => {
                        let arg = self.translate_expr(&args[0])?;
                        if let Some(real_val) = arg.as_real() {
                            let decl = z3::FuncDecl::new(
                                "verum_ieee_is_infinite",
                                &[&z3::Sort::real()],
                                &z3::Sort::bool(),
                            );
                            return Ok(decl.apply(&[&real_val]));
                        }
                        if let Some(float_val) = arg.as_float() {
                            return Ok(Dynamic::from_ast(&float_val.is_infinite()));
                        }
                        Err(TranslationError::TypeMismatch(
                            "is_infinite requires numeric floating-point argument".to_text(),
                        ))
                    }

                    // Mathematical functions
                    "abs" if args.len() == 1 => {
                        let arg = self.translate_expr(&args[0])?;
                        if let Some(int_val) = arg.as_int() {
                            let zero = Int::from_i64(0);
                            let neg_val = -&int_val;
                            let result = int_val.ge(&zero).ite(&int_val, &neg_val);
                            Ok(Dynamic::from_ast(&result))
                        } else if let Some(real_val) = arg.as_real() {
                            let zero = Real::from_rational(0, 1);
                            let neg_val = -&real_val;
                            let result = real_val.ge(&zero).ite(&real_val, &neg_val);
                            Ok(Dynamic::from_ast(&result))
                        } else {
                            Err(TranslationError::TypeMismatch(
                                "abs requires numeric type".to_text(),
                            ))
                        }
                    }

                    "min" if args.len() == 2 => {
                        let left = self.translate_expr(&args[0])?;
                        let right = self.translate_expr(&args[1])?;
                        if let (Some(left_int), Some(right_int)) = (left.as_int(), right.as_int()) {
                            let result = left_int.lt(&right_int).ite(&left_int, &right_int);
                            Ok(Dynamic::from_ast(&result))
                        } else if let (Some(left_real), Some(right_real)) =
                            (left.as_real(), right.as_real())
                        {
                            let result = left_real.lt(&right_real).ite(&left_real, &right_real);
                            Ok(Dynamic::from_ast(&result))
                        } else {
                            Err(TranslationError::TypeMismatch(
                                "min requires numeric types".to_text(),
                            ))
                        }
                    }

                    "max" if args.len() == 2 => {
                        let left = self.translate_expr(&args[0])?;
                        let right = self.translate_expr(&args[1])?;
                        if let (Some(left_int), Some(right_int)) = (left.as_int(), right.as_int()) {
                            let result = left_int.gt(&right_int).ite(&left_int, &right_int);
                            Ok(Dynamic::from_ast(&result))
                        } else if let (Some(left_real), Some(right_real)) =
                            (left.as_real(), right.as_real())
                        {
                            let result = left_real.gt(&right_real).ite(&left_real, &right_real);
                            Ok(Dynamic::from_ast(&result))
                        } else {
                            Err(TranslationError::TypeMismatch(
                                "max requires numeric types".to_text(),
                            ))
                        }
                    }

                    // Length function for arrays/vectors
                    "len" | "length" | "size" | "count" if args.len() == 1 => {
                        let base_name = length_key_for_expr(&args[0]);
                        let int_var = self.length_constant(&base_name);
                        // Recursively emit length-additivity axioms
                        // for the `Concat` subtree. `len((xs ++ ys)
                        // ++ zs)` must see both the top-level axiom
                        // relating its length to `len(xs ++ ys) +
                        // len(zs)` AND the inner axiom relating
                        // `len(xs ++ ys)` to `len(xs) + len(ys)`, so
                        // Z3 can chain them to close associativity
                        // claims.
                        self.emit_concat_length_axioms(&args[0]);
                        // Emit the length axiom for any array /
                        // list literal in the argument. `len([])
                        // == 0`, `len([a, b, c]) == 3`, etc.
                        self.emit_array_literal_length_axioms(&args[0]);
                        Ok(Dynamic::from_ast(&int_var))
                    }

                    // Power function
                    "pow" if args.len() == 2 => {
                        let base = self.translate_expr(&args[0])?;
                        let exp = self.translate_expr(&args[1])?;
                        if let (Some(base_int), Some(exp_int)) = (base.as_int(), exp.as_int()) {
                            let result = base_int.power(&exp_int);
                            Ok(Dynamic::from_ast(&result))
                        } else {
                            Err(TranslationError::TypeMismatch(
                                "pow requires integer types".to_text(),
                            ))
                        }
                    }

                    // CBGR Generation Predicates
                    // CBGR uses epoch-based generation tracking with dual counters for
                    // memory safety. `generation(ref)` returns the generation counter (u32)
                    // stored in a ThinRef (16 bytes: ptr + generation + epoch_caps).
                    "generation" if args.len() == 1 => {
                        // Treat generation as an uninterpreted function that returns u32
                        // In full implementation, we'd extract from reference bitvector
                        let ref_name = format!("generation_{:?}", args[0]);
                        let gen_var = BV::new_const(ref_name.as_str(), 32);
                        // Generation is always >= 0 (it's unsigned)
                        Ok(Dynamic::from_ast(&gen_var))
                    }

                    // epoch(ref) -> u16: Get epoch counter
                    "epoch" if args.len() == 1 => {
                        // Treat epoch as an uninterpreted function that returns u16
                        let ref_name = format!("epoch_{:?}", args[0]);
                        let epoch_var = BV::new_const(ref_name.as_str(), 16);
                        Ok(Dynamic::from_ast(&epoch_var))
                    }

                    // valid(ref) -> Bool: Check if reference is still valid
                    "valid" if args.len() == 1 => {
                        // Treat validity as an uninterpreted boolean function
                        // In full implementation, check generation <= current_generation
                        let ref_name = format!("valid_{:?}", args[0]);
                        let valid_var = Bool::new_const(ref_name.as_str());
                        Ok(Dynamic::from_ast(&valid_var))
                    }

                    // same_allocation(a, b) -> Bool: Check if refs point to same allocation
                    "same_allocation" if args.len() == 2 => {
                        // Treat same_allocation as comparing generations
                        let gen_a = format!("generation_{:?}", args[0]);
                        let gen_b = format!("generation_{:?}", args[1]);
                        let epoch_a = format!("epoch_{:?}", args[0]);
                        let epoch_b = format!("epoch_{:?}", args[1]);

                        // Same allocation if both generation AND epoch match
                        let gen_a_var = BV::new_const(gen_a.as_str(), 32);
                        let gen_b_var = BV::new_const(gen_b.as_str(), 32);
                        let epoch_a_var = BV::new_const(epoch_a.as_str(), 16);
                        let epoch_b_var = BV::new_const(epoch_b.as_str(), 16);

                        let gen_eq = gen_a_var.eq(&gen_b_var);
                        let epoch_eq = epoch_a_var.eq(&epoch_b_var);
                        let result = Bool::and(&[&gen_eq, &epoch_eq]);
                        Ok(Dynamic::from_ast(&result))
                    }

                    // Quantifiers - now supported via translate_forall/translate_exists
                    "forall" | "exists" => {
                        Err(TranslationError::QuantifierError(Text::from(format!(
                            "{} function calls are not supported; use expression syntax: forall (x: T) => body",
                            func_name
                        ))))
                    }

                    // Unknown function — translate as a uninterpreted
                    // Int→Int function application. This is the hook
                    // that lets the refinement-reflection registry
                    // actually fire: registered functions emit
                    // `(declare-fun name (Int …) Int)` plus a defining
                    // axiom, and the translator emits matching
                    // `(name arg₁ … argₙ)` calls here so Z3 can
                    // unify the two.
                    //

                    // Sort defaults to `Int` for every argument and
                    // the result — a conservative choice that matches
                    // what `try_reflect_function` uses when no richer
                    // type information is available, and what
                    // `translate_call`'s caller sees when translating
                    // goals that reference user functions.
                    _ => {
                        use z3::FuncDecl;
                        // Prefer the registered signature when we
                        // have one — this gives Bool/Real-returning
                        // user functions the right Z3 sort and keeps
                        // the translator's `FuncDecl` in sync with
                        // the reflection registry's SMT-LIB
                        // declaration. Without it, the two emit
                        // conflicting symbols and Z3 sees them as
                        // distinct uninterpreted functions.
                        let (arg_sorts_vec, ret_sort) = if let Some((p, r)) = self
                            .callee_signatures
                            .borrow()
                            .get(func_name)
                            .cloned()
                            // A signature of a DIFFERENT arity is not this
                            // call's signature. Applying a decl built from
                            // it aborts the process inside Z3, so the
                            // arity is checked where the signature is
                            // chosen rather than where it is used.
                            .filter(|(p, _)| p.len() == args.len())
                        {
                            let ps: Vec<z3::Sort> =
                                p.iter().map(|n| Self::sort_from_name(n)).collect();
                            (ps, Self::sort_from_name(&r))
                        } else {
                            // Default: Int → Int → … → Int
                            let ps: Vec<z3::Sort> =
                                (0..args.len()).map(|_| z3::Sort::int()).collect();
                            (ps, z3::Sort::int())
                        };
                        let decl = FuncDecl::new(
                            func_name,
                            arg_sorts_vec.iter().collect::<Vec<_>>().as_slice(),
                            &ret_sort,
                        );
                        let mut z3_args: Vec<Dynamic> = Vec::with_capacity(args.len());
                        for (i, a) in args.iter().enumerate() {
                            let v = self.translate_expr(a)?;
                            // The DECLARED sort decides, and an argument
                            // that ALREADY has it needs nothing done to
                            // it. This used to coerce unconditionally,
                            // with a comment saying the signature is
                            // "Int-only" — which stopped being true once
                            // signatures came from the reflection
                            // registry, and a record argument was then
                            // refused as an "unsupported argument sort".
                            //
                            // The equality is checked rather than
                            // assumed: `FuncDecl::apply` does not report
                            // a sort mismatch, it returns `None` and the
                            // binding unwraps it, so a wrong argument
                            // ABORTS THE PROCESS instead of failing the
                            // proof. Every path out of this loop is
                            // therefore an application or a named
                            // refusal.
                            let declared = arg_sorts_vec.get(i);
                            let declared_is_int =
                                declared.map(|s| *s == z3::Sort::int()).unwrap_or(true);
                            if declared.is_some_and(|s| v.get_sort() == *s) {
                                z3_args.push(v);
                            } else if !declared_is_int {
                                return Err(TranslationError::UnsupportedFunction(
                                    format!(
                                        "{} (argument {} is {:?}, declared {:?})",
                                        func_name,
                                        i,
                                        v.get_sort(),
                                        declared.map(|s| s.to_string()).unwrap_or_default(),
                                    )
                                    .into(),
                                ));
                            } else if v.as_int().is_some() {
                                z3_args.push(v);
                            } else if let Some(b) = v.as_bool() {
                                // Bool args coerced to 0/1.
                                let z = Int::from_i64(0);
                                let o = Int::from_i64(1);
                                let c = b.ite(&o, &z);
                                z3_args.push(Dynamic::from_ast(&c));
                            } else {
                                // Same shape as the mismatch above: an
                                // argument this cannot pass names ITSELF
                                // and what was expected of it. "unsupported
                                // argument sort" alone left the reader to
                                // guess which of six arguments it meant.
                                return Err(TranslationError::UnsupportedFunction(
                                    format!(
                                        "{} (argument {} is {:?}, declared Int)",
                                        func_name,
                                        i,
                                        v.get_sort(),
                                    )
                                    .into(),
                                ));
                            }
                        }
                        let arg_refs: Vec<&dyn z3::ast::Ast> =
                            z3_args.iter().map(|a| a as &dyn z3::ast::Ast).collect();
                        let app = decl.apply(arg_refs.as_slice());
                        Ok(app)
                    }
                }
            } else {
                Err(TranslationError::UnsupportedFunction(Text::from(format!(
                    "{:?}",
                    path
                ))))
            }
        } else {
            Err(TranslationError::UnsupportedExpr(
                "function call with non-path".to_text(),
            ))
        }
    }

    // ==================== Quantifier Translation ====================
    //

    // Dependent Types — Pi and Sigma Type Quantifier Translation
    // Pi types `(x: A) -> B(x)` become universal quantifiers;
    // Sigma types `(x: A, B(x))` become existential quantifiers.
    // In proof terms, quantifiers appear as `forall x. P(x)` and `exists x. P(x)`.
    //

    // Quantifiers are translated to Z3 using:
    // - forall_const() for universal quantification
    // - exists_const() for existential quantification
    // - Pattern::new() for guided instantiation (MBQI)
    //

    // Example translations:
    //  forall (x: Int) => x + 0 == x
    //  -> Z3: forall x: Int. x + 0 = x
    //

    //  exists (x: Int) => x * x == 4
    //  -> Z3: exists x: Int. x * x = 4
    //

    //  fn sum(list: List<Int{x > 0}>) -> Int{result >= 0}
    //  -> Z3: forall i. 0 <= i < len(list) => list[i] > 0 => result >= 0

    /// Translate a universal quantifier (forall) to Z3.
    ///
    /// Universal quantifiers express that a predicate holds for ALL values of a type.
    ///
    /// ## Supported Forms
    ///
    /// - Type-based: `forall x: T. P(x)` → `∀x:T. P(x)`
    /// - Domain-based: `forall x in S. P(x)` → `∀x. x ∈ S → P(x)`
    /// - Guarded: `forall x in S where Q(x). P(x)` → `∀x. x ∈ S → Q(x) → P(x)`
    /// - Multiple bindings: `forall x: Int, y: Int. P(x, y)` → `∀x,y:Int. P(x,y)`
    ///
    /// ## Translation Strategy
    ///
    /// 1. Extract bound variable names from each binding's pattern
    /// 2. Create fresh Z3 constants for each bound variable
    /// 3. Bind variables in the translator context
    /// 4. Translate domain constraints and guards (if any)
    /// 5. Translate the body expression
    /// 6. Construct implications for domain membership and guards
    /// 7. Create the Z3 forall quantifier with pattern hints
    ///
    /// ## Example
    ///
    /// ```verum
    /// forall x: Int. x + 0 == x
    /// forall x in items. x > 0
    /// forall x in items where x != 0. 1 / x > 0
    /// ```
    ///
    /// Quantifier expressions: translated to Z3 forall_const/exists_const with domain guards
    fn translate_forall(
        &self,
        bindings: &[verum_ast::expr::QuantifierBinding],
        body: &Expr,
    ) -> Result<Dynamic, TranslationError> {
        if bindings.is_empty() {
            return Err(TranslationError::QuantifierError(
                "forall requires at least one binding".to_text(),
            ));
        }

        // For single binding with type annotation, use optimized path
        if bindings.len() == 1 {
            let binding = &bindings[0];
            return self.translate_single_forall(binding, body);
        }

        // Multiple bindings: create nested quantifiers
        // forall x: A, y: B. P(x, y) → forall x: A. forall y: B. P(x, y)
        let mut result_body = self.translate_single_forall(&bindings[bindings.len() - 1], body)?;

        for i in (0..bindings.len() - 1).rev() {
            // Create a synthetic body expression that represents the inner quantifier
            // This is a limitation - we return the innermost result for now
            // Full nested quantifier support requires more complex AST manipulation
            result_body = self.translate_single_forall_with_body(&bindings[i], result_body)?;
        }

        Ok(result_body)
    }

    /// Translate a single forall binding to Z3.
    fn translate_single_forall(
        &self,
        binding: &verum_ast::expr::QuantifierBinding,
        body: &Expr,
    ) -> Result<Dynamic, TranslationError> {
        // Extract variable name from pattern
        let var_name = self.extract_pattern_name(&binding.pattern)?;

        // Get the type - either explicit or inferred from domain
        let ty = match (&binding.ty, &binding.domain) {
            (verum_common::Maybe::Some(t), _) => t.clone(),
            (verum_common::Maybe::None, verum_common::Maybe::Some(_domain)) => {
                // Domain-based quantification - infer Int for now
                // Full implementation would infer element type from domain
                verum_ast::ty::Type::int(binding.span)
            }
            _ => {
                return Err(TranslationError::QuantifierError(
                    "quantifier binding must have type annotation or domain".to_text(),
                ));
            }
        };

        // Create Z3 constant for the bound variable based on type
        let bound_var = self.create_typed_const(var_name.as_str(), &ty)?;

        // Create a new translator with the bound variable in scope
        let mut inner_translator = self.quantifier_scope();

        // Copy existing bindings
        for (name, value) in self.bindings_iter() {
            inner_translator.bind(name.clone(), value.clone());
        }
        // Callee signatures must flow through too — otherwise
        // `is_prime` (Int → Bool) falls back to the Int-default
        // inside the quantifier body and `exists p. is_prime(p) ||
        // !is_prime(p)` fails translation with "body must be
        // boolean".
        inner_translator.copy_callee_signatures_from(self);

        // Bind the quantified variable
        inner_translator.bind(var_name.clone(), bound_var.clone());

        // Translate the body with the bound variable in scope
        let body_z3 = inner_translator.translate_expr(body)?;

        // Body must be boolean
        let mut body_bool = body_z3.as_bool().ok_or_else(|| {
            TranslationError::QuantifierError("forall body must be a boolean expression".to_text())
        })?;

        // Handle domain constraint: forall x in S. P(x) → forall x. x ∈ S → P(x)
        if let verum_common::Maybe::Some(domain) = &binding.domain {
            if let Some(member) = Self::range_membership(&inner_translator, &bound_var, domain)? {
                body_bool = member.implies(&body_bool);
            } else {
                let domain_z3 = inner_translator.translate_expr(domain)?;
                // Create membership constraint (simplified: domain_z3 is assumed boolean)
                if let Some(domain_bool) = domain_z3.as_bool() {
                    body_bool = domain_bool.implies(&body_bool);
                }
            }
        }

        // Handle guard: forall x where Q(x). P(x) → forall x. Q(x) → P(x)
        if let verum_common::Maybe::Some(guard) = &binding.guard {
            let guard_z3 = inner_translator.translate_expr(guard)?;
            if let Some(guard_bool) = guard_z3.as_bool() {
                body_bool = guard_bool.implies(&body_bool);
            }
        }

        // Variant exhaustiveness for quantifier-bound variable: if
        // `x: T` where T is a declared variant type with N
        // constructors, transform `forall x: T. P(x)` into
        // `forall x. (x == T.A || x == T.B || ... ) → P(x)`. Same
        // contract the top-level parameter-exhaustiveness pass
        // provides for theorem-level parameters.
        if let Some(exhaust) = inner_translator.build_variant_exhaustiveness(&ty, &bound_var) {
            body_bool = exhaust.implies(&body_bool);
        }

        // Generate instantiation patterns from the body
        let patterns = self.generate_quantifier_patterns(&bound_var, body)?;

        // Create the Z3 forall quantifier based on variable type
        // Quantify over the constant the BODY was translated against.
        // `bound_var` already carries the DECLARED sort, including an
        // opaque one like `Verum!Color` — which `as_int`, `as_bool`
        // and `as_real` all answer None for, so every non-primitive
        // type fell to the `_` arm and was re-created as an `Int`.
        //
        // The quantifier then bound a DIFFERENT constant from the one
        // the body mentions: `forall c: Color. P(c)` emitted
        // `(forall ((c Int)) …)` around a body still referring to a
        // free `c : Verum!Color`.  The exhaustiveness constraint was
        // injected correctly and landed on the wrong variable.
        //
        // Int/Bool/Real only ever worked because the re-created
        // constant happened to be identical to this one — same name,
        // same sort, same Z3 AST.  Using `bound_var` directly is that
        // coincidence made into the rule, and it is correct for every
        // sort rather than for three of them.
        let pattern_refs: Vec<&Z3Pattern> = patterns.iter().collect();
        inner_translator.check_bound_facts()?;
        let forall = forall_const(&[&bound_var as &dyn Ast], &pattern_refs, &body_bool);
        Ok(Dynamic::from_ast(&forall))
    }

    /// Translate a single forall binding with an already-translated body.
    fn translate_single_forall_with_body(
        &self,
        binding: &verum_ast::expr::QuantifierBinding,
        inner_body: Dynamic,
    ) -> Result<Dynamic, TranslationError> {
        // Extract variable name from pattern
        let var_name = self.extract_pattern_name(&binding.pattern)?;

        // Get the type
        let ty = match &binding.ty {
            verum_common::Maybe::Some(t) => t.clone(),
            verum_common::Maybe::None => verum_ast::ty::Type::int(binding.span),
        };

        // Create Z3 constant for the bound variable based on type
        let bound_var = self.create_typed_const(var_name.as_str(), &ty)?;

        let mut body_bool = inner_body.as_bool().ok_or_else(|| {
            TranslationError::QuantifierError("forall body must be a boolean expression".to_text())
        })?;

        // Handle domain and guard constraints
        let mut inner_translator = self.quantifier_scope();
        for (name, value) in self.bindings_iter() {
            inner_translator.bind(name.clone(), value.clone());
        }
        inner_translator.bind(var_name.clone(), bound_var.clone());

        if let verum_common::Maybe::Some(domain) = &binding.domain {
            if let Some(member) = Self::range_membership(&inner_translator, &bound_var, domain)? {
                body_bool = member.implies(&body_bool);
            } else {
                let domain_z3 = inner_translator.translate_expr(domain)?;
                if let Some(domain_bool) = domain_z3.as_bool() {
                    body_bool = domain_bool.implies(&body_bool);
                }
            }
        }

        if let verum_common::Maybe::Some(guard) = &binding.guard {
            let guard_z3 = inner_translator.translate_expr(guard)?;
            if let Some(guard_bool) = guard_z3.as_bool() {
                body_bool = guard_bool.implies(&body_bool);
            }
        }

        // Create the Z3 forall quantifier
        // Quantify over the constant the BODY was translated against.
        // `bound_var` already carries the DECLARED sort, including an
        // opaque one like `Verum!Color` — which `as_int`, `as_bool`
        // and `as_real` all answer None for, so every non-primitive
        // type fell to the `_` arm and was re-created as an `Int`.
        //
        // The quantifier then bound a DIFFERENT constant from the one
        // the body mentions: `forall c: Color. P(c)` emitted
        // `(forall ((c Int)) …)` around a body still referring to a
        // free `c : Verum!Color`.  The exhaustiveness constraint was
        // injected correctly and landed on the wrong variable.
        //
        // Int/Bool/Real only ever worked because the re-created
        // constant happened to be identical to this one — same name,
        // same sort, same Z3 AST.  Using `bound_var` directly is that
        // coincidence made into the rule, and it is correct for every
        // sort rather than for three of them.
        inner_translator.check_bound_facts()?;
        let forall = forall_const(&[&bound_var as &dyn Ast], &[], &body_bool);
        Ok(Dynamic::from_ast(&forall))
    }

    /// Translate an existential quantifier (exists) to Z3.
    ///
    /// Existential quantifiers express that there EXISTS at least one value
    /// satisfying a predicate.
    ///
    /// ## Supported Forms
    ///
    /// - Type-based: `exists x: T. P(x)` → `∃x:T. P(x)`
    /// - Domain-based: `exists x in S. P(x)` → `∃x. x ∈ S ∧ P(x)`
    /// - Guarded: `exists x in S where Q(x). P(x)` → `∃x. x ∈ S ∧ Q(x) ∧ P(x)`
    ///
    /// Note: For exists, domain and guard are conjoined (∧) not implication (→)
    ///
    /// Quantifier expressions: translated to Z3 forall_const/exists_const with domain guards
    /// `x in a..b` as an interval on the bound variable, or `None` when
    /// the domain is not a range.
    ///
    /// A range is not a boolean expression, and translating it as one
    /// failed the WHOLE quantifier: `forall k in 0..3 => P` answered
    /// "unsupported expression: Range" and the obligation could not be
    /// stated at all. That is the form the corpus is written in —
    /// `forall i in 0..(len(lst) - 1) => …` and its kin — while
    /// `forall k: Int. …` worked, so one concept had a working spelling
    /// and a failing one (T0964).
    ///
    /// One function, three callers: the two universal sites and the
    /// existential one. They had three copies of the boolean-domain
    /// line between them, which is how a rule taught to one of them
    /// stays untaught to the others.
    fn range_membership(
        inner: &Translator<'ctx>,
        bound_var: &Dynamic,
        domain: &Expr,
    ) -> Result<Option<Bool>, TranslationError> {
        let ExprKind::Range {
            start,
            end,
            inclusive,
        } = &domain.kind
        else {
            return Ok(None);
        };
        let Some(x) = bound_var.as_int() else {
            return Err(TranslationError::QuantifierError(
                "a range domain needs an integer-sorted bound variable".to_text(),
            ));
        };
        let mut parts: Vec<Bool> = Vec::new();
        if let verum_common::Maybe::Some(lo) = start {
            let lo_z3 = inner.translate_expr(lo)?;
            if let Some(lo_int) = lo_z3.as_int() {
                parts.push(x.ge(&lo_int));
            }
        }
        if let verum_common::Maybe::Some(hi) = end {
            let hi_z3 = inner.translate_expr(hi)?;
            if let Some(hi_int) = hi_z3.as_int() {
                parts.push(if *inclusive {
                    x.le(&hi_int)
                } else {
                    x.lt(&hi_int)
                });
            }
        }
        if parts.is_empty() {
            return Ok(None);
        }
        let refs: Vec<&Bool> = parts.iter().collect();
        Ok(Some(Bool::and(&refs)))
    }

    fn translate_exists(
        &self,
        bindings: &[verum_ast::expr::QuantifierBinding],
        body: &Expr,
    ) -> Result<Dynamic, TranslationError> {
        if bindings.is_empty() {
            return Err(TranslationError::QuantifierError(
                "exists requires at least one binding".to_text(),
            ));
        }

        // For single binding, use optimized path
        if bindings.len() == 1 {
            return self.translate_single_exists(&bindings[0], body);
        }

        // Multiple bindings: create nested quantifiers
        let mut result_body = self.translate_single_exists(&bindings[bindings.len() - 1], body)?;

        for i in (0..bindings.len() - 1).rev() {
            result_body = self.translate_single_exists_with_body(&bindings[i], result_body)?;
        }

        Ok(result_body)
    }

    /// Translate a single exists binding to Z3.
    fn translate_single_exists(
        &self,
        binding: &verum_ast::expr::QuantifierBinding,
        body: &Expr,
    ) -> Result<Dynamic, TranslationError> {
        // Extract variable name from pattern
        let var_name = self.extract_pattern_name(&binding.pattern)?;

        // Get the type - either explicit or inferred from domain
        let ty = match (&binding.ty, &binding.domain) {
            (verum_common::Maybe::Some(t), _) => t.clone(),
            (verum_common::Maybe::None, verum_common::Maybe::Some(_)) => {
                verum_ast::ty::Type::int(binding.span)
            }
            _ => {
                return Err(TranslationError::QuantifierError(
                    "quantifier binding must have type annotation or domain".to_text(),
                ));
            }
        };

        // Create Z3 constant for the bound variable based on type
        let bound_var = self.create_typed_const(var_name.as_str(), &ty)?;

        // Create a new translator with the bound variable in scope
        let mut inner_translator = self.quantifier_scope();

        // Copy existing bindings
        for (name, value) in self.bindings_iter() {
            inner_translator.bind(name.clone(), value.clone());
        }
        // Callee signatures must flow through too — otherwise
        // `is_prime` (Int → Bool) falls back to the Int-default
        // inside the quantifier body and `exists p. is_prime(p) ||
        // !is_prime(p)` fails translation with "body must be
        // boolean".
        inner_translator.copy_callee_signatures_from(self);

        // Bind the quantified variable
        inner_translator.bind(var_name.clone(), bound_var.clone());

        // Translate the body with the bound variable in scope
        let body_z3 = inner_translator.translate_expr(body)?;

        // Body must be boolean
        let mut body_bool = body_z3.as_bool().ok_or_else(|| {
            TranslationError::QuantifierError("exists body must be a boolean expression".to_text())
        })?;

        // Handle domain constraint: exists x in S. P(x) → exists x. x ∈ S ∧ P(x)
        if let verum_common::Maybe::Some(domain) = &binding.domain {
            if let Some(member) = Self::range_membership(&inner_translator, &bound_var, domain)? {
                body_bool = Bool::and(&[&member, &body_bool]);
            } else {
                let domain_z3 = inner_translator.translate_expr(domain)?;
                if let Some(domain_bool) = domain_z3.as_bool() {
                    body_bool = Bool::and(&[&domain_bool, &body_bool]);
                }
            }
        }

        // Handle guard: exists x where Q(x). P(x) → exists x. Q(x) ∧ P(x)
        if let verum_common::Maybe::Some(guard) = &binding.guard {
            let guard_z3 = inner_translator.translate_expr(guard)?;
            if let Some(guard_bool) = guard_z3.as_bool() {
                body_bool = Bool::and(&[&guard_bool, &body_bool]);
            }
        }

        // Variant exhaustiveness for exists-bound variable. For
        // `exists x: T. P(x)` where T is a variant, conjoin the
        // disjunction so `exists x. (x == T.A || ...) ∧ P(x)` —
        // mirrors the forall transformation with AND instead of
        // implication, which matches the existential semantics
        // (we're asserting *some* inhabitant satisfies P).
        if let Some(exhaust) = inner_translator.build_variant_exhaustiveness(&ty, &bound_var) {
            body_bool = Bool::and(&[&exhaust, &body_bool]);
        }

        // Generate instantiation patterns from the body
        let patterns = self.generate_quantifier_patterns(&bound_var, body)?;

        // Create the Z3 exists quantifier based on variable type
        // Quantify over the constant the BODY was translated against.
        // `bound_var` already carries the DECLARED sort, including an
        // opaque one like `Verum!Color` — which `as_int`, `as_bool`
        // and `as_real` all answer None for, so every non-primitive
        // type fell to the `_` arm and was re-created as an `Int`.
        //
        // The quantifier then bound a DIFFERENT constant from the one
        // the body mentions: `forall c: Color. P(c)` emitted
        // `(forall ((c Int)) …)` around a body still referring to a
        // free `c : Verum!Color`.  The exhaustiveness constraint was
        // injected correctly and landed on the wrong variable.
        //
        // Int/Bool/Real only ever worked because the re-created
        // constant happened to be identical to this one — same name,
        // same sort, same Z3 AST.  Using `bound_var` directly is that
        // coincidence made into the rule, and it is correct for every
        // sort rather than for three of them.
        let pattern_refs: Vec<&Z3Pattern> = patterns.iter().collect();
        inner_translator.check_bound_facts()?;
        let exists = exists_const(&[&bound_var as &dyn Ast], &pattern_refs, &body_bool);
        Ok(Dynamic::from_ast(&exists))
    }

    /// Translate a single exists binding with an already-translated body.
    fn translate_single_exists_with_body(
        &self,
        binding: &verum_ast::expr::QuantifierBinding,
        inner_body: Dynamic,
    ) -> Result<Dynamic, TranslationError> {
        let var_name = self.extract_pattern_name(&binding.pattern)?;

        let ty = match &binding.ty {
            verum_common::Maybe::Some(t) => t.clone(),
            verum_common::Maybe::None => verum_ast::ty::Type::int(binding.span),
        };

        let bound_var = self.create_typed_const(var_name.as_str(), &ty)?;

        let mut body_bool = inner_body.as_bool().ok_or_else(|| {
            TranslationError::QuantifierError("exists body must be a boolean expression".to_text())
        })?;

        let mut inner_translator = self.quantifier_scope();
        for (name, value) in self.bindings_iter() {
            inner_translator.bind(name.clone(), value.clone());
        }
        inner_translator.bind(var_name.clone(), bound_var.clone());

        if let verum_common::Maybe::Some(domain) = &binding.domain {
            let domain_z3 = inner_translator.translate_expr(domain)?;
            if let Some(domain_bool) = domain_z3.as_bool() {
                body_bool = Bool::and(&[&domain_bool, &body_bool]);
            }
        }

        if let verum_common::Maybe::Some(guard) = &binding.guard {
            let guard_z3 = inner_translator.translate_expr(guard)?;
            if let Some(guard_bool) = guard_z3.as_bool() {
                body_bool = Bool::and(&[&guard_bool, &body_bool]);
            }
        }

        // Quantify over the constant the BODY was translated against.
        // `bound_var` already carries the DECLARED sort, including an
        // opaque one like `Verum!Color` — which `as_int`, `as_bool`
        // and `as_real` all answer None for, so every non-primitive
        // type fell to the `_` arm and was re-created as an `Int`.
        //
        // The quantifier then bound a DIFFERENT constant from the one
        // the body mentions: `forall c: Color. P(c)` emitted
        // `(forall ((c Int)) …)` around a body still referring to a
        // free `c : Verum!Color`.  The exhaustiveness constraint was
        // injected correctly and landed on the wrong variable.
        //
        // Int/Bool/Real only ever worked because the re-created
        // constant happened to be identical to this one — same name,
        // same sort, same Z3 AST.  Using `bound_var` directly is that
        // coincidence made into the rule, and it is correct for every
        // sort rather than for three of them.
        inner_translator.check_bound_facts()?;
        let exists = exists_const(&[&bound_var as &dyn Ast], &[], &body_bool);
        Ok(Dynamic::from_ast(&exists))
    }

    /// Extract the variable name from a quantifier pattern.
    ///
    /// Quantifier patterns in Verum are restricted to simple identifier patterns
    /// for the bound variable.
    ///
    /// ## Supported Patterns
    ///
    /// - `x` - Simple identifier
    /// - `(x)` - Parenthesized identifier
    ///
    /// ## Unsupported Patterns
    ///
    /// - `_` - Wildcard (variable must be named for SMT translation)
    /// - `(x, y)` - Tuple patterns (multi-variable quantifiers not yet supported)
    /// - Pattern matching on constructors
    fn extract_pattern_name(&self, pattern: &Pattern) -> Result<Text, TranslationError> {
        match &pattern.kind {
            PatternKind::Ident { name, .. } => Ok(name.as_str().to_text()),
            PatternKind::Wildcard => Err(TranslationError::QuantifierError(
                "wildcard pattern not allowed in quantifiers; use a named variable".to_text(),
            )),
            PatternKind::Paren(inner) => {
                // Unwrap parenthesized pattern
                self.extract_pattern_name(inner)
            }
            _ => Err(TranslationError::QuantifierError(Text::from(format!(
                "unsupported quantifier pattern: {:?}",
                pattern.kind
            )))),
        }
    }

    /// Create a Z3 constant with the appropriate type.
    ///
    /// Used for quantifier-bound variables. Delegates to
    /// [`Self::create_var`]: "what Z3 sort does this Verum type get"
    /// is ONE question, and it used to have two answers that differed
    /// where it mattered most.
    ///
    /// This copy matched the integer family (`i32`, `u64`, `usize`, …)
    /// that the other missed, and substituted `Int` for everything it
    /// did not recognise — so a quantifier over a list bound an
    /// integer, and arithmetic on it typechecked into nonsense a
    /// solver could then satisfy. The other refused outright, failing
    /// invariants it could otherwise have checked in part. Neither
    /// behaviour was right; the merged one keeps the wide family
    /// matching and gives unmodellable types an opaque sort.
    fn create_typed_const(&self, name: &str, ty: &Type) -> Result<Dynamic, TranslationError> {
        self.create_var(name, ty)
    }

    /// Generate instantiation patterns for quantifier MBQI.
    ///
    /// Z3's Model-Based Quantifier Instantiation (MBQI) uses patterns to guide
    /// when quantifiers should be instantiated. Good patterns improve both
    /// performance and completeness of verification.
    ///
    /// ## Pattern Generation Strategy
    ///
    /// 1. **Function applications**: If the body contains f(x), use f(x) as a pattern
    /// 2. **Array accesses**: If the body contains arr[x], use (select arr x) as a pattern
    /// 3. **Method calls**: If the body contains obj.method(x), use method(obj, x) as a pattern
    /// 4. **Field accesses**: If the body contains x.field, use field(x) as a pattern
    ///
    /// ## Example
    ///
    /// For `forall (x: Int) => f(x) > 0`, the pattern would be `f(x)`.
    /// This tells Z3: "instantiate this forall whenever you see f(something)".
    ///
    /// ## Notes
    ///
    /// - Empty patterns list lets Z3 auto-generate patterns (may be less efficient)
    /// - Multiple patterns create multi-patterns (all must match for instantiation)
    /// - Patterns are sorted by priority: function apps > method calls > index > field > arithmetic
    fn generate_quantifier_patterns(
        &self,
        bound_var: &Dynamic,
        body: &Expr,
    ) -> Result<List<Z3Pattern>, TranslationError> {
        // Extract the variable name from the bound_var
        // For now we use a heuristic based on the AST string representation
        let var_name_str = format!("{:?}", bound_var);

        // Try to extract the actual variable name from the Z3 representation
        // The format is typically something like "Int(name)" or similar
        let var_name = if let Some(start) = var_name_str.find("name: ") {
            let rest = &var_name_str[start + 6..];
            if let Some(end) = rest.find([',', ')']) {
                rest[..end].trim_matches('"').to_string()
            } else {
                // Fallback: use a generic name
                "x".to_string()
            }
        } else if let Some(start) = var_name_str.find('(') {
            if let Some(end) = var_name_str[start + 1..].find(')') {
                var_name_str[start + 1..start + 1 + end].to_string()
            } else {
                "x".to_string()
            }
        } else {
            "x".to_string()
        };

        // Create bound vars list with the extracted name
        let bound_vars = vec![var_name.to_text()];

        // Extract pattern triggers from the body
        let triggers = self.extract_pattern_triggers(body, &bound_vars);

        // If no triggers found, return empty list (let Z3 use MBQI auto-generation)
        if triggers.is_empty() {
            return Ok(List::new());
        }

        // Create Z3 variable mapping
        let mut z3_vars = Map::new();
        z3_vars.insert(var_name.to_text(), bound_var.clone());

        // Use default configuration
        let config = PatternGenConfig::default();

        // Convert triggers to Z3 patterns
        self.triggers_to_z3_patterns(&triggers, &z3_vars, &config)
    }

    /// Generate quantifier patterns with a custom configuration.
    ///
    /// This is a more flexible version of `generate_quantifier_patterns` that
    /// allows specifying the variable name and configuration explicitly.
    ///
    /// # Arguments
    ///
    /// * `var_name` - Name of the bound variable
    /// * `bound_var` - Z3 AST for the bound variable
    /// * `body` - Quantifier body expression
    /// * `config` - Pattern generation configuration
    ///
    /// # Returns
    ///
    /// List of Z3 patterns for the quantifier
    pub fn generate_quantifier_patterns_with_config(
        &self,
        var_name: &str,
        bound_var: &Dynamic,
        body: &Expr,
        config: &PatternGenConfig,
    ) -> Result<List<Z3Pattern>, TranslationError> {
        let bound_vars = vec![var_name.to_text()];
        let triggers = self.extract_pattern_triggers(body, &bound_vars);

        if triggers.is_empty() {
            return Ok(List::new());
        }

        let mut z3_vars = Map::new();
        z3_vars.insert(var_name.to_text(), bound_var.clone());

        if config.enable_multi_patterns {
            // Group related triggers and create multi-patterns
            let groups = self.group_triggers(&triggers);
            self.groups_to_z3_multi_patterns(&groups, &z3_vars)
        } else {
            // Create single-term patterns
            self.triggers_to_z3_patterns(&triggers, &z3_vars, config)
        }
    }

    /// Generate patterns for multiple bound variables.
    ///
    /// Used for quantifiers with multiple bound variables like:
    /// `forall (x: Int, y: Int) => f(x, y) > 0`
    ///
    /// # Arguments
    ///
    /// * `var_names` - Names of the bound variables
    /// * `bound_vars` - Z3 ASTs for the bound variables (parallel with var_names)
    /// * `body` - Quantifier body expression
    ///
    /// # Returns
    ///
    /// List of Z3 patterns for the quantifier
    pub fn generate_multi_var_patterns(
        &self,
        var_names: &[Text],
        bound_vars: &[Dynamic],
        body: &Expr,
    ) -> Result<List<Z3Pattern>, TranslationError> {
        if var_names.len() != bound_vars.len() {
            return Err(TranslationError::PatternError(
                "var_names and bound_vars must have same length".to_text(),
            ));
        }

        // Extract triggers using all bound variable names
        let triggers = self.extract_pattern_triggers(body, var_names);

        if triggers.is_empty() {
            return Ok(List::new());
        }

        // Create Z3 variable mapping
        let mut z3_vars = Map::new();
        for (name, var) in var_names.iter().zip(bound_vars.iter()) {
            z3_vars.insert(name.clone(), var.clone());
        }

        let config = PatternGenConfig::default();
        self.triggers_to_z3_patterns(&triggers, &z3_vars, &config)
    }

    /// Create a Z3 variable for a given type.
    ///
    /// This is used to create fresh variables when verifying refinement constraints.
    pub fn create_var(&self, name: &str, ty: &Type) -> Result<Dynamic, TranslationError> {
        match &ty.kind {
            TypeKind::Int => {
                let var = Int::new_const(name);
                Ok(Dynamic::from_ast(&var))
            }

            TypeKind::Bool => {
                let var = Bool::new_const(name);
                Ok(Dynamic::from_ast(&var))
            }

            TypeKind::Float => Ok(Dynamic::new_const(name, &self.get_float_sort())),

            // Z3 HAS a string theory, and this translator already uses
            // it elsewhere (`pattern_quantifiers.rs`) — but `create_var`
            // did not, so any type invariant over a record with a `Text`
            // field failed to translate at all:
            //
            //     Error verifying type invariant for 'CogArchive':
            //     Failed to create variable 'it': unsupported type: Text
            //
            // Measured on the first-ever verification run over core/.
            // `Text` is the most common field type in the library, so
            // the gap was not an edge case: it silently excluded most
            // records from invariant checking.
            TypeKind::Text => {
                let var = z3::ast::String::new_const(name);
                Ok(Dynamic::from_ast(&var))
            }

            TypeKind::Refined { base, .. } => {
                // Create variable for the base type
                self.create_var(name, base)
            }

            // Mirror `expr_to_smtlib::type_to_sort_and_name`: a generic
            // instantiation (`Result<T, E>`, `Maybe<T>`, `List<T>`, ...)
            // takes the opaque sort of its base type (`Verum!Result`,
            // `Verum!Maybe`, `Verum!List`) so variables and constructors
            // agree on sort identity.
            TypeKind::Generic { base, .. } => self.create_var(name, base),

            // A reference carries its referent's facts: `p: &T` in a
            // theorem parameter or refinement binder is a value of T
            // for the solver's purposes. Without this arm every
            // `&T` fell to the catch-all and ALL ref-typed parameters
            // shared one `Verum!Reference` sort — distinct types
            // colliding, the exact property the opaque design forbids.
            // All three tiers, for the reason spelled out beside the
            // same list in `expr_to_smtlib::type_to_sort_and_name`:
            // `&T`, `&checked T` and `&unsafe T` are three spellings of
            // one idea, and listing only the first gave a `&checked`
            // parameter an opaque shape sort instead of its referent's
            // (T0965).
            TypeKind::Reference { inner, .. }
            | TypeKind::CheckedReference { inner, .. }
            | TypeKind::UnsafeReference { inner, .. } => self.create_var(name, inner),

            TypeKind::Path(path) => {
                // The integer and float FAMILIES, not a hand-written
                // list of four names. `Int` was matched literally here
                // while the sibling matched `i32 | i64 | isize | u32 |
                // u64 | usize` too — the same question answered two
                // ways, which is what merging these removes.
                // `well_known_types` is the authority both now consult.
                let Some(ident) = path.as_ident() else {
                    let sort = Sort::uninterpreted(Symbol::String("Verum!Path".to_string()));
                    // Dynamic::new_const, NOT Datatype::new_const: the
                    // latter asserts the sort's kind is Datatype and
                    // panics on an uninterpreted sort the moment the
                    // arm is actually reached.
                    return Ok(Dynamic::new_const(name, &sort));
                };
                let tn = ident.as_str();
                if verum_common::well_known_types::type_names::is_integer_type(tn) {
                    let var = Int::new_const(name);
                    return Ok(Dynamic::from_ast(&var));
                }
                if verum_common::well_known_types::type_names::is_float_type(tn) {
                    return Ok(Dynamic::new_const(name, &self.named_float_sort(tn)));
                }
                match tn {
                    "Bool" | "bool" => {
                        let var = Bool::new_const(name);
                        Ok(Dynamic::from_ast(&var))
                    }
                    "Text" | "String" | "str" => {
                        let var = z3::ast::String::new_const(name);
                        Ok(Dynamic::from_ast(&var))
                    }
                    // A NAMED type the translator does not model — a
                    // user record, an enum, `List<T>` reaching here
                    // through its head — is opaque under its own name,
                    // so two variables of the same named type share a
                    // sort and different types never collide.
                    other => {
                        let sort =
                            Sort::uninterpreted(Symbol::String(
                                crate::solver_symbols::opaque_sort(other),
                            ));
                        // Dynamic::new_const — Datatype::new_const
                        // asserts SortKind::Datatype and panics on an
                        // uninterpreted sort.
                        Ok(Dynamic::new_const(name, &sort))
                    }
                }
            }

            TypeKind::Tensor { element, shape, .. } => {
                // Create a symbolic tensor variable using Z3 Array theory
                // For multi-dimensional tensors: Array[Int -> Array[Int -> ... -> T]]
                // For now, create a base array and store shape info separately
                self.create_tensor_var(name, element, shape)
            }

            // A TYPE THE TRANSLATOR CANNOT MODEL IS OPAQUE, NOT ABSENT.
            //
            // Refusing here fails the WHOLE invariant, including the
            // parts that are perfectly expressible: a record with one
            // `List<T>` field could not have any of its other fields
            // checked. Measured, `List<…>` is the field type of 1122
            // declarations in core/ and `Map<…>` of 82 — so the refusal
            // excluded most of the library's records from invariant
            // checking, silently, because nothing ran the phase.
            //
            // An UNINTERPRETED sort, not an `Int`. The sibling
            // `type_to_z3_var` substitutes `Int` for anything it does
            // not know, which is worse than refusing: `xs.len() > 0`
            // over a list-shaped `Int` translates to arithmetic that
            // means nothing, and the solver can then "prove" it. An
            // opaque sort admits no operations, so a claim about such a
            // value comes back UNKNOWN — the verifier says it cannot
            // tell, which is the truth.
            other => {
                let sort_name = crate::solver_symbols::opaque_sort(Self::type_kind_tag(other));
                let sort = Sort::uninterpreted(Symbol::String(sort_name));
                // Dynamic::new_const, NOT Datatype::new_const: the sort is
                // uninterpreted, and z3's Datatype constructor asserts its
                // sort IS a datatype — third sibling of the 84e078f18 pair.
                Ok(Dynamic::new_const(name, &sort))
            }
        }
    }

    /// A short, stable tag naming a type's SHAPE for an uninterpreted
    /// sort.
    ///
    /// Two values of the same shape share a sort — two `List` fields
    /// are both `Verum!List` — so the solver knows they are the same
    /// KIND of opaque thing without being told anything about it.
    fn type_kind_tag(kind: &TypeKind) -> &'static str {
        type_kind_tag(kind)
    }

    /// Create a Z3 variable for a tensor type using Array theory.
    ///
    /// For a tensor with shape [N, M, K], we create nested arrays:
    /// Array[Int -> Array[Int -> Array[Int -> T]]]
    ///
    /// The shape constraints are tracked separately and can be verified.
    fn create_tensor_var(
        &self,
        name: &str,
        element: &Type,
        shape: &[Expr],
    ) -> Result<Dynamic, TranslationError> {
        if shape.is_empty() {
            return Err(TranslationError::TensorShapeError(
                "tensor must have at least one dimension".to_text(),
            ));
        }

        // Get the element sort for the innermost array
        let element_sort = self.element_type_to_sort(element)?;

        // Build nested array sorts from innermost to outermost
        // For a 3D tensor [N, M, K] with element type T:
        // - Inner: Array[Int -> T]
        // - Middle: Array[Int -> Array[Int -> T]]
        // - Outer: Array[Int -> Array[Int -> Array[Int -> T]]]
        let mut current_sort = element_sort;
        for _ in 0..shape.len() {
            current_sort = Sort::array(&Sort::int(), &current_sort);
        }

        // Create the tensor variable with the nested array sort
        let tensor_array = Array::new_const(name, &Sort::int(), &current_sort);

        // Note: Dimension size constraints are NOT automatically enforced here.
        // Bounds checking should be performed at the verification level by:
        //

        // 1. Calling `create_dimension_constraints(tensor_name, shape)` to get dimension sizes
        // 2. For each index operation on the tensor, calling `create_bounds_constraint(index, dim_size)`
        // 3. Asserting the resulting constraint in the SMT solver
        //

        // This separation of concerns allows the verification layer to control when and how
        // bounds checking is performed (e.g., selective checking, optimization-dependent).
        //

        // Example usage in verification code:
        // ```
        // let dim_constraints = translator.create_dimension_constraints("tensor", &shape)?;
        // for (dim_idx, dim_size) in dim_constraints {
        //  let bounds_check = translator.create_bounds_constraint(&index, &dim_size);
        //  solver.assert(&bounds_check);
        // }
        // ```

        Ok(Dynamic::from_ast(&tensor_array))
    }

    /// Translate a Verum element type to a Z3 Sort.
    ///
    /// Maps:
    /// - Int -> Sort::int()
    /// - Float -> Sort::real() or Sort::double() (if precise_floats enabled)
    /// - Bool -> Sort::bool()
    fn element_type_to_sort(&self, ty: &Type) -> Result<Sort, TranslationError> {
        match &ty.kind {
            TypeKind::Int => Ok(Sort::int()),
            TypeKind::Bool => Ok(Sort::bool()),
            TypeKind::Float => Ok(self.get_float_sort()),

            TypeKind::Path(path) => {
                if let Some(ident) = path.as_ident() {
                    let tn = ident.as_str();
                    match tn {
                        _ if verum_common::well_known_types::type_names::is_integer_type(tn) => {
                            Ok(Sort::int())
                        }
                        "Bool" => Ok(Sort::bool()),
                        _ if verum_common::well_known_types::type_names::is_float_type(tn) => {
                            Ok(self.named_float_sort(tn))
                        }
                        name => Err(TranslationError::UnsupportedType(Text::from(format!(
                            "unsupported element type: {}",
                            name
                        )))),
                    }
                } else {
                    Err(TranslationError::UnsupportedType(Text::from(format!(
                        "complex path element type: {:?}",
                        path
                    ))))
                }
            }

            TypeKind::Refined { base, .. } => {
                // Use the base type for the element sort
                self.element_type_to_sort(base)
            }

            _ => Err(TranslationError::UnsupportedType(Text::from(format!(
                "unsupported tensor element type: {:?}",
                ty.kind
            )))),
        }
    }

    /// Generate bounds checking constraints for tensor indexing.
    ///
    /// For an index `i` accessing dimension with size `N`, generates:
    /// `0 <= i && i < N`
    ///
    /// This method should be called at the verification level (not during translation)
    /// to generate bounds checking assertions for tensor operations.
    ///
    /// # Example
    ///
    /// ```rust,ignore
    /// // After translating tensor and index expressions:
    /// let index_z3 = translator.translate_expr(&index_expr)?.as_int().unwrap();
    /// let dim_constraints = translator.create_dimension_constraints("my_tensor", &shape)?;
    /// let (_, dim_size) = &dim_constraints[0]; // First dimension
    /// let bounds_check = translator.create_bounds_constraint(&index_z3, dim_size);
    /// solver.assert(&bounds_check); // Ensure index is within bounds
    /// ```
    pub fn create_bounds_constraint(
        &self,
        index: &z3::ast::Int,
        dimension_size: &z3::ast::Int,
    ) -> z3::ast::Bool {
        let zero = Int::from_i64(0);
        let lower_bound = index.ge(&zero);
        let upper_bound = index.lt(dimension_size);
        Bool::and(&[&lower_bound, &upper_bound])
    }

    /// Generate all dimension size constraints for a tensor.
    ///
    /// For a tensor variable with dimensions [N, M, K], this generates
    /// symbolic constants for each dimension and returns them for verification.
    ///
    /// This method extracts dimension information that can be used with
    /// `create_bounds_constraint` to verify safe tensor indexing operations.
    ///
    /// # Arguments
    ///
    /// * `tensor_name` - Name of the tensor variable (used to generate unique dimension constant names)
    /// * `shape` - Shape expressions (can be concrete integers or symbolic meta parameters)
    ///
    /// # Returns
    ///
    /// List of (dimension_index, dimension_size_constant) pairs
    ///
    /// # Example
    ///
    /// ```rust,ignore
    /// // For tensor: Tensor<f32, [10, N, 20]>
    /// let dims = translator.create_dimension_constraints("my_tensor", &shape)?;
    /// // dims[0] = (0, Int::from_i64(10)) // Concrete dimension 0
    /// // dims[1] = (1, Int::new_const("N")) // Symbolic dimension 1
    /// // dims[2] = (2, Int::from_i64(20)) // Concrete dimension 2
    /// ```
    pub fn create_dimension_constraints(
        &self,
        tensor_name: &str,
        shape: &[Expr],
    ) -> Result<List<(usize, Int)>, TranslationError> {
        let mut constraints = List::new();

        for (dim_idx, dim_expr) in shape.iter().enumerate() {
            let dim_name = format!("{}_dim{}", tensor_name, dim_idx);
            let dim_size = match &dim_expr.kind {
                ExprKind::Literal(lit) => {
                    if let LiteralKind::Int(i) = &lit.kind {
                        exact_integer(i)
                    } else {
                        return Err(TranslationError::TensorShapeError(
                            "tensor shape must be integer literal or meta parameter".to_text(),
                        ));
                    }
                }
                ExprKind::Path(path) => {
                    // Meta parameter - symbolic dimension
                    let meta_name = if let Some(ident) = path.as_ident() {
                        ident.as_str()
                    } else {
                        &dim_name
                    };
                    Int::new_const(meta_name)
                }
                _ => {
                    return Err(TranslationError::TensorShapeError(
                        "complex tensor shape expressions not yet supported".to_text(),
                    ));
                }
            };

            constraints.push((dim_idx, dim_size));
        }

        Ok(constraints)
    }

    /// Translate a tensor type to Z3 Array sort.
    ///
    /// This method creates the appropriate Z3 sort for tensor types:
    /// - 1D tensor: Array[Int -> Element]
    /// - 2D tensor: Array[Int -> Array[Int -> Element]]
    /// - ND tensor: nested arrays
    pub fn translate_tensor_type(
        &self,
        element: &Type,
        shape: &[Expr],
    ) -> Result<TensorSort, TranslationError> {
        // Validate shape expressions are constants or meta parameters
        let mut shape_sizes = List::new();
        for dim_expr in shape {
            match &dim_expr.kind {
                ExprKind::Literal(lit) => {
                    if let LiteralKind::Int(i) = &lit.kind {
                        shape_sizes.push(usize::try_from(i.value).map_err(|_| {
                            TranslationError::TensorShapeError(
                                "tensor dimension outside the host size range".to_text(),
                            )
                        })?);
                    } else {
                        return Err(TranslationError::UnsupportedExpr(
                            "tensor shape must be integer literal".to_text(),
                        ));
                    }
                }
                ExprKind::Path(path) => {
                    // Meta parameter - symbolic size
                    // Symbolic dimensions are represented as 0 in the dimension array.
                    // The actual symbolic constraint is handled by creating a Z3 integer
                    // constant with the meta parameter name. This enables shape-dependent
                    // verification where tensor dimensions are constrained by SMT formulas.
                    //

                    // For example, Matrix<T, N, M> creates symbolic constants N and M
                    // that can appear in verification conditions like N > 0 && M > 0.
                    //

                    // The symbolic constant is created lazily when the tensor is used
                    // in verification conditions, not at type translation time.
                    shape_sizes.push(0); // Marker for symbolic dimension (resolved during SMT encoding)
                }
                _ => {
                    return Err(TranslationError::UnsupportedExpr(
                        "complex tensor shape expressions not yet supported".to_text(),
                    ));
                }
            }
        }

        // Get element sort name
        let element_sort = self.translate_type(element)?;

        Ok(TensorSort {
            element_type: element_sort,
            dimensions: shape_sizes,
            ndim: shape.len(),
        })
    }

    /// Translate a type to a Z3 sort.
    pub fn translate_type(&self, ty: &Type) -> Result<Text, TranslationError> {
        match &ty.kind {
            TypeKind::Int => Ok("Int".to_text()),
            TypeKind::Bool => Ok("Bool".to_text()),
            TypeKind::Float => Ok("Real".to_text()),
            TypeKind::Refined { base, .. } => self.translate_type(base),
            TypeKind::Tensor { element, shape, .. } => {
                // For tensor types, return element type (array theory handled separately)
                self.translate_type(element)
            }
            TypeKind::Path(path) => {
                if let Some(ident) = path.as_ident() {
                    match ident.as_str() {
                        "Int" => Ok("Int".to_text()),
                        "Bool" => Ok("Bool".to_text()),
                        "Float" => Ok("Real".to_text()),
                        name => Ok(name.to_text()),
                    }
                } else {
                    Err(TranslationError::UnsupportedType(Text::from(format!(
                        "path: {:?}",
                        path
                    ))))
                }
            }
            _ => Err(TranslationError::UnsupportedType(Text::from(format!(
                "{:?}",
                ty.kind
            )))),
        }
    }
}

/// Z3 sort information for tensor types
#[derive(Debug, Clone)]
pub struct TensorSort {
    /// Element type sort name (Int, Real, Bool)
    pub element_type: Text,
    /// Dimension sizes (0 means symbolic/meta parameter)
    pub dimensions: List<usize>,
    /// Number of dimensions
    pub ndim: usize,
}

impl TensorSort {
    /// Check if all dimensions are concrete (no meta parameters)
    pub fn is_concrete(&self) -> bool {
        self.dimensions.iter().all(|&d| d > 0)
    }

    /// Get total number of elements (product of dimensions)
    /// Returns None if any dimension is symbolic
    pub fn total_elements(&self) -> Maybe<usize> {
        if !self.is_concrete() {
            return Maybe::None;
        }

        let product = self.dimensions.iter().product();
        Maybe::Some(product)
    }

    /// Get dimension at index
    pub fn dim(&self, index: usize) -> Maybe<usize> {
        if index >= self.ndim {
            Maybe::None
        } else {
            Maybe::Some(self.dimensions[index])
        }
    }
}

/// Errors that can occur during translation.
#[derive(Debug, Clone, thiserror::Error)]
pub enum TranslationError {
    /// Unsupported expression kind
    #[error("unsupported expression: {0}")]
    UnsupportedExpr(Text),

    /// Unsupported literal kind
    #[error("unsupported literal: {0}")]
    UnsupportedLiteral(Text),

    /// Unsupported operation
    #[error("unsupported operation: {0}")]
    UnsupportedOp(Text),

    /// Unsupported function
    #[error("unsupported function: {0}")]
    UnsupportedFunction(Text),

    /// Unsupported type
    #[error("unsupported type: {0}")]
    UnsupportedType(Text),

    /// Unsupported path
    #[error("unsupported path: {0}")]
    UnsupportedPath(Text),

    /// Type mismatch
    #[error("type mismatch: {0}")]
    TypeMismatch(Text),

    /// Unbound variable
    #[error("unbound variable: {0}")]
    UnboundVariable(Text),

    /// Tensor shape error
    #[error("tensor shape error: {0}")]
    TensorShapeError(Text),

    /// Quantifier error
    #[error("quantifier error: {0}")]
    QuantifierError(Text),

    /// Pattern generation error
    #[error("pattern generation error: {0}")]
    PatternError(Text),
}

// ============================================================================
// Quantifier Pattern Extraction and Generation
// ============================================================================
//

// This section implements pattern-based quantifier instantiation for Z3.
// Patterns guide Z3's MBQI (Model-Based Quantifier Instantiation) to find
// relevant ground instances of quantified formulas.
//

// Pattern Selection Strategy:
// 1. Function applications containing bound variables
// 2. Method calls on receivers that reference bound variables
// 3. Array/map index operations with bound variable indices
// 4. Field accesses on bound variables
//

// Multi-patterns: When multiple triggers share the same bound variable,
// they can be grouped into a multi-pattern requiring all to match.

/// Represents a pattern trigger extracted from a quantifier body.
///
/// Triggers are terms that guide Z3's quantifier instantiation.
/// When Z3 encounters a ground term matching a trigger, it instantiates
/// the quantifier with the corresponding substitution.
#[derive(Debug, Clone)]
pub enum PatternTrigger {
    /// Function application: f(args) where args reference bound vars
    FunctionApp {
        /// Function name (path to function)
        func_name: Text,
        /// Arguments that may include bound variables
        args: List<Expr>,
        /// Which bound variables are referenced
        bound_var_refs: List<Text>,
    },

    /// Method call: receiver.method(args)
    MethodCall {
        /// The receiver expression
        receiver: Box<Expr>,
        /// Method name
        method: Text,
        /// Method arguments
        args: List<Expr>,
        /// Which bound variables are referenced
        bound_var_refs: List<Text>,
    },

    /// Index access: expr[index] where index references a bound var
    IndexAccess {
        /// Base expression (array, list, map, etc.)
        base: Box<Expr>,
        /// Index expression containing bound variable
        index: Box<Expr>,
        /// Which bound variables are referenced
        bound_var_refs: List<Text>,
    },

    /// Field access: expr.field where expr is a bound variable
    FieldAccess {
        /// Base expression (should be or contain bound variable)
        base: Box<Expr>,
        /// Field name
        field: Text,
        /// Which bound variables are referenced
        bound_var_refs: List<Text>,
    },

    /// Binary operation involving bound variable (useful for arithmetic)
    BinaryOp {
        /// The operation
        op: BinOp,
        /// Left operand
        left: Box<Expr>,
        /// Right operand
        right: Box<Expr>,
        /// Which bound variables are referenced
        bound_var_refs: List<Text>,
    },
}

impl PatternTrigger {
    /// Get the bound variable references for this trigger
    pub fn bound_var_refs(&self) -> &List<Text> {
        match self {
            PatternTrigger::FunctionApp { bound_var_refs, .. } => bound_var_refs,
            PatternTrigger::MethodCall { bound_var_refs, .. } => bound_var_refs,
            PatternTrigger::IndexAccess { bound_var_refs, .. } => bound_var_refs,
            PatternTrigger::FieldAccess { bound_var_refs, .. } => bound_var_refs,
            PatternTrigger::BinaryOp { bound_var_refs, .. } => bound_var_refs,
        }
    }

    /// Check if this trigger references a specific bound variable
    pub fn references_var(&self, var_name: &str) -> bool {
        self.bound_var_refs().iter().any(|v| v.as_str() == var_name)
    }

    /// Get the priority score for this trigger (higher = better pattern)
    ///
    /// Function applications and method calls are preferred over arithmetic.
    pub fn priority(&self) -> u32 {
        match self {
            PatternTrigger::FunctionApp { .. } => 100,
            PatternTrigger::MethodCall { .. } => 90,
            PatternTrigger::IndexAccess { .. } => 80,
            PatternTrigger::FieldAccess { .. } => 70,
            PatternTrigger::BinaryOp { .. } => 50,
        }
    }

    /// Diagnose this trigger against the quantifier's bound-variable
    /// set. Returns a list of diagnostics describing structural
    /// defects that would make Z3 either ignore the trigger or
    /// generate a matching loop.
    ///
    /// The diagnostic surface is the fundamental fix for the
    /// "quantifier performance cliff": users (and the auto-extractor)
    /// sometimes ship triggers that look right but silently fail to
    /// instantiate because they don't cover every bound variable,
    /// or they rely on an interpreted operator (Z3 never
    /// instantiates on interpreted heads). This function lets both
    /// the auto-extractor and user-provided `@trigger(…)` terms
    /// (once the grammar is wired) emit actionable diagnostics
    /// instead of silently degrading into full-quantifier search.
    ///
    /// Empty return = trigger is valid.
    ///
    /// See `docs/verification/performance.md §4` (trigger
    /// troubleshooting).
    pub fn diagnose_against(&self, bound_vars: &[Text]) -> Vec<TriggerDiagnostic> {
        let mut diags = Vec::new();

        // Diagnostic 1: trigger must mention at least one bound var.
        // A trigger that references no bound variables never fires.
        let refs = self.bound_var_refs();
        if refs.is_empty() {
            diags.push(TriggerDiagnostic::NoBoundVarsReferenced);
        }

        // Diagnostic 2: trigger should cover every bound variable.
        // If it mentions only a subset, Z3 can only instantiate the
        // covered variables — the others are left existentially
        // quantified, which often means the quantifier doesn't
        // actually fire.
        let covered: std::collections::HashSet<&str> = refs.iter().map(|t| t.as_str()).collect();
        let missing: Vec<Text> = bound_vars
            .iter()
            .filter(|v| !covered.contains(v.as_str()))
            .cloned()
            .collect();
        if !missing.is_empty() {
            diags.push(TriggerDiagnostic::MissingBoundVars(missing));
        }

        // Diagnostic 3: interpreted-head triggers never fire in Z3.
        // Arithmetic `x + y` / `x <= y` / `x = y` are interpreted.
        // Z3 does not instantiate on interpreted heads — a BinaryOp
        // trigger is therefore *always* dead code. Flag it so the
        // caller either wraps the operand in an uninterpreted
        // function or drops the trigger entirely.
        if matches!(self, PatternTrigger::BinaryOp { .. }) {
            diags.push(TriggerDiagnostic::InterpretedHead);
        }

        diags
    }
}

/// A single defect found by [`PatternTrigger::diagnose_against`].
///
/// Emitted into the W502 / W503 / W504 diagnostic surface when the
/// `@trigger(…)` attribute is enabled and a trigger fails
/// validation. Each variant carries enough context for the
/// compiler's diagnostic renderer to produce an actionable message
/// pointing at the trigger's source span.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TriggerDiagnostic {
    /// The trigger references no bound variables — it will never
    /// fire. Usually a sign the user meant to match an outer-scope
    /// term and the trigger syntax is off.
    NoBoundVarsReferenced,

    /// The trigger only partially covers the quantified variables;
    /// listed variables are not mentioned. Z3 cannot instantiate
    /// the missing variables through this trigger alone.
    MissingBoundVars(Vec<Text>),

    /// The trigger's outermost head is an interpreted operator
    /// (arithmetic `+` / `*` / `<=`, Boolean `and` / `or`,
    /// equality `=`). Z3 never instantiates on interpreted heads,
    /// so an interpreted-head trigger is dead code.
    InterpretedHead,
}

impl TriggerDiagnostic {
    /// A short machine-readable tag for the diagnostic, used by
    /// the CLI / LSP renderers to key their explanation strings.
    pub fn tag(&self) -> &'static str {
        match self {
            Self::NoBoundVarsReferenced => "W502",
            Self::MissingBoundVars(_) => "W503",
            Self::InterpretedHead => "W504",
        }
    }

    /// Human-readable single-line summary.
    pub fn summary(&self) -> Text {
        match self {
            Self::NoBoundVarsReferenced => {
                Text::from("trigger references no bound variables — it will never fire")
            }
            Self::MissingBoundVars(missing) => Text::from(format!(
                "trigger does not cover bound variable(s): {}",
                missing
                    .iter()
                    .map(|v| v.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            )),
            Self::InterpretedHead => Text::from(
                "trigger's outermost head is an interpreted operator — \
                 Z3 never instantiates on interpreted heads",
            ),
        }
    }
}

/// Pattern extraction context for traversing quantifier bodies
struct PatternExtractor {
    /// Bound variable names to look for
    bound_vars: List<Text>,
    /// Collected triggers
    triggers: List<PatternTrigger>,
    /// Seen expressions (to avoid duplicates)
    seen_exprs: std::collections::HashSet<String>,
}

impl PatternExtractor {
    fn new(bound_vars: &[Text]) -> Self {
        Self {
            bound_vars: bound_vars.iter().cloned().collect(),
            triggers: List::new(),
            seen_exprs: std::collections::HashSet::new(),
        }
    }

    /// Extract pattern triggers from a quantifier body expression
    fn extract(&mut self, body: &Expr) {
        self.visit_expr(body);
    }

    /// Collect all bound variable references in an expression
    fn collect_bound_var_refs(&self, expr: &Expr) -> List<Text> {
        let mut refs = List::new();
        self.collect_refs_recursive(expr, &mut refs);
        refs
    }

    fn collect_refs_recursive(&self, expr: &Expr, refs: &mut List<Text>) {
        match &expr.kind {
            ExprKind::Path(path) => {
                if let Some(ident) = path.as_ident() {
                    let name = ident.as_str();
                    if self.bound_vars.iter().any(|v| v.as_str() == name) {
                        if !refs.iter().any(|r| r.as_str() == name) {
                            refs.push(name.to_text());
                        }
                    }
                }
            }
            ExprKind::Binary { left, right, .. } => {
                self.collect_refs_recursive(left, refs);
                self.collect_refs_recursive(right, refs);
            }
            ExprKind::Unary { expr, .. } => {
                self.collect_refs_recursive(expr, refs);
            }
            ExprKind::Call { func, args, .. } => {
                self.collect_refs_recursive(func, refs);
                for arg in args.iter() {
                    self.collect_refs_recursive(arg, refs);
                }
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                self.collect_refs_recursive(receiver, refs);
                for arg in args.iter() {
                    self.collect_refs_recursive(arg, refs);
                }
            }
            ExprKind::Index { expr, index } => {
                self.collect_refs_recursive(expr, refs);
                self.collect_refs_recursive(index, refs);
            }
            ExprKind::Field { expr, .. } => {
                self.collect_refs_recursive(expr, refs);
            }
            ExprKind::Paren(inner) => {
                self.collect_refs_recursive(inner, refs);
            }
            ExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                for cond in condition.conditions.iter() {
                    match cond {
                        verum_ast::expr::ConditionKind::Expr(e) => {
                            self.collect_refs_recursive(e, refs);
                        }
                        verum_ast::expr::ConditionKind::Let { value, .. } => {
                            self.collect_refs_recursive(value, refs);
                        }
                    }
                }
                if let Some(expr) = &then_branch.expr {
                    self.collect_refs_recursive(expr, refs);
                }
                if let Some(else_expr) = else_branch {
                    self.collect_refs_recursive(else_expr, refs);
                }
            }
            ExprKind::Tuple(exprs) => {
                for e in exprs.iter() {
                    self.collect_refs_recursive(e, refs);
                }
            }
            ExprKind::Cast { expr, .. } => {
                self.collect_refs_recursive(expr, refs);
            }
            _ => {}
        }
    }

    fn visit_expr(&mut self, expr: &Expr) {
        // Create a key for deduplication
        let expr_key = format!("{:?}", expr.kind);

        match &expr.kind {
            ExprKind::Call { func, args, .. } => {
                // Check if any args reference bound variables
                let bound_var_refs = self.collect_bound_var_refs_from_slice(args);
                if !bound_var_refs.is_empty() && !self.seen_exprs.contains(&expr_key) {
                    self.seen_exprs.insert(expr_key);

                    // Extract function name
                    if let Some(func_name) = self.extract_func_name(func) {
                        self.triggers.push(PatternTrigger::FunctionApp {
                            func_name,
                            args: args.iter().cloned().collect(),
                            bound_var_refs,
                        });
                    }
                }
                // Recurse into args
                for arg in args.iter() {
                    self.visit_expr(arg);
                }
            }

            ExprKind::MethodCall {
                receiver,
                method,
                args,
                ..
            } => {
                // Check if receiver or args reference bound variables
                let mut bound_var_refs = self.collect_bound_var_refs(receiver);
                for arg in args.iter() {
                    for r in self.collect_bound_var_refs(arg).iter() {
                        if !bound_var_refs.iter().any(|v| v.as_str() == r.as_str()) {
                            bound_var_refs.push(r.clone());
                        }
                    }
                }

                if !bound_var_refs.is_empty() && !self.seen_exprs.contains(&expr_key) {
                    self.seen_exprs.insert(expr_key);
                    self.triggers.push(PatternTrigger::MethodCall {
                        receiver: Box::new(receiver.as_ref().clone()),
                        method: method.as_str().to_text(),
                        args: args.iter().cloned().collect(),
                        bound_var_refs,
                    });
                }

                // Recurse
                self.visit_expr(receiver);
                for arg in args.iter() {
                    self.visit_expr(arg);
                }
            }

            ExprKind::Index { expr, index } => {
                // Check if index references bound variables
                let index_refs = self.collect_bound_var_refs(index);
                let base_refs = self.collect_bound_var_refs(expr);

                if (!index_refs.is_empty() || !base_refs.is_empty())
                    && !self.seen_exprs.contains(&expr_key)
                {
                    self.seen_exprs.insert(expr_key);

                    let mut bound_var_refs = index_refs;
                    for r in base_refs.iter() {
                        if !bound_var_refs.iter().any(|v| v.as_str() == r.as_str()) {
                            bound_var_refs.push(r.clone());
                        }
                    }

                    self.triggers.push(PatternTrigger::IndexAccess {
                        base: Box::new(expr.as_ref().clone()),
                        index: Box::new(index.as_ref().clone()),
                        bound_var_refs,
                    });
                }

                // Recurse
                self.visit_expr(expr);
                self.visit_expr(index);
            }

            ExprKind::Field { expr, field } => {
                // Check if expr references bound variables
                let bound_var_refs = self.collect_bound_var_refs(expr);
                if !bound_var_refs.is_empty() && !self.seen_exprs.contains(&expr_key) {
                    self.seen_exprs.insert(expr_key);
                    self.triggers.push(PatternTrigger::FieldAccess {
                        base: Box::new(expr.as_ref().clone()),
                        field: field.as_str().to_text(),
                        bound_var_refs,
                    });
                }

                self.visit_expr(expr);
            }

            ExprKind::Binary { op, left, right } => {
                // Binary ops can be useful patterns for arithmetic
                let left_refs = self.collect_bound_var_refs(left);
                let right_refs = self.collect_bound_var_refs(right);

                // Only create binary op patterns for certain operations
                let is_pattern_worthy = matches!(
                    op,
                    BinOp::Add
                        | BinOp::Sub
                        | BinOp::Mul
                        | BinOp::Div
                        | BinOp::Rem
                        | BinOp::Eq
                        | BinOp::Ne
                        | BinOp::Lt
                        | BinOp::Le
                        | BinOp::Gt
                        | BinOp::Ge
                );

                if is_pattern_worthy
                    && (!left_refs.is_empty() || !right_refs.is_empty())
                    && !self.seen_exprs.contains(&expr_key)
                {
                    self.seen_exprs.insert(expr_key);

                    let mut bound_var_refs = left_refs;
                    for r in right_refs.iter() {
                        if !bound_var_refs.iter().any(|v| v.as_str() == r.as_str()) {
                            bound_var_refs.push(r.clone());
                        }
                    }

                    self.triggers.push(PatternTrigger::BinaryOp {
                        op: *op,
                        left: Box::new(left.as_ref().clone()),
                        right: Box::new(right.as_ref().clone()),
                        bound_var_refs,
                    });
                }

                // Recurse
                self.visit_expr(left);
                self.visit_expr(right);
            }

            ExprKind::Unary { expr, .. } => {
                self.visit_expr(expr);
            }

            ExprKind::Paren(inner) => {
                self.visit_expr(inner);
            }

            ExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                for cond in condition.conditions.iter() {
                    match cond {
                        verum_ast::expr::ConditionKind::Expr(e) => self.visit_expr(e),
                        verum_ast::expr::ConditionKind::Let { value, .. } => self.visit_expr(value),
                    }
                }
                if let Some(expr) = &then_branch.expr {
                    self.visit_expr(expr);
                }
                if let Some(else_expr) = else_branch {
                    self.visit_expr(else_expr);
                }
            }

            ExprKind::Block(block) => {
                if let Some(expr) = &block.expr {
                    self.visit_expr(expr);
                }
            }

            ExprKind::Tuple(exprs) => {
                for e in exprs.iter() {
                    self.visit_expr(e);
                }
            }

            ExprKind::Cast { expr, .. } => {
                self.visit_expr(expr);
            }

            // Leaf nodes - no recursion needed
            ExprKind::Literal(_) | ExprKind::Path(_) => {}

            // Other expression types - recurse as needed
            _ => {}
        }
    }

    fn collect_bound_var_refs_from_slice(&self, exprs: &[Expr]) -> List<Text> {
        let mut refs = List::new();
        for expr in exprs.iter() {
            for r in self.collect_bound_var_refs(expr).iter() {
                if !refs.iter().any(|v: &Text| v.as_str() == r.as_str()) {
                    refs.push(r.clone());
                }
            }
        }
        refs
    }

    fn extract_func_name(&self, func: &Expr) -> Option<Text> {
        match &func.kind {
            ExprKind::Path(path) => {
                if let Some(ident) = path.as_ident() {
                    Some(ident.as_str().to_text())
                } else if !path.segments.is_empty() {
                    // Multi-segment path - use full path as name
                    let name = path
                        .segments
                        .iter()
                        .filter_map(|seg| match seg {
                            verum_ast::PathSegment::Name(ident) => Some(ident.name.as_str()),
                            _ => None,
                        })
                        .collect::<Vec<_>>()
                        .join("::");
                    Some(name.to_text())
                } else {
                    None
                }
            }
            _ => None,
        }
    }
}

/// Configuration for pattern generation
#[derive(Debug, Clone)]
pub struct PatternGenConfig {
    /// Maximum number of patterns to generate per quantifier
    pub max_patterns: usize,
    /// Minimum priority score for patterns to include
    pub min_priority: u32,
    /// Whether to generate multi-patterns (multiple terms per pattern)
    pub enable_multi_patterns: bool,
    /// Whether to include arithmetic patterns
    pub include_arithmetic: bool,
}

impl Default for PatternGenConfig {
    fn default() -> Self {
        Self {
            max_patterns: 5,
            min_priority: 50,
            enable_multi_patterns: true,
            include_arithmetic: false, // Arithmetic patterns can cause matching loops
        }
    }
}

impl<'ctx> Translator<'ctx> {
    /// Extract pattern triggers from a quantifier body.
    ///
    /// Analyzes the body expression to find function applications, method calls,
    /// and other operations that involve the bound variables. These are used
    /// to guide Z3's quantifier instantiation.
    ///
    /// # Arguments
    ///
    /// * `body` - The quantifier body expression
    /// * `bound_vars` - Names of the quantified variables
    ///
    /// # Returns
    ///
    /// List of pattern triggers ordered by priority
    pub fn extract_pattern_triggers(
        &self,
        body: &Expr,
        bound_vars: &[Text],
    ) -> List<PatternTrigger> {
        let mut extractor = PatternExtractor::new(bound_vars);
        extractor.extract(body);

        // Sort triggers by priority (highest first)
        let mut triggers = extractor.triggers;
        triggers.sort_by(|a, b| b.priority().cmp(&a.priority()));

        triggers
    }

    /// Convert pattern triggers to Z3 patterns.
    ///
    /// Takes extracted triggers and creates Z3 Pattern objects that can be
    /// passed to forall_const or exists_const.
    ///
    /// # Arguments
    ///
    /// * `triggers` - List of pattern triggers to convert
    /// * `z3_vars` - Mapping from variable names to Z3 AST nodes
    /// * `config` - Pattern generation configuration
    ///
    /// # Returns
    ///
    /// List of Z3 patterns ready for quantifier construction
    pub fn triggers_to_z3_patterns(
        &self,
        triggers: &[PatternTrigger],
        z3_vars: &Map<Text, Dynamic>,
        config: &PatternGenConfig,
    ) -> Result<List<Z3Pattern>, TranslationError> {
        let mut patterns = List::new();

        for trigger in triggers.iter() {
            // Skip low-priority triggers
            if trigger.priority() < config.min_priority {
                continue;
            }

            // Skip arithmetic if not enabled
            if !config.include_arithmetic && matches!(trigger, PatternTrigger::BinaryOp { .. }) {
                continue;
            }

            // Try to translate this trigger to a Z3 pattern
            if let Some(pattern) = self.translate_trigger_to_z3(trigger, z3_vars)? {
                patterns.push(pattern);

                // Stop if we've reached the maximum
                if patterns.len() >= config.max_patterns {
                    break;
                }
            }
        }

        Ok(patterns)
    }

    /// Translate a single trigger to a Z3 pattern.
    ///
    /// Creates a Z3 Pattern from a PatternTrigger by building the corresponding
    /// Z3 AST term and wrapping it in a Pattern.
    fn translate_trigger_to_z3(
        &self,
        trigger: &PatternTrigger,
        z3_vars: &Map<Text, Dynamic>,
    ) -> Result<Option<Z3Pattern>, TranslationError> {
        match trigger {
            PatternTrigger::FunctionApp {
                func_name, args, ..
            } => {
                // Create uninterpreted function with Int args and Int return
                // This is a simplification - ideally we'd track types
                let arg_sorts: List<Sort> = args.iter().map(|_| Sort::int()).collect();
                let arg_sort_refs: List<&Sort> = arg_sorts.iter().collect();
                let return_sort = Sort::int();

                let func_decl = FuncDecl::new(
                    Symbol::String(func_name.to_string()),
                    &arg_sort_refs,
                    &return_sort,
                );

                // Translate arguments, substituting bound variables
                let mut z3_args: List<Dynamic> = List::new();
                for arg in args.iter() {
                    let z3_arg = self.translate_pattern_arg(arg, z3_vars)?;
                    z3_args.push(z3_arg);
                }

                // Apply function
                let z3_arg_refs: List<&dyn Ast> = z3_args.iter().map(|a| a as &dyn Ast).collect();
                let app = func_decl.apply(&z3_arg_refs);

                Ok(Some(Z3Pattern::new(&[&app])))
            }

            PatternTrigger::MethodCall {
                receiver,
                method,
                args,
                ..
            } => {
                // Encode method call as function: method(receiver, args...)
                let total_args = 1 + args.len();
                let arg_sorts: List<Sort> = (0..total_args).map(|_| Sort::int()).collect();
                let arg_sort_refs: List<&Sort> = arg_sorts.iter().collect();
                let return_sort = Sort::int();

                let func_decl = FuncDecl::new(
                    Symbol::String(method.to_string()),
                    &arg_sort_refs,
                    &return_sort,
                );

                // Translate receiver and args
                let mut z3_args: List<Dynamic> = List::new();
                z3_args.push(self.translate_pattern_arg(receiver, z3_vars)?);
                for arg in args.iter() {
                    z3_args.push(self.translate_pattern_arg(arg, z3_vars)?);
                }

                let z3_arg_refs: List<&dyn Ast> = z3_args.iter().map(|a| a as &dyn Ast).collect();
                let app = func_decl.apply(&z3_arg_refs);

                Ok(Some(Z3Pattern::new(&[&app])))
            }

            PatternTrigger::IndexAccess { base, index, .. } => {
                // Encode as array select: select(base, index)
                let base_z3 = self.translate_pattern_arg(base, z3_vars)?;
                let index_z3 = self.translate_pattern_arg(index, z3_vars)?;

                // Try to get the index as Int
                if let Some(index_int) = index_z3.as_int() {
                    // Create select function
                    let select_decl = FuncDecl::new(
                        Symbol::String("select".to_string()),
                        &[&Sort::array(&Sort::int(), &Sort::int()), &Sort::int()],
                        &Sort::int(),
                    );

                    let app = select_decl.apply(&[&base_z3 as &dyn Ast, &index_int as &dyn Ast]);
                    Ok(Some(Z3Pattern::new(&[&app])))
                } else {
                    // Fall back to uninterpreted function
                    let select_decl = FuncDecl::new(
                        Symbol::String("index".to_string()),
                        &[&Sort::int(), &Sort::int()],
                        &Sort::int(),
                    );

                    let app = select_decl.apply(&[&base_z3 as &dyn Ast, &index_z3 as &dyn Ast]);
                    Ok(Some(Z3Pattern::new(&[&app])))
                }
            }

            PatternTrigger::FieldAccess { base, field, .. } => {
                // Encode field access as function: field(base)
                let func_decl = FuncDecl::new(
                    Symbol::String(format!("field_{}", field)),
                    &[&Sort::int()],
                    &Sort::int(),
                );

                let base_z3 = self.translate_pattern_arg(base, z3_vars)?;
                let app = func_decl.apply(&[&base_z3 as &dyn Ast]);

                Ok(Some(Z3Pattern::new(&[&app])))
            }

            PatternTrigger::BinaryOp {
                op, left, right, ..
            } => {
                // For binary ops, we need to be careful - only create patterns
                // for operations that won't cause matching loops
                let left_z3 = self.translate_pattern_arg(left, z3_vars)?;
                let right_z3 = self.translate_pattern_arg(right, z3_vars)?;

                // Only handle if we can get both as Int
                if let (Some(left_int), Some(right_int)) = (left_z3.as_int(), right_z3.as_int()) {
                    let result: Dynamic = match op {
                        BinOp::Add => Dynamic::from_ast(&(left_int.clone() + right_int.clone())),
                        BinOp::Sub => Dynamic::from_ast(&(left_int.clone() - right_int.clone())),
                        BinOp::Mul => Dynamic::from_ast(&(left_int.clone() * right_int.clone())),
                        _ => return Ok(None), // Skip other ops for patterns
                    };

                    // Note: Arithmetic patterns can be problematic for MBQI
                    // Only return if explicitly enabled in config
                    Ok(Some(Z3Pattern::new(&[&result])))
                } else {
                    Ok(None)
                }
            }
        }
    }

    /// Translate a pattern argument to Z3, using bound variable mappings.
    fn translate_pattern_arg(
        &self,
        expr: &Expr,
        z3_vars: &Map<Text, Dynamic>,
    ) -> Result<Dynamic, TranslationError> {
        match &expr.kind {
            ExprKind::Path(path) => {
                if let Some(ident) = path.as_ident() {
                    let name = ident.as_str();

                    // Check if it's a bound variable
                    if let Some(z3_var) = z3_vars.get(&name.to_text()) {
                        return Ok(z3_var.clone());
                    }

                    // Check if it's already bound in the translator
                    if let Maybe::Some(var) = self.bindings.get(&name.to_text()) {
                        return Ok(var.clone());
                    }

                    // Create a fresh constant
                    let int_var = Int::new_const(name);
                    Ok(Dynamic::from_ast(&int_var))
                } else {
                    // Complex (multi-segment) path: canonicalise by
                    // joining segment names with dots — span-insensitive
                    // because segment identifiers are compared by name.
                    // The previous `{:?}` emitted AST Debug text that
                    // includes byte-offset spans, so two occurrences of
                    // the same path at different source positions
                    // denoted different Z3 constants — a latent
                    // span-drift bug identical in spirit to the
                    // `length_` keys fixed separately.
                    let segs: Vec<String> = path
                        .segments
                        .iter()
                        .map(|s| match s {
                            verum_ast::PathSegment::Name(id) => id.name.as_str().to_string(),
                            verum_ast::PathSegment::SelfValue => "self".to_string(),
                            verum_ast::PathSegment::Super => "super".to_string(),
                            verum_ast::PathSegment::Cog => "cog".to_string(),
                            verum_ast::PathSegment::Relative => ".".to_string(),
                        })
                        .collect();
                    let path_str = format!("path_{}", segs.join("."));
                    if let Some(sort) = self.variant_path_sort(&segs) {
                        return Ok(z3::ast::Dynamic::new_const(path_str.as_str(), &sort));
                    }
                    Self::trace_path_sort_fallback(path_str.as_str());
                    let int_var = Int::new_const(path_str.as_str());
                    Ok(Dynamic::from_ast(&int_var))
                }
            }

            ExprKind::Literal(lit) => self.translate_literal(lit),

            ExprKind::Binary { op, left, right } => self.translate_binary_op(*op, left, right),

            ExprKind::Unary { op, expr } => self.translate_unary_op(*op, expr),

            ExprKind::Paren(inner) => self.translate_pattern_arg(inner, z3_vars),

            _ => {
                // Same canonicalisation rationale as the complex-path
                // arm above: pretty-print instead of Debug-format to
                // strip spans and ensure a single Z3 symbol per
                // distinct surface expression.
                let expr_str = format!("expr_{}", verum_ast::pretty::format_expr(expr));
                let int_var = Int::new_const(expr_str.as_str());
                Ok(Dynamic::from_ast(&int_var))
            }
        }
    }

    /// Group triggers into multi-patterns.
    ///
    /// Multi-patterns require multiple terms to match before instantiation.
    /// This can help avoid unnecessary instantiations.
    ///
    /// Triggers that share the same bound variables are grouped together.
    pub fn group_triggers(&self, triggers: &[PatternTrigger]) -> List<List<PatternTrigger>> {
        let mut groups: List<List<PatternTrigger>> = List::new();
        let mut used: std::collections::HashSet<usize> = std::collections::HashSet::new();

        for (i, trigger) in triggers.iter().enumerate() {
            if used.contains(&i) {
                continue;
            }

            let mut group = List::new();
            group.push(trigger.clone());
            used.insert(i);

            // Find other triggers that share bound variables
            let refs = trigger.bound_var_refs();
            for (j, other) in triggers.iter().enumerate().skip(i + 1) {
                if used.contains(&j) {
                    continue;
                }

                let other_refs = other.bound_var_refs();

                // Check for overlap
                let has_overlap = refs
                    .iter()
                    .any(|r| other_refs.iter().any(|o| r.as_str() == o.as_str()));

                if has_overlap {
                    group.push(other.clone());
                    used.insert(j);
                }
            }

            groups.push(group);
        }

        groups
    }

    /// Create Z3 multi-patterns from trigger groups.
    ///
    /// Each group becomes a single Z3 Pattern containing multiple terms.
    pub fn groups_to_z3_multi_patterns(
        &self,
        groups: &[List<PatternTrigger>],
        z3_vars: &Map<Text, Dynamic>,
    ) -> Result<List<Z3Pattern>, TranslationError> {
        let mut patterns = List::new();

        for group in groups.iter() {
            let mut terms: List<Dynamic> = List::new();

            for trigger in group.iter() {
                if let Some(pattern) = self.translate_trigger_to_z3(trigger, z3_vars)? {
                    // Extract the terms from the pattern
                    // Note: Z3 Pattern API doesn't expose terms, so we translate directly
                    if let Some(term) = self.trigger_to_z3_term(trigger, z3_vars)? {
                        terms.push(term);
                    }
                }
            }

            if !terms.is_empty() {
                // Create multi-pattern with all terms
                let term_refs: List<&dyn Ast> = terms.iter().map(|t| t as &dyn Ast).collect();
                let pattern = Z3Pattern::new(&term_refs);
                patterns.push(pattern);
            }
        }

        Ok(patterns)
    }

    /// Convert a trigger to a Z3 term (without wrapping in Pattern).
    fn trigger_to_z3_term(
        &self,
        trigger: &PatternTrigger,
        z3_vars: &Map<Text, Dynamic>,
    ) -> Result<Option<Dynamic>, TranslationError> {
        match trigger {
            PatternTrigger::FunctionApp {
                func_name, args, ..
            } => {
                let arg_sorts: List<Sort> = args.iter().map(|_| Sort::int()).collect();
                let arg_sort_refs: List<&Sort> = arg_sorts.iter().collect();
                let return_sort = Sort::int();

                let func_decl = FuncDecl::new(
                    Symbol::String(func_name.to_string()),
                    &arg_sort_refs,
                    &return_sort,
                );

                let mut z3_args: List<Dynamic> = List::new();
                for arg in args.iter() {
                    z3_args.push(self.translate_pattern_arg(arg, z3_vars)?);
                }

                let z3_arg_refs: List<&dyn Ast> = z3_args.iter().map(|a| a as &dyn Ast).collect();
                let app = func_decl.apply(&z3_arg_refs);

                Ok(Some(app))
            }

            PatternTrigger::MethodCall {
                receiver,
                method,
                args,
                ..
            } => {
                let total_args = 1 + args.len();
                let arg_sorts: List<Sort> = (0..total_args).map(|_| Sort::int()).collect();
                let arg_sort_refs: List<&Sort> = arg_sorts.iter().collect();
                let return_sort = Sort::int();

                let func_decl = FuncDecl::new(
                    Symbol::String(method.to_string()),
                    &arg_sort_refs,
                    &return_sort,
                );

                let mut z3_args: List<Dynamic> = List::new();
                z3_args.push(self.translate_pattern_arg(receiver, z3_vars)?);
                for arg in args.iter() {
                    z3_args.push(self.translate_pattern_arg(arg, z3_vars)?);
                }

                let z3_arg_refs: List<&dyn Ast> = z3_args.iter().map(|a| a as &dyn Ast).collect();
                let app = func_decl.apply(&z3_arg_refs);

                Ok(Some(app))
            }

            PatternTrigger::IndexAccess { base, index, .. } => {
                let base_z3 = self.translate_pattern_arg(base, z3_vars)?;
                let index_z3 = self.translate_pattern_arg(index, z3_vars)?;

                let select_decl = FuncDecl::new(
                    Symbol::String("index".to_string()),
                    &[&Sort::int(), &Sort::int()],
                    &Sort::int(),
                );

                let app = select_decl.apply(&[&base_z3 as &dyn Ast, &index_z3 as &dyn Ast]);
                Ok(Some(app))
            }

            PatternTrigger::FieldAccess { base, field, .. } => {
                let func_decl = FuncDecl::new(
                    Symbol::String(format!("field_{}", field)),
                    &[&Sort::int()],
                    &Sort::int(),
                );

                let base_z3 = self.translate_pattern_arg(base, z3_vars)?;
                let app = func_decl.apply(&[&base_z3 as &dyn Ast]);

                Ok(Some(app))
            }

            PatternTrigger::BinaryOp {
                op, left, right, ..
            } => {
                let left_z3 = self.translate_pattern_arg(left, z3_vars)?;
                let right_z3 = self.translate_pattern_arg(right, z3_vars)?;

                if let (Some(left_int), Some(right_int)) = (left_z3.as_int(), right_z3.as_int()) {
                    let result: Dynamic = match op {
                        BinOp::Add => Dynamic::from_ast(&(left_int.clone() + right_int.clone())),
                        BinOp::Sub => Dynamic::from_ast(&(left_int.clone() - right_int.clone())),
                        BinOp::Mul => Dynamic::from_ast(&(left_int.clone() * right_int.clone())),
                        _ => return Ok(None),
                    };
                    Ok(Some(result))
                } else {
                    Ok(None)
                }
            }
        }
    }
}

#[cfg(test)]
mod trigger_diagnostic_tests {
    use super::*;

    fn sample_trigger_with_refs(refs: Vec<&str>) -> PatternTrigger {
        // Build a FunctionApp trigger whose bound_var_refs is the
        // given list. Args are unused by the diagnostic path so we
        // can leave them empty.
        let mut refs_list = List::new();
        for r in refs {
            refs_list.push(Text::from(r));
        }
        PatternTrigger::FunctionApp {
            func_name: Text::from("f"),
            args: List::new(),
            bound_var_refs: refs_list,
        }
    }

    #[test]
    fn trigger_with_no_refs_emits_w502() {
        let t = sample_trigger_with_refs(vec![]);
        let bound_vars = vec![Text::from("x")];
        let diags = t.diagnose_against(&bound_vars);
        assert!(
            diags
                .iter()
                .any(|d| matches!(d, TriggerDiagnostic::NoBoundVarsReferenced)),
            "expected NoBoundVarsReferenced diagnostic"
        );
        assert_eq!(diags[0].tag(), "W502");
    }

    #[test]
    fn trigger_missing_bound_var_emits_w503() {
        let t = sample_trigger_with_refs(vec!["x"]);
        let bound_vars = vec![Text::from("x"), Text::from("y"), Text::from("z")];
        let diags = t.diagnose_against(&bound_vars);
        let missing = diags.iter().find_map(|d| match d {
            TriggerDiagnostic::MissingBoundVars(m) => Some(m.clone()),
            _ => None,
        });
        let missing = missing.expect("expected MissingBoundVars diagnostic");
        let missing_names: Vec<&str> = missing.iter().map(|t| t.as_str()).collect();
        assert!(missing_names.contains(&"y"));
        assert!(missing_names.contains(&"z"));
        assert!(!missing_names.contains(&"x"));
    }

    #[test]
    fn interpreted_head_trigger_emits_w504() {
        use verum_ast::literal::Literal;
        use verum_ast::span::Span;
        let lit_zero = Expr::literal(Literal::int(0, Span::dummy()));
        let t = PatternTrigger::BinaryOp {
            op: BinOp::Add,
            left: Box::new(lit_zero.clone()),
            right: Box::new(lit_zero),
            bound_var_refs: {
                let mut l = List::new();
                l.push(Text::from("x"));
                l
            },
        };
        let bound_vars = vec![Text::from("x")];
        let diags = t.diagnose_against(&bound_vars);
        assert!(
            diags
                .iter()
                .any(|d| matches!(d, TriggerDiagnostic::InterpretedHead)),
            "expected InterpretedHead diagnostic for BinaryOp trigger"
        );
        let w504 = diags
            .iter()
            .find(|d| matches!(d, TriggerDiagnostic::InterpretedHead))
            .unwrap();
        assert_eq!(w504.tag(), "W504");
    }

    #[test]
    fn valid_trigger_emits_no_diagnostics() {
        let t = sample_trigger_with_refs(vec!["x", "y"]);
        let bound_vars = vec![Text::from("x"), Text::from("y")];
        let diags = t.diagnose_against(&bound_vars);
        assert!(
            diags.is_empty(),
            "valid trigger should produce no diagnostics, got {:?}",
            diags
        );
    }

    #[test]
    fn diagnostic_summary_mentions_missing_variable_names() {
        let diag = TriggerDiagnostic::MissingBoundVars(vec![Text::from("a"), Text::from("b")]);
        let msg = diag.summary();
        assert!(msg.as_str().contains("a"));
        assert!(msg.as_str().contains("b"));
    }

    /// A type the translator cannot model gets an OPAQUE sort, and two
    /// values of the same shape share it.
    ///
    /// The tag is what makes the sort meaningful: without it every
    /// unmodellable value would land in one sort and the solver could
    /// equate a list with a function. With it, `Verum!Generic` and
    /// `Verum!Function` are distinct, and the solver knows only that —
    /// which is exactly what is true.
    #[test]
    fn unmodellable_kinds_get_distinct_opaque_tags() {
        use verum_ast::ty::TypeKind;

        assert_eq!(Translator::type_kind_tag(&TypeKind::Unit), "Unit");
        assert_eq!(Translator::type_kind_tag(&TypeKind::Char), "Char");
        assert_eq!(Translator::type_kind_tag(&TypeKind::Never), "Never");

        // Distinctness is the property that matters: a tag table where
        // two shapes collide would let the solver conflate them.
        let tags = [
            Translator::type_kind_tag(&TypeKind::Unit),
            Translator::type_kind_tag(&TypeKind::Never),
            Translator::type_kind_tag(&TypeKind::Char),
        ];
        let mut seen = std::collections::HashSet::new();
        for t in tags {
            assert!(seen.insert(t), "tag `{}` used for two kinds", t);
        }
    }
}
