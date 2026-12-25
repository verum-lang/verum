//! Host-side cvc5 1.5.0 adapter. The default build exposes configuration and
//! returns NotAvailable. Select cvc5-system or cvc5-vendored for live queries.

use verum_common::{List, Map, Maybe, Text};
use serde::{Deserialize, Serialize};

#[cfg(feature = "cvc5-ffi")]
mod native;
#[cfg(feature = "cvc5-ffi")]
pub use native::{Cvc5Backend, Cvc5Model, Cvc5Sort, Cvc5Term};

// ==================== Core Configuration ====================

/// CVC5 configuration with full feature support
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct Cvc5Config {
    /// SMT-LIB logic (QF_LIA, QF_LRA, QF_BV, QF_NRA, etc.)
    pub logic: SmtLogic,
    /// Global timeout in milliseconds
    pub timeout_ms: Maybe<u64>,
    /// Enable incremental solving
    pub incremental: bool,
    /// Produce models for SAT results
    pub produce_models: bool,
    /// Produce proofs for UNSAT results
    pub produce_proofs: bool,
    /// Produce unsat cores
    pub produce_unsat_cores: bool,
    /// Enable preprocessing
    pub preprocessing: bool,
    /// Quantifier instantiation strategy
    pub quantifier_mode: QuantifierMode,
    /// Random seed for reproducibility
    pub random_seed: Maybe<u32>,
    /// Verbosity level (0-5)
    pub verbosity: u32,
}

impl Default for Cvc5Config {
    fn default() -> Self {
        Self {
            logic: SmtLogic::ALL,
            timeout_ms: Maybe::Some(30000), // 30s default
            incremental: true,
            produce_models: true,
            produce_proofs: true,
            produce_unsat_cores: true,
            preprocessing: true,
            quantifier_mode: QuantifierMode::Auto,
            random_seed: Maybe::None,
            verbosity: 0,
        }
    }
}

// `SmtLogic` and its `SmtLogicMeta` projection live in
// `crate::backend_trait` — re-exported here so existing
// `cvc5_backend::SmtLogic` callers (config.rs, the ALL_LOGICS scan,
// the type-alias `Cvc5SmtLogic`) continue to compile unchanged. The
// canonical `from_str` is case-insensitive (it absorbs the historical
// cvc5 behaviour), so this re-export does not narrow any caller's
// accept set.
pub use crate::backend_trait::{SmtLogic, SmtLogicMeta};

/// Per-variant projection for [`QuantifierMode`].
///
/// `name` is the canonical lowercase identifier returned by `as_str`
/// (matches CVC5's `--quant-instantiate-mode` flag value); `aliases`
/// carries the dash/underscore variants accepted by `from_str` —
/// only `EMatching` has aliases (`"e-matching"`, `"e_matching"`),
/// the rest are single-form.
#[derive(Debug, Clone, Copy)]
pub struct QuantifierModeMeta {
    pub name: &'static str,
    pub aliases: &'static [&'static str],
}

impl QuantifierMode {
    pub const ALL: &'static [Self] = &[
        Self::Auto,
        Self::None,
        Self::EMatching,
        Self::CEGQI,
        Self::MBQI,
    ];

    pub const fn meta(self) -> QuantifierModeMeta {
        match self {
            Self::Auto => QuantifierModeMeta {
                name: "auto",
                aliases: &[],
            },
            Self::None => QuantifierModeMeta {
                name: "none",
                aliases: &[],
            },
            Self::EMatching => QuantifierModeMeta {
                name: "ematching",
                aliases: &["e-matching", "e_matching"],
            },
            Self::CEGQI => QuantifierModeMeta {
                name: "cegqi",
                aliases: &[],
            },
            Self::MBQI => QuantifierModeMeta {
                name: "mbqi",
                aliases: &[],
            },
        }
    }

    /// Canonical lowercase name. Closes a drift defect: previously
    /// `from_str` was present but no symmetric `as_str` existed, so
    /// callers had no way to format a `QuantifierMode` back into
    /// the CVC5 flag form.
    #[inline]
    pub const fn as_str(&self) -> &'static str {
        self.meta().name
    }

    /// Parse a quantifier-mode name (case-insensitive). The same
    /// names CVC5's `--quant-instantiate-mode` flag accepts:
    /// `auto`, `none`, `ematching` (also `e-matching` /
    /// `e_matching`), `cegqi`, `mbqi`. Returns `None` for unknown
    /// names so the caller can fall back to `Auto`.
    pub fn from_str(s: &str) -> Option<Self> {
        let lower = s.to_ascii_lowercase();
        for v in Self::ALL {
            let m = v.meta();
            if m.name == lower.as_str() {
                return Some(*v);
            }
            for alias in m.aliases {
                if *alias == lower.as_str() {
                    return Some(*v);
                }
            }
        }
        None
    }
}

/// Quantifier instantiation modes
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum QuantifierMode {
    /// Automatic selection
    Auto,
    /// No quantifier instantiation
    None,
    /// E-matching with patterns
    EMatching,
    /// Counterexample-guided quantifier instantiation
    CEGQI,
    /// Model-based quantifier instantiation
    MBQI,
}

// ==================== Error Types ====================

/// CVC5 error types
#[derive(Debug, thiserror::Error)]
pub enum Cvc5Error {    /// CVC5 is not available (library not installed or feature not enabled)
    #[error("CVC5 not available: {0}")]
    NotAvailable(String),

    #[error("initialization failed: {0}")]
    InitializationFailed(String),

    #[error("configuration error: {0}")]
    ConfigurationError(String),

    #[error("term construction error: {0}")]
    TermConstructionError(String),

    #[error("model error: {0}")]
    ModelError(String),

    #[error("cvc5 failed in {operation}: {message}")]
    Native {
        operation: &'static str,
        message: String,
    },

    #[error("stack underflow")]
    StackUnderflow,

    #[error("timeout after {0}ms")]
    Timeout(u64),

    #[error("unsupported operation: {0}")]
    Unsupported(String),
}

#[cfg(not(feature = "cvc5-ffi"))]
#[derive(Debug)]
pub struct Cvc5Backend {
    stats: Cvc5Stats,
}

#[cfg(not(feature = "cvc5-ffi"))]
#[derive(Debug, Clone)]
pub struct Cvc5Term(());

#[cfg(not(feature = "cvc5-ffi"))]
#[derive(Debug, Clone)]
pub struct Cvc5Sort(());

#[cfg(not(feature = "cvc5-ffi"))]
#[derive(Debug)]
pub struct Cvc5Model(());

// Implementation when cvc5-ffi feature is NOT enabled
#[cfg(not(feature = "cvc5-ffi"))]
impl Cvc5Backend {
    pub fn new(_config: Cvc5Config) -> Result<Self, Cvc5Error> {
        Err(Cvc5Error::NotAvailable(
            "Enable cvc5-system or cvc5-vendored for a native cvc5 solver".into(),
        ))
    }

    pub fn assert(&mut self, _term: &Cvc5Term) -> Result<(), Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn assert_and_track(&mut self, _term: &Cvc5Term, _label: &Text) -> Result<(), Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn check_sat(&mut self) -> Result<SatResult, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn check_sat_assuming(
        &mut self,
        _assumptions: &[Cvc5Term],
    ) -> Result<SatResult, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn get_model(&self) -> Result<Cvc5Model, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn eval(&self, _term: &Cvc5Term) -> Result<Cvc5Value, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn get_unsat_core(&self) -> Result<List<Cvc5Term>, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn push(&mut self) -> Result<(), Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn pop(&mut self, _n: usize) -> Result<(), Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn mk_const(&mut self, _name: &Text, _sort: Cvc5Sort) -> Result<Cvc5Term, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn mk_int_val(&mut self, _value: i64) -> Result<Cvc5Term, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn mk_real_val(&mut self, _num: i64, _den: i64) -> Result<Cvc5Term, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn mk_bool_val(&mut self, _value: bool) -> Result<Cvc5Term, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn mk_add(&mut self, _args: &[Cvc5Term]) -> Result<Cvc5Term, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn mk_sub(&mut self, _args: &[Cvc5Term]) -> Result<Cvc5Term, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn mk_mul(&mut self, _args: &[Cvc5Term]) -> Result<Cvc5Term, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn mk_div(&mut self, _left: &Cvc5Term, _right: &Cvc5Term) -> Result<Cvc5Term, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn mk_eq(&mut self, _left: &Cvc5Term, _right: &Cvc5Term) -> Result<Cvc5Term, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn mk_lt(&mut self, _left: &Cvc5Term, _right: &Cvc5Term) -> Result<Cvc5Term, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn mk_le(&mut self, _left: &Cvc5Term, _right: &Cvc5Term) -> Result<Cvc5Term, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn mk_gt(&mut self, _left: &Cvc5Term, _right: &Cvc5Term) -> Result<Cvc5Term, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn mk_ge(&mut self, _left: &Cvc5Term, _right: &Cvc5Term) -> Result<Cvc5Term, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn mk_and(&mut self, _args: &[Cvc5Term]) -> Result<Cvc5Term, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn mk_or(&mut self, _args: &[Cvc5Term]) -> Result<Cvc5Term, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn mk_not(&mut self, _term: &Cvc5Term) -> Result<Cvc5Term, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn mk_implies(
        &mut self,
        _left: &Cvc5Term,
        _right: &Cvc5Term,
    ) -> Result<Cvc5Term, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn mk_forall(
        &mut self,
        _vars: &[Cvc5Term],
        _body: &Cvc5Term,
    ) -> Result<Cvc5Term, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn mk_exists(
        &mut self,
        _vars: &[Cvc5Term],
        _body: &Cvc5Term,
    ) -> Result<Cvc5Term, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn mk_array_select(
        &mut self,
        _array: &Cvc5Term,
        _index: &Cvc5Term,
    ) -> Result<Cvc5Term, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn mk_array_store(
        &mut self,
        _array: &Cvc5Term,
        _index: &Cvc5Term,
        _value: &Cvc5Term,
    ) -> Result<Cvc5Term, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn bool_sort(&self) -> Cvc5Sort {
        Cvc5Sort(())
    }
    pub fn int_sort(&self) -> Cvc5Sort {
        Cvc5Sort(())
    }
    pub fn real_sort(&self) -> Cvc5Sort {
        Cvc5Sort(())
    }
    pub fn bv_sort(&self, _size: u32) -> Result<Cvc5Sort, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".into()))
    }
    pub fn array_sort(&self, _index: Cvc5Sort, _elem: Cvc5Sort) -> Result<Cvc5Sort, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".into()))
    }

    pub fn get_stats(&self) -> &Cvc5Stats {
        &self.stats
    }

    pub fn get_proof(&self) -> Result<Maybe<String>, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn get_reason_unknown(&self) -> Result<String, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn assert_formula_from_expr(
        &mut self,
        _expr: &verum_ast::expr::Expr,
    ) -> Result<(), Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }
}

// ==================== Supporting Types ====================

// `SatResult` and its `SatResultMeta` projection live in
// `crate::backend_trait` — re-exported here so existing
// `cvc5_backend::SatResult` callers (proof_search.rs, lib.rs From
// impl, the `Cvc5SatResult` alias and the `From<z3::SatResult>`
// converter) continue to compile unchanged. SMT-LIB2 wire form is
// lowercase (`"sat"`/`"unsat"`/`"unknown"`) and identical across
// every former duplicate, so this re-export is behaviour-preserving.
pub use crate::backend_trait::{SatResult, SatResultMeta};

/// Type alias preserved for backend_switcher.rs and external callers
/// that disambiguate cvc5 vs z3 verdicts at the type level. After the
/// 5-way unification this is a thin synonym for the canonical
/// `SatResult`; both names refer to the same nominal type so a value
/// can flow freely between sites.
pub type Cvc5SatResult = SatResult;

/// CVC5 value representation
#[derive(Debug, Clone)]
pub enum Cvc5Value {
    Bool(bool),
    Int(i64),
    Real(i64, i64), // numerator, denominator
    Term(String),   // Generic term representation
    Unknown,
}

/// Discriminator-only kind for [`Cvc5Value`].
///
/// Four of the variants carry payloads (a primitive datum or a
/// generic term spelling); `Unknown` is unit-only. The kind enum
/// is zero-sized so callers iterating the value-classification
/// surface (telemetry / docs / dispatch tables) can iterate
/// without supplying payload data. Same discriminator-Kind
/// pattern as `RecheckReasonKind` / `CachedVerdictKind` /
/// `CacheDecisionKind` / `KernelVerdictKind` / etc. across the
/// verification crate.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Cvc5ValueKind {
    Bool,
    Int,
    Real,
    Term,
    Unknown,
}

/// Per-kind projection for [`Cvc5ValueKind`].
///
/// `name` is the snake_case telemetry / log identifier.
/// `is_numeric` flags `Int` / `Real` (the two arithmetic-typed
/// model values); `is_definite` flags everything except `Unknown`
/// (the four kinds where the solver returned a concrete witness).
/// Cross-cutting: `is_numeric ⇒ is_definite` (every numeric value
/// is also definite); `Unknown` is the unique non-definite kind.
#[derive(Debug, Clone, Copy)]
pub struct Cvc5ValueKindMeta {
    pub name: &'static str,
    pub is_numeric: bool,
    pub is_definite: bool,
}

impl Cvc5ValueKind {
    pub const ALL: &'static [Self] = &[
        Self::Bool,
        Self::Int,
        Self::Real,
        Self::Term,
        Self::Unknown,
    ];

    pub const fn meta(self) -> Cvc5ValueKindMeta {
        match self {
            Self::Bool => Cvc5ValueKindMeta {
                name: "bool",
                is_numeric: false,
                is_definite: true,
            },
            Self::Int => Cvc5ValueKindMeta {
                name: "int",
                is_numeric: true,
                is_definite: true,
            },
            Self::Real => Cvc5ValueKindMeta {
                name: "real",
                is_numeric: true,
                is_definite: true,
            },
            Self::Term => Cvc5ValueKindMeta {
                name: "term",
                is_numeric: false,
                is_definite: true,
            },
            Self::Unknown => Cvc5ValueKindMeta {
                name: "unknown",
                is_numeric: false,
                is_definite: false,
            },
        }
    }

    #[inline]
    pub const fn name(&self) -> &'static str {
        self.meta().name
    }

    pub fn from_str(s: &str) -> Option<Self> {
        for k in Self::ALL {
            if k.meta().name == s {
                return Some(*k);
            }
        }
        None
    }

    /// True for `Int` / `Real` — the arithmetic-typed model values.
    #[inline]
    pub const fn is_numeric(&self) -> bool {
        self.meta().is_numeric
    }

    /// True for every kind except `Unknown` — the four kinds
    /// where the solver returned a concrete witness.
    #[inline]
    pub const fn is_definite(&self) -> bool {
        self.meta().is_definite
    }
}

impl Cvc5Value {
    /// Discriminator-only kind for telemetry / surface enumeration.
    pub fn kind(&self) -> Cvc5ValueKind {
        match self {
            Self::Bool(_) => Cvc5ValueKind::Bool,
            Self::Int(_) => Cvc5ValueKind::Int,
            Self::Real(_, _) => Cvc5ValueKind::Real,
            Self::Term(_) => Cvc5ValueKind::Term,
            Self::Unknown => Cvc5ValueKind::Unknown,
        }
    }

    /// True for `Int` / `Real` — the arithmetic-typed model values.
    /// Backed by `kind().is_numeric()`.
    #[inline]
    pub fn is_numeric(&self) -> bool {
        self.kind().is_numeric()
    }

    /// True for every variant except `Unknown` — the four variants
    /// where the solver returned a concrete witness. Backed by
    /// `kind().is_definite()`.
    #[inline]
    pub fn is_definite(&self) -> bool {
        self.kind().is_definite()
    }
}

#[cfg(not(feature = "cvc5-ffi"))]
impl Cvc5Model {
    pub fn eval(&self, _term: &Cvc5Term) -> Result<Cvc5Value, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn get_value(&self, _var: &Text) -> Result<Cvc5Value, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }

    pub fn to_map(&self) -> Result<Map<Text, Cvc5Value>, Cvc5Error> {
        Err(Cvc5Error::NotAvailable("CVC5 not available".to_string()))
    }
}

/// Statistics
#[derive(Debug, Clone, Default)]
pub struct Cvc5Stats {
    pub total_checks: usize,
    pub sat_count: usize,
    pub unsat_count: usize,
    pub unknown_count: usize,
    pub total_time_ms: u64,
    pub total_assertions: usize,
    pub push_count: usize,
    pub pop_count: usize,
}

// ==================== Public API ====================

/// Create CVC5 backend with default configuration
///
/// Returns `Err(Cvc5Error::NotAvailable)` if CVC5 is not installed or
/// the `cvc5-ffi` feature is not enabled.
pub fn create_cvc5_backend() -> Result<Cvc5Backend, Cvc5Error> {
    Cvc5Backend::new(Cvc5Config::default())
}

/// Create CVC5 backend for specific logic
///
/// Returns `Err(Cvc5Error::NotAvailable)` if CVC5 is not installed or
/// the `cvc5-ffi` feature is not enabled.
pub fn create_cvc5_backend_for_logic(logic: SmtLogic) -> Result<Cvc5Backend, Cvc5Error> {
    let config = Cvc5Config {
        logic,
        ..Default::default()
    };
    Cvc5Backend::new(config)
}

/// Check if CVC5 backend is available
///
/// Probe the live backend, including its native version check.
pub fn is_cvc5_available() -> bool {
    create_cvc5_backend().is_ok()
}

#[cfg(test)]
mod meta_consolidation_pins {
    use super::{Cvc5SatResult, QuantifierMode, SatResult, SmtLogic};

    // `SmtLogic` / `SatResult` round-trip + partition pins live with
    // the canonical types in `crate::backend_trait`. After the 5-way
    // unification, `cvc5_backend::SmtLogic` and `cvc5_backend::SatResult`
    // are re-exports of the same nominal types, so duplicating the
    // pins here would only test the re-export — covered by the
    // bottom `unification_alias_contract` pin instead.

    #[test]
    fn cvc5_quantifier_mode_round_trip_unique_and_alias_table() {
        assert_eq!(QuantifierMode::ALL.len(), 5);
        for v in QuantifierMode::ALL {
            let s = v.as_str();
            assert_eq!(
                QuantifierMode::from_str(s),
                Some(*v),
                "QuantifierMode::{:?}: '{}' round-trip",
                v,
                s
            );
        }
        // Wire form (matches CVC5's --quant-instantiate-mode flag).
        assert_eq!(QuantifierMode::Auto.as_str(), "auto");
        assert_eq!(QuantifierMode::None.as_str(), "none");
        assert_eq!(QuantifierMode::EMatching.as_str(), "ematching");
        assert_eq!(QuantifierMode::CEGQI.as_str(), "cegqi");
        assert_eq!(QuantifierMode::MBQI.as_str(), "mbqi");
        // Aliases — only EMatching has them. All round-trip to the
        // same variant.
        let aliases: &[(&str, QuantifierMode)] = &[
            ("e-matching", QuantifierMode::EMatching),
            ("e_matching", QuantifierMode::EMatching),
            ("E-MATCHING", QuantifierMode::EMatching),
            ("E_MATCHING", QuantifierMode::EMatching),
            ("AUTO", QuantifierMode::Auto),
        ];
        for (alias, expected) in aliases {
            assert_eq!(
                QuantifierMode::from_str(alias),
                Some(*expected),
                "alias '{}' must parse to {:?}",
                alias,
                expected
            );
        }
        // Cross-pin: only EMatching declares aliases.
        for v in QuantifierMode::ALL {
            let alias_count = v.meta().aliases.len();
            let expected = if matches!(v, QuantifierMode::EMatching) {
                2
            } else {
                0
            };
            assert_eq!(
                alias_count, expected,
                "QuantifierMode::{:?}: alias count drift",
                v
            );
        }
    }

    /// Pin: after the 5-way unification, `cvc5_backend::SmtLogic` and
    /// `cvc5_backend::SatResult` are re-exports of the canonical
    /// `backend_trait` types — and `Cvc5SatResult` is a thin synonym.
    /// Values of these aliases are fungible at the type level, so a
    /// `Cvc5SatResult` flows directly into a `SatResult`-typed slot
    /// without any conversion. If a future refactor accidentally
    /// re-introduces a distinct nominal type the let-bindings below
    /// stop compiling.
    #[test]
    fn unification_alias_contract() {
        let _: SatResult = SatResult::Sat;
        let _: SmtLogic = SmtLogic::QF_LIA;
        let _: Cvc5SatResult = SatResult::Sat;
        // SMT-LIB2 wire form is lowercase and case-insensitive
        // identifier parsing absorbed from the historical cvc5 side.
        assert_eq!(SatResult::Sat.as_str(), "sat");
        assert_eq!(SmtLogic::from_str("qf_lia"), Some(SmtLogic::QF_LIA));
        assert_eq!(SmtLogic::from_str("ALL"), Some(SmtLogic::ALL));
    }

    #[test]
    fn meta_pin_cvc5_value_kind_round_trip_and_definite_partition() {
        use super::{Cvc5Value, Cvc5ValueKind};
        assert_eq!(Cvc5ValueKind::ALL.len(), 5);
        for k in Cvc5ValueKind::ALL {
            let s = k.name();
            assert_eq!(Cvc5ValueKind::from_str(s), Some(*k));
        }
        // Wire form (snake_case for telemetry).
        assert_eq!(Cvc5ValueKind::Bool.name(), "bool");
        assert_eq!(Cvc5ValueKind::Int.name(), "int");
        assert_eq!(Cvc5ValueKind::Real.name(), "real");
        assert_eq!(Cvc5ValueKind::Term.name(), "term");
        assert_eq!(Cvc5ValueKind::Unknown.name(), "unknown");
        // is_numeric partition: Int + Real = 2.
        let numeric_count = Cvc5ValueKind::ALL
            .iter()
            .filter(|k| k.is_numeric())
            .count();
        assert_eq!(numeric_count, 2);
        // is_definite partition: 4 (everything except Unknown).
        let definite_count = Cvc5ValueKind::ALL
            .iter()
            .filter(|k| k.is_definite())
            .count();
        assert_eq!(definite_count, 4);
        // Cross-cutting: is_numeric ⇒ is_definite (every numeric
        // value is also definite).
        for k in Cvc5ValueKind::ALL {
            if k.is_numeric() {
                assert!(
                    k.is_definite(),
                    "Cvc5ValueKind::{:?}: is_numeric ⇒ is_definite",
                    k
                );
            }
        }
        // Unknown is the unique non-definite kind.
        for k in Cvc5ValueKind::ALL {
            assert_eq!(
                !k.is_definite(),
                *k == Cvc5ValueKind::Unknown,
                "Unknown is the unique non-definite kind"
            );
        }
        // Payload variant kind() agreement.
        assert_eq!(Cvc5Value::Bool(true).kind(), Cvc5ValueKind::Bool);
        assert_eq!(Cvc5Value::Int(42).kind(), Cvc5ValueKind::Int);
        assert_eq!(Cvc5Value::Real(1, 2).kind(), Cvc5ValueKind::Real);
        assert_eq!(
            Cvc5Value::Term("x".to_string()).kind(),
            Cvc5ValueKind::Term
        );
        assert_eq!(Cvc5Value::Unknown.kind(), Cvc5ValueKind::Unknown);
        // Payload-side is_numeric / is_definite delegation.
        assert!(Cvc5Value::Int(0).is_numeric());
        assert!(Cvc5Value::Real(1, 1).is_numeric());
        assert!(!Cvc5Value::Bool(true).is_numeric());
        assert!(!Cvc5Value::Unknown.is_numeric());
        assert!(Cvc5Value::Bool(true).is_definite());
        assert!(!Cvc5Value::Unknown.is_definite());
    }
}
