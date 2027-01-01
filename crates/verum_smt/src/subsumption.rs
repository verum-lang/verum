//! Refinement subsumption checking
//!
//! Refinement type subsumption: `T{P} <: T{Q}` iff `forall x. P(x) => Q(x)`.
//! For example, `Int{> 10} <: Int{> 0}` because `x > 10` implies `x > 0`.
//!
//! Implements three-tiered subsumption checking for refinement types:
//! - Syntactic: <1ms (pattern matching for common cases)
//! - SMT-based: 10-500ms (Z3 solver for complex predicates)
//! - Proof caching: >90% hit rate target
//!
//! ## Subsumption Rule
//!
//! ```text
//! Γ ⊢ φ₁ ⇒ φ₂ (in SMT logic)
//! ─────────────────────────────────
//! Γ ⊢ T{φ₁} <: T{φ₂}
//! ```
//!
//! Interpretation: Type `T{φ₁}` is a subtype of `T{φ₂}` if predicate `φ₁` logically implies `φ₂`.

use std::sync::{Arc, RwLock};
use std::time::Instant;

use verum_ast::expr::{BinOp, Expr, ExprKind, UnOp};
use verum_ast::literal::{IntSuffix, Literal, LiteralKind};
use verum_common::{List, Map, Maybe, Text};
use z3::{SatResult, Solver, ast::Bool};

// ==================== Core Types ====================

/// Result of subsumption checking.
///
/// Indicates whether a refinement type subsumes another, and how the
/// result was determined (syntactically or via SMT solving).
#[derive(Debug, Clone, PartialEq)]
pub enum SubsumptionResult {
    /// Proved via syntactic pattern matching (fast path).
    /// Boolean indicates whether subsumption holds.
    Syntactic(bool),
    /// Proved via SMT solver (slow path, more precise).
    Smt {
        /// Whether the subsumption relationship holds.
        valid: bool,
        /// Time taken by the SMT solver in milliseconds.
        time_ms: u64,
    },
    /// Unknown result (timeout, unsupported, or inconclusive).
    Unknown {
        /// Human-readable explanation of why the result is unknown.
        reason: String,
    },
}

impl SubsumptionResult {
    /// Is the subsumption valid?
    pub fn is_valid(&self) -> bool {
        match self {
            Self::Syntactic(valid) => *valid,
            Self::Smt { valid, .. } => *valid,
            Self::Unknown { .. } => false,
        }
    }

    /// Get verification time in milliseconds
    pub fn time_ms(&self) -> u64 {
        match self {
            Self::Syntactic(_) => 0, // <1ms
            Self::Smt { time_ms, .. } => *time_ms,
            Self::Unknown { .. } => 0,
        }
    }
}

/// Subsumption checking mode
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum CheckMode {
    /// Only syntactic checking (fast, conservative)
    SyntacticOnly,
    /// Allow SMT solver (accurate, slower)
    SmtAllowed,
}

#[derive(Clone, Copy)]
pub(crate) enum SubsumptionDomain<'a> {
    Integer,
    Float(&'a str),
    Propositional,
}

/// Only a direct comparison of the bound variable with a finite primitive
/// Float literal. Source positions may differ. Inspect exactly three nodes.
fn float_bound_bits(expr: &Expr, subject: &str) -> Option<u64> {
    let ExprKind::Binary { left, right, .. } = &expr.kind else {
        return None;
    };
    for node in [expr, left.as_ref(), right.as_ref()] {
        if node.resolved_call_target.is_some() || node.ref_kind.is_some() || node.check_eliminated {
            return None;
        }
    }
    let (ExprKind::Path(path), ExprKind::Literal(lit)) = (&left.kind, &right.kind) else {
        return None;
    };
    let LiteralKind::Float(bound) = &lit.kind else {
        return None;
    };
    if subject.is_empty() || path.as_ident()?.as_str() != subject || bound.suffix.is_some() {
        return None;
    }
    bound.value.is_finite().then(|| bound.value.to_bits())
}

/// A repeated scalar predicate has distinct source positions. Keep the
/// binding metadata and complete literal (including the integer suffix).
/// For more complex operands require the original AST or defer to SMT.
fn same_conjunct(a: &Expr, b: &Expr) -> bool {
    let same_metadata = |x: &Expr, y: &Expr| {
        x.ref_kind == y.ref_kind
            && x.check_eliminated == y.check_eliminated
            && x.resolved_call_target == y.resolved_call_target
    };
    let atom = |x: &Expr, y: &Expr| {
        same_metadata(x, y)
            && match (&x.kind, &y.kind) {
                (ExprKind::Path(_), ExprKind::Path(_)) => exprs_equal(x, y),
                (ExprKind::Literal(l), ExprKind::Literal(r)) => match (&l.kind, &r.kind) {
                    (LiteralKind::Float(_), LiteralKind::Float(_)) => exprs_equal(x, y),
                    _ => l.kind == r.kind,
                },
                _ => x == y,
            }
    };
    match (&a.kind, &b.kind) {
        (
            ExprKind::Binary {
                op: p,
                left: l1,
                right: r1,
            },
            ExprKind::Binary {
                op: q,
                left: l2,
                right: r2,
            },
        ) => same_metadata(a, b) && p == q && atom(l1, l2) && atom(r1, r2),
        (ExprKind::Unary { op: p, expr: x }, ExprKind::Unary { op: q, expr: y }) => {
            same_metadata(a, b) && p == q && atom(x, y)
        }
        _ => atom(a, b),
    }
}

/// Subsumption checker with caching
pub struct SubsumptionChecker {
    /// Cache for subsumption results
    cache: Arc<RwLock<SubsumptionCache>>,
    /// Performance statistics
    stats: Arc<RwLock<SubsumptionStats>>,
    /// Timeout for SMT queries (milliseconds)
    smt_timeout_ms: u64,
}

impl SubsumptionChecker {
    /// Create a new subsumption checker
    pub fn new() -> Self {
        Self::with_config(SubsumptionConfig::default())
    }

    /// Create with custom configuration
    pub fn with_config(config: SubsumptionConfig) -> Self {
        Self {
            cache: Arc::new(RwLock::new(SubsumptionCache::new(config.cache_size))),
            stats: Arc::new(RwLock::new(SubsumptionStats::default())),
            smt_timeout_ms: config.smt_timeout_ms,
        }
    }

    /// Update the per-query SMT timeout (milliseconds).
    ///
    /// Used by `RefinementZ3Backend::set_timeout_ms` to forward
    /// the `RefinementConfig.timeout_ms` value through to Z3 for
    /// every subsequent `check_smt` invocation. Without this
    /// setter the checker's timeout was frozen at construction
    /// and the public `RefinementConfig.timeout_ms` knob was
    /// inert past the first use.
    pub fn set_smt_timeout_ms(&mut self, ms: u64) {
        self.smt_timeout_ms = ms;
    }

    /// Read the currently active per-query SMT timeout in
    /// milliseconds. Useful for tests and tooling that need to
    /// confirm a timeout update has propagated.
    pub fn smt_timeout_ms(&self) -> u64 {
        self.smt_timeout_ms
    }

    /// Check if phi1 => phi2 (phi1 is stronger, thus a subtype)
    ///
    /// # Performance
    ///
    /// - Syntactic: <1ms
    /// - SMT: 10-500ms (with timeout)
    /// - Cached: ~0ms
    pub fn check(&self, phi1: &Expr, phi2: &Expr, mode: CheckMode) -> SubsumptionResult {
        self.check_in_domain(phi1, phi2, mode, SubsumptionDomain::Integer)
    }

    pub(crate) fn check_in_domain(
        &self,
        phi1: &Expr,
        phi2: &Expr,
        mode: CheckMode,
        domain: SubsumptionDomain<'_>,
    ) -> SubsumptionResult {
        let start = Instant::now();

        // 1. Try syntactic first (always fast)
        if let Some(result) = self.check_syntactic(phi1, phi2, domain) {
            self.stats
                .write()
                .unwrap()
                .record_syntactic(start.elapsed().as_millis() as u64);
            return SubsumptionResult::Syntactic(result);
        }

        if !matches!(domain, SubsumptionDomain::Integer) {
            return SubsumptionResult::Unknown {
                reason: "subsumption requires a solver for this non-integer domain".into(),
            };
        }

        // A syntactic miss is neither a solver result nor permission to use
        // a cached one. Keep the two modes independent in both call orders.
        if mode == CheckMode::SyntacticOnly {
            return SubsumptionResult::Unknown {
                reason: "SMT checking disabled, syntactic check failed".to_string(),
            };
        }

        // 2. A cache miss outside the local fragment still gets the ordinary
        // translation fallback and the same SMT accounting.
        let key = CacheKey::new(phi1, phi2);
        if let Some(key) = &key
            && let Some(cached) = self.cache.read().unwrap().get(key)
        {
            self.stats.write().unwrap().record_cache_hit();
            return cached;
        }

        // 3. Ask the solver.
        let result = self.check_smt(phi1, phi2);
        self.stats
            .write()
            .unwrap()
            .record_smt(start.elapsed().as_millis() as u64);

        // Unknown can depend on a timeout or on a transient solver failure.
        // A subsequent call with more resources must be able to retry.
        if let Some(key) = key
            && matches!(result, SubsumptionResult::Smt { .. })
        {
            self.cache.write().unwrap().insert(key, result.clone());
        }

        result
    }

    /// Syntactic subsumption checking (fast path)
    ///
    /// Fast syntactic check for refinement subtyping without invoking SMT.
    /// Rule: `T{P} <: T{Q}` holds syntactically when P structurally implies Q.
    ///
    /// Handles common patterns:
    /// - Comparison strengthening: `> 10 => > 0`, `>= 10 => > 0`
    /// - Numeric constant analysis: `x > 10 => x > 5` (larger bound implies smaller)
    /// - Equality: `== 5 => >= 5`, `== 5 => <= 5`
    /// - Conjunction: `a && b => a`, `a && b => b`
    /// - Disjunction: `a => a || b`, `b => a || b`
    /// - Text/List length: `len(s) > 5 => len(s) > 0`
    /// - Range containment: `10 <= x <= 20 => 0 <= x <= 100`
    ///
    /// ## Performance Target
    /// < 1ms for all patterns (typically < 100μs)
    fn check_syntactic(
        &self,
        phi1: &Expr,
        phi2: &Expr,
        domain: SubsumptionDomain<'_>,
    ) -> Option<bool> {
        // A true strict comparison implies ordered operands, even when the
        // Float domain includes NaN. No complement or sign inversion is used.
        if let SubsumptionDomain::Float(subject) = domain
            && let (ExprKind::Binary { op: p, .. }, ExprKind::Binary { op: q, .. }) =
                (&phi1.kind, &phi2.kind)
            && matches!((p, q), (BinOp::Gt, BinOp::Ge) | (BinOp::Lt, BinOp::Le))
        {
            let left = float_bound_bits(phi1, subject)?;
            let right = float_bound_bits(phi2, subject)?;
            return (left == right).then_some(true);
        }
        let integer_rules = matches!(domain, SubsumptionDomain::Integer);
        let identical: fn(&Expr, &Expr) -> bool = if integer_rules {
            exprs_equal
        } else {
            same_conjunct
        };
        // Reflexivity: phi => phi
        if identical(phi1, phi2) {
            return Some(true);
        }

        match (&phi1.kind, &phi2.kind) {
            // true => Q has exactly Q's truth value. Arbitrary Q still
            // requires evidence. Only a literal false directly refutes it.
            (
                ExprKind::Literal(Literal {
                    kind: LiteralKind::Bool(true),
                    ..
                }),
                ExprKind::Literal(Literal {
                    kind: LiteralKind::Bool(false),
                    ..
                }),
            ) => Some(false),
            (
                _,
                ExprKind::Literal(Literal {
                    kind: LiteralKind::Bool(true),
                    ..
                }),
            ) => {
                Some(true) // phi => true is always valid
            }
            (
                ExprKind::Literal(Literal {
                    kind: LiteralKind::Bool(false),
                    ..
                }),
                _,
            ) => {
                Some(true) // false => anything is valid (vacuous truth)
            }

            // A conjunct proves the implication by projection or by being
            // false. Refuting one conjunct's implication cannot refute the
            // whole premise. Leave all other combinations to the solver.
            (ExprKind::Binary { op: BinOp::And, .. }, _) => {
                let mut pending: List<&Expr> = List::new();
                let mut term = phi1;
                loop {
                    match &term.kind {
                        ExprKind::Literal(Literal {
                            kind: LiteralKind::Bool(false),
                            ..
                        }) => return Some(true),
                        ExprKind::Binary {
                            op: BinOp::And,
                            left,
                            right,
                        } => {
                            if same_conjunct(left, phi2) || same_conjunct(right, phi2) {
                                return Some(true);
                            }
                            pending.push(right);
                            term = left;
                        }
                        _ => term = pending.pop()?,
                    }
                }
            }

            // Comparison with numeric constants
            (
                ExprKind::Binary {
                    op: op1,
                    left: left1,
                    right: right1,
                },
                ExprKind::Binary {
                    op: op2,
                    left: left2,
                    right: right2,
                },
            ) if integer_rules => {
                if let Some(result) = Self::check_numeric_comparison(phi1, phi2) {
                    return Some(result);
                }

                // Check operator strengthening (same operands)
                if exprs_equal(left1, left2) && exprs_equal(right1, right2) {
                    return self.check_comparison_strengthening(*op1, *op2);
                }

                None
            }

            // Disjunction: a => (a || b) and b => (a || b)
            (
                _,
                ExprKind::Binary {
                    op: BinOp::Or,
                    left,
                    right,
                },
            ) => {
                if identical(phi1, left) || identical(phi1, right) {
                    Some(true)
                } else {
                    None
                }
            }

            _ => None,
        }
    }

    /// Compare bounds on a common subject. Normalize both sides independently.
    fn check_numeric_comparison(phi1: &Expr, phi2: &Expr) -> Option<bool> {
        use BinOp::*;

        fn bound(expr: &Expr) -> Option<(&Expr, BinOp, (bool, i128))> {
            let ExprKind::Binary { op, left, right } = &expr.kind else {
                return None;
            };
            for node in [expr, left.as_ref(), right.as_ref()] {
                if node.resolved_call_target.is_some()
                    || node.ref_kind.is_some()
                    || node.check_eliminated
                {
                    return None;
                }
            }
            if let Some(value) = extract_int_literal(right) {
                return Some((left, *op, value));
            }
            let reversed = match op {
                Lt => Gt,
                Le => Ge,
                Gt => Lt,
                Ge => Le,
                Eq => Eq,
                _ => return None,
            };
            Some((right, reversed, extract_int_literal(left)?))
        }

        // integer_order_key places the upper half of U128 immediately after
        // i128::MAX. No representable successor wraps to a negative integer.
        fn adjacent((upper, a): (bool, i128), (next_upper, b): (bool, i128)) -> bool {
            if upper == next_upper {
                a.checked_add(1) == Some(b)
            } else {
                !upper && a == i128::MAX && b == i128::MIN
            }
        }

        let (x, p, a) = bound(phi1)?;
        let (y, q, b) = bound(phi2)?;
        if !exprs_equal(x, y) {
            return None;
        }

        // Only a simple path is translated as a free mathematical Int.
        // An arbitrary term can omit every point between the two bounds.
        let free = matches!(&x.kind, ExprKind::Path(path)
            if path.as_ident().is_some_and(|id| !id.as_str().is_empty()));
        let implied = match (p, q) {
            (Gt, Gt) | (Ge | Eq, Ge) => a >= b,
            (Gt, Ge) => a >= b || (free && adjacent(a, b)),
            (Ge, Gt) => a > b,
            (Lt, Lt) | (Le | Eq, Le) => a <= b,
            (Lt, Le) => a <= b || (free && adjacent(b, a)),
            (Le, Lt) => a < b,
            (Eq, Eq) => a == b,
            _ => return None,
        };
        (implied || free).then_some(implied)
    }

    /// Check if op1 is a stronger constraint than op2
    ///
    /// Examples:
    /// - `>` is stronger than `>=`
    /// - `<` is stronger than `<=`
    /// - `==` is stronger than any inequality
    fn check_comparison_strengthening(&self, op1: BinOp, op2: BinOp) -> Option<bool> {
        match (op1, op2) {
            // Reflexivity
            (a, b) if a == b => Some(true),

            // > N implies >= N
            (BinOp::Gt, BinOp::Ge) => Some(true),

            // < N implies <= N
            (BinOp::Lt, BinOp::Le) => Some(true),

            // == N implies >= N
            (BinOp::Eq, BinOp::Ge) => Some(true),

            // == N implies <= N
            (BinOp::Eq, BinOp::Le) => Some(true),

            _ => None,
        }
    }

    /// SMT-based subsumption checking
    ///
    /// Queries Z3 to check if (phi1 => phi2) is valid.
    ///
    /// Query: `(assert (not (=> phi1 phi2)))`
    /// - If UNSAT: Valid subsumption (no counterexample exists)
    /// - If SAT: Invalid subsumption (counterexample found)
    /// - If UNKNOWN: Timeout or too complex
    fn check_smt(&self, phi1: &Expr, phi2: &Expr) -> SubsumptionResult {
        let start = Instant::now();

        // Create Z3 solver (uses global context)
        let solver = Solver::new();

        // Forward the per-query timeout to Z3 via the `timeout`
        // solver parameter (milliseconds, u32). Mirrors the
        // pattern used by `QESolver::fresh_solver` and friends.
        // Without this the documented `smt_timeout_ms` was a
        // post-hoc elapsed check only — Z3 itself was unbounded.
        // Saturate at u32::MAX since `Params::set_u32` is the
        // exposed type; in practice timeouts are sub-second.
        let mut params = z3::Params::new();
        params.set_u32(
            "timeout",
            u32::try_from(self.smt_timeout_ms).unwrap_or(u32::MAX),
        );
        if let Err(error) = solver.set_params(&params) {
            return SubsumptionResult::Unknown {
                reason: format!("Z3 parameters: {error}"),
            };
        }

        // Translate expressions to Z3 (using global context).
        //
        // `translate_to_z3` is a small local translator covering
        // comparisons, arithmetic and the propositional operators —
        // the FOURTH Verum→Z3 translator in this crate. Its gaps are
        // silent in a way the others' are not: a refinement it cannot
        // read is not refuted, it is UNDECIDED, and an undecided
        // predicate is not enforced. Measured: a type whose predicate
        // is false for every value accepted a binding, because the
        // predicate quantified and this translator has none (T0967).
        //
        // So when it cannot read one side, BOTH are re-translated
        // through `translate::Translator` — the one that already knows
        // quantifiers, range domains, indexing and projections. Both,
        // not only the failing one: the two formulas share variables,
        // and a pair built by two translators is sound only while they
        // happen to agree on the convention. One translator for the
        // pair does not depend on that.
        //
        // ORDER MATTERS, and it was measured the wrong way round
        // first: landing this alone turned an honest `warning<W0500>`
        // ("not enforced") into SILENT ACCEPTANCE, because the consumer
        // of the verdict discarded an `Invalid` no syntactic evaluator
        // could confirm. That consumer was fixed first; this is the
        // second half.
        let local = (translate_to_z3(phi1), translate_to_z3(phi2));
        let (z3_phi1, z3_phi2) = match local {
            (Ok(a), Ok(b)) => (a, b),
            (a, b) => {
                let ctx = crate::context::Context::new();
                let t = crate::translate::Translator::for_subsumption(&ctx);
                let via_full = |e: &Expr| -> Result<Bool, String> {
                    t.translate_expr(e)
                        .map_err(|err| format!("{:?}", err))
                        .and_then(|d| {
                            d.as_bool().ok_or_else(|| {
                                "predicate did not translate to a boolean".to_string()
                            })
                        })
                };
                match (via_full(phi1), via_full(phi2)) {
                    (Ok(x), Ok(y)) => {
                        let Some(facts) = t.subsumption_facts() else {
                            return SubsumptionResult::Unknown {
                                reason: "subsumption requires additional scoped facts".into(),
                            };
                        };
                        for fact in facts {
                            solver.assert(&fact);
                        }
                        (x, y)
                    }
                    (Err(e), _) => {
                        return SubsumptionResult::Unknown {
                            reason: format!(
                                "Translation error for phi1: {} (local: {})",
                                e,
                                a.err().unwrap_or_default()
                            ),
                        };
                    }
                    (_, Err(e)) => {
                        return SubsumptionResult::Unknown {
                            reason: format!(
                                "Translation error for phi2: {} (local: {})",
                                e,
                                b.err().unwrap_or_default()
                            ),
                        };
                    }
                }
            }
        };

        // Assert: NOT (phi1 => phi2)
        // Equivalent to: phi1 AND NOT phi2
        let implication = Bool::implies(&z3_phi1, &z3_phi2);
        let negated = implication.not();
        solver.assert(&negated);

        // Check satisfiability
        let result = solver.check();
        let elapsed = start.elapsed().as_millis() as u64;

        match result {
            // UNSAT: No counterexample exists, implication is valid
            SatResult::Unsat => SubsumptionResult::Smt {
                valid: true,
                time_ms: elapsed,
            },

            // SAT: Counterexample exists, implication is invalid
            SatResult::Sat => SubsumptionResult::Smt {
                valid: false,
                time_ms: elapsed,
            },

            // UNKNOWN: Timeout or too complex
            SatResult::Unknown => {
                let reason = solver
                    .get_reason_unknown()
                    .unwrap_or_else(|| "Unknown reason".to_string());

                // Check if it was a timeout
                let is_timeout = reason.contains("timeout")
                    || reason.contains("canceled")
                    || elapsed >= self.smt_timeout_ms;

                SubsumptionResult::Unknown {
                    reason: if is_timeout {
                        format!(
                            "Timeout after {}ms (threshold: {}ms)",
                            elapsed, self.smt_timeout_ms
                        )
                    } else {
                        reason
                    },
                }
            }
        }
    }

    /// Get cache statistics
    pub fn cache_stats(&self) -> CacheStats {
        let cache = self.cache.read().unwrap();
        CacheStats {
            size: cache.entries.len(),
            max_size: cache.max_size,
            hit_rate: self.stats.read().unwrap().cache_hit_rate(),
        }
    }

    /// Get performance statistics
    pub fn stats(&self) -> SubsumptionStats {
        self.stats.read().unwrap().clone()
    }

    /// Clear the cache
    pub fn clear_cache(&self) {
        self.cache.write().unwrap().clear();
    }
}

impl Default for SubsumptionChecker {
    fn default() -> Self {
        Self::new()
    }
}

// ==================== Cache ====================

/// Two self-delimiting Bool terms in premise/conclusion order. Map hashes
/// select buckets. Equality compares every byte, including operand order.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct CacheKey(Arc<[u8]>);

impl CacheKey {
    // Bound the complete pair, including every identifier. Eviction shares
    // the immutable bytes. A failed write discards the entire prefix.
    const BYTES: usize = 512;
    const NODES: usize = 64;

    fn new(phi1: &Expr, phi2: &Expr) -> Option<Self> {
        use std::io::Write;

        #[derive(Clone, Copy)]
        enum Sort {
            Bool,
            Int,
        }

        let mut bytes = [0; Self::BYTES];
        let mut out = &mut bytes[..];
        let mut pending: List<(&Expr, Sort)> = List::new();
        pending.push((phi2, Sort::Bool));
        pending.push((phi1, Sort::Bool));
        let mut left = Self::NODES;
        while let Some((node, sort)) = pending.pop() {
            left = left.checked_sub(1)?;
            if node.resolved_call_target.is_some()
                || node.ref_kind.is_some()
                || node.check_eliminated
            {
                return None;
            }
            // This grammar is limited to translate_to_z3 and translate_to_z3_int.
            // Any fallback-only subtree makes the whole pair uncacheable.
            match (sort, &node.kind) {
                (
                    Sort::Bool,
                    ExprKind::Literal(Literal {
                        kind: LiteralKind::Bool(b),
                        ..
                    }),
                ) => {
                    out.write_all(&[u8::from(*b)]).ok()?;
                }
                (
                    Sort::Int,
                    ExprKind::Literal(Literal {
                        kind: LiteralKind::Int(i),
                        ..
                    }),
                ) => {
                    let suffix = match i.suffix.as_ref() {
                        None => 0,
                        Some(IntSuffix::I8) => 1,
                        Some(IntSuffix::I16) => 2,
                        Some(IntSuffix::I32) => 3,
                        Some(IntSuffix::I64) => 4,
                        Some(IntSuffix::I128) => 5,
                        Some(IntSuffix::Isize) => 6,
                        Some(IntSuffix::U8) => 7,
                        Some(IntSuffix::U16) => 8,
                        Some(IntSuffix::U32) => 9,
                        Some(IntSuffix::U64) => 10,
                        Some(IntSuffix::U128) => 11,
                        Some(IntSuffix::Usize) => 12,
                        Some(IntSuffix::Custom(_)) => return None,
                    };
                    out.write_all(&[2, suffix]).ok()?;
                    out.write_all(&i.value.to_be_bytes()).ok()?;
                }
                (Sort::Int, ExprKind::Path(path)) => {
                    let ident = path.as_ident()?;
                    let name = ident.as_str().as_bytes();
                    let len = u16::try_from(name.len()).ok()?;
                    out.write_all(&[3]).ok()?;
                    out.write_all(&len.to_be_bytes()).ok()?;
                    out.write_all(name).ok()?;
                }
                (
                    Sort::Bool,
                    ExprKind::Unary {
                        op: UnOp::Not,
                        expr,
                    },
                ) => {
                    out.write_all(&[4]).ok()?;
                    pending.push((expr.as_ref(), Sort::Bool));
                }
                (
                    Sort::Int,
                    ExprKind::Unary {
                        op: UnOp::Neg,
                        expr,
                    },
                ) => {
                    out.write_all(&[5]).ok()?;
                    pending.push((expr.as_ref(), Sort::Int));
                }
                (_, ExprKind::Binary { op, left, right }) => {
                    let (tag, operand) = match (sort, op) {
                        (Sort::Bool, BinOp::And) => (6, Sort::Bool),
                        (Sort::Bool, BinOp::Or) => (7, Sort::Bool),
                        (Sort::Bool, BinOp::Eq) => (8, Sort::Int),
                        (Sort::Bool, BinOp::Ne) => (9, Sort::Int),
                        (Sort::Bool, BinOp::Gt) => (10, Sort::Int),
                        (Sort::Bool, BinOp::Ge) => (11, Sort::Int),
                        (Sort::Bool, BinOp::Lt) => (12, Sort::Int),
                        (Sort::Bool, BinOp::Le) => (13, Sort::Int),
                        (Sort::Int, BinOp::Add) => (14, Sort::Int),
                        (Sort::Int, BinOp::Sub) => (15, Sort::Int),
                        (Sort::Int, BinOp::Mul) => (16, Sort::Int),
                        (Sort::Int, BinOp::Div) => (17, Sort::Int),
                        (Sort::Int, BinOp::Rem) => (18, Sort::Int),
                        _ => return None,
                    };
                    out.write_all(&[tag]).ok()?;
                    pending.push((right.as_ref(), operand));
                    pending.push((left.as_ref(), operand));
                }
                _ => return None,
            }
        }
        let used = Self::BYTES - out.len();
        Some(Self(Arc::from(&bytes[..used])))
    }
}

/// Subsumption result cache with LRU eviction
struct SubsumptionCache {
    entries: Map<CacheKey, CachedEntry>,
    max_size: usize,
}

impl SubsumptionCache {
    fn new(max_size: usize) -> Self {
        Self {
            entries: Map::new(),
            max_size,
        }
    }

    fn get(&self, key: &CacheKey) -> Maybe<SubsumptionResult> {
        self.entries.get(key).map(|entry| entry.result.clone())
    }

    fn insert(&mut self, key: CacheKey, result: SubsumptionResult) {
        if self.max_size == 0 {
            return;
        }
        // Evict if needed
        if self.entries.len() >= self.max_size {
            self.evict();
        }

        self.entries.insert(
            key,
            CachedEntry {
                result,
                timestamp: Instant::now(),
            },
        );
    }

    fn evict(&mut self) {
        // Simple eviction: remove oldest 10%
        let num_to_remove = (self.max_size / 10).max(1);

        // Find oldest entries
        let mut entries: List<_> = self.entries.iter().collect();
        entries.sort_by_key(|(_, entry)| entry.timestamp);

        // Collect keys to remove
        let keys_to_remove: List<_> = entries
            .iter()
            .take(num_to_remove)
            .map(|(key, _)| (*key).clone())
            .collect();

        // Remove them
        for key in keys_to_remove {
            self.entries.remove(&key);
        }
    }

    fn clear(&mut self) {
        self.entries.clear();
    }
}

#[derive(Debug, Clone)]
struct CachedEntry {
    result: SubsumptionResult,
    timestamp: Instant,
}

// ==================== Statistics ====================

/// Performance statistics for subsumption checking.
///
/// Tracks the distribution of checks between syntactic and SMT paths,
/// along with timing and cache effectiveness metrics.
#[derive(Debug, Clone, Default)]
pub struct SubsumptionStats {
    /// Number of subsumption checks resolved via syntactic matching.
    pub syntactic_checks: u64,
    /// Total time spent on syntactic checks in milliseconds.
    pub syntactic_time_ms: u64,
    /// Number of subsumption checks that required SMT solving.
    pub smt_checks: u64,
    /// Total time spent on SMT checks in milliseconds.
    pub smt_time_ms: u64,
    /// Number of cache hits (avoided recomputation).
    pub cache_hits: u64,
    /// Number of cache misses (required computation).
    pub cache_misses: u64,
}

impl SubsumptionStats {
    fn record_syntactic(&mut self, time_ms: u64) {
        self.syntactic_checks += 1;
        self.syntactic_time_ms += time_ms;
        self.cache_misses += 1;
    }

    fn record_smt(&mut self, time_ms: u64) {
        self.smt_checks += 1;
        self.smt_time_ms += time_ms;
        self.cache_misses += 1;
    }

    fn record_cache_hit(&mut self) {
        self.cache_hits += 1;
    }

    /// Cache hit rate (0.0 to 1.0)
    pub fn cache_hit_rate(&self) -> f64 {
        let total = self.cache_hits + self.cache_misses;
        if total == 0 {
            0.0
        } else {
            self.cache_hits as f64 / total as f64
        }
    }

    /// Average syntactic check time
    pub fn avg_syntactic_time_ms(&self) -> f64 {
        if self.syntactic_checks == 0 {
            0.0
        } else {
            self.syntactic_time_ms as f64 / self.syntactic_checks as f64
        }
    }

    /// Average SMT check time
    pub fn avg_smt_time_ms(&self) -> f64 {
        if self.smt_checks == 0 {
            0.0
        } else {
            self.smt_time_ms as f64 / self.smt_checks as f64
        }
    }

    /// Syntactic hit rate: proportion of checks resolved syntactically
    ///
    /// Target: >80% for common code patterns (Spec: Section 4.3.1)
    pub fn syntactic_hit_rate(&self) -> f64 {
        let total_non_cached = self.syntactic_checks + self.smt_checks;
        if total_non_cached == 0 {
            0.0
        } else {
            self.syntactic_checks as f64 / total_non_cached as f64
        }
    }

    /// Overall performance report
    pub fn report(&self) -> Text {
        let total = self.cache_hits + self.cache_misses;
        Text::from(format!(
            "Subsumption Checking Statistics:\n\
             - Total checks: {}\n\
             - Cache hits: {} ({:.1}% hit rate)\n\
             - Syntactic checks: {} ({:.1}% of non-cached)\n\
             - SMT checks: {} ({:.1}% of non-cached)\n\
             - Avg syntactic time: {:.2}ms\n\
             - Avg SMT time: {:.2}ms\n\
             - Syntactic hit rate: {:.1}% (target: >80%)",
            total,
            self.cache_hits,
            self.cache_hit_rate() * 100.0,
            self.syntactic_checks,
            self.syntactic_hit_rate() * 100.0,
            self.smt_checks,
            (self.smt_checks as f64 / (self.syntactic_checks + self.smt_checks).max(1) as f64)
                * 100.0,
            self.avg_syntactic_time_ms(),
            self.avg_smt_time_ms(),
            self.syntactic_hit_rate() * 100.0
        ))
    }
}

/// Cache statistics for subsumption result caching.
///
/// Provides insight into cache utilization and effectiveness.
#[derive(Debug, Clone)]
pub struct CacheStats {
    /// Current number of entries in the cache.
    pub size: usize,
    /// Maximum allowed cache size before eviction.
    pub max_size: usize,
    /// Cache hit rate as a ratio (0.0 to 1.0).
    pub hit_rate: f64,
}

// ==================== Configuration ====================

/// Configuration for subsumption checker
#[derive(Debug, Clone)]
pub struct SubsumptionConfig {
    /// Maximum cache size
    pub cache_size: usize,
    /// SMT timeout in milliseconds
    pub smt_timeout_ms: u64,
}

impl Default for SubsumptionConfig {
    fn default() -> Self {
        Self {
            cache_size: 10000,   // 10K entries
            smt_timeout_ms: 100, // 100ms timeout (spec: 10-500ms)
        }
    }
}

// ==================== Utilities ====================

/// Check if two expressions are structurally equal (ignoring spans)
fn exprs_equal(e1: &Expr, e2: &Expr) -> bool {
    use verum_ast::ty::PathSegment;

    match (&e1.kind, &e2.kind) {
        // Literals
        (ExprKind::Literal(l1), ExprKind::Literal(l2)) => match (&l1.kind, &l2.kind) {
            (LiteralKind::Bool(b1), LiteralKind::Bool(b2)) => b1 == b2,
            (LiteralKind::Int(i1), LiteralKind::Int(i2)) => i1 == i2,
            // The full translator rounds F32 before embedding the value.
            (LiteralKind::Float(a), LiteralKind::Float(b)) => {
                a.value.is_finite()
                    && a.suffix == b.suffix
                    && a.value.to_bits() == b.value.to_bits()
            }
            (LiteralKind::Text(s1), LiteralKind::Text(s2)) => s1 == s2,
            (LiteralKind::Char(c1), LiteralKind::Char(c2)) => c1 == c2,
            _ => false,
        },

        // Paths (variables)
        (ExprKind::Path(p1), ExprKind::Path(p2)) => {
            if p1.segments.len() != p2.segments.len() {
                return false;
            }
            p1.segments
                .iter()
                .zip(p2.segments.iter())
                .all(|(s1, s2)| match (s1, s2) {
                    (PathSegment::Name(n1), PathSegment::Name(n2)) => n1.name == n2.name,
                    (PathSegment::SelfValue, PathSegment::SelfValue) => true,
                    (PathSegment::Super, PathSegment::Super) => true,
                    (PathSegment::Cog, PathSegment::Cog) => true,
                    (PathSegment::Relative, PathSegment::Relative) => true,
                    _ => false,
                })
        }

        // Binary operations
        (
            ExprKind::Binary {
                op: op1,
                left: l1,
                right: r1,
            },
            ExprKind::Binary {
                op: op2,
                left: l2,
                right: r2,
            },
        ) => op1 == op2 && exprs_equal(l1, l2) && exprs_equal(r1, r2),

        // Unary operations
        (ExprKind::Unary { op: op1, expr: e1 }, ExprKind::Unary { op: op2, expr: e2 }) => {
            op1 == op2 && exprs_equal(e1, e2)
        }

        // Method calls
        (
            ExprKind::MethodCall {
                receiver: r1,
                method: m1,
                args: a1,
                ..
            },
            ExprKind::MethodCall {
                receiver: r2,
                method: m2,
                args: a2,
                ..
            },
        ) => {
            m1.name == m2.name
                && exprs_equal(r1, r2)
                && a1.len() == a2.len()
                && a1.iter().zip(a2.iter()).all(|(x1, x2)| exprs_equal(x1, x2))
        }

        // Function calls
        (
            ExprKind::Call {
                func: f1, args: a1, ..
            },
            ExprKind::Call {
                func: f2, args: a2, ..
            },
        ) => {
            exprs_equal(f1, f2)
                && a1.len() == a2.len()
                && a1.iter().zip(a2.iter()).all(|(x1, x2)| exprs_equal(x1, x2))
        }

        // Field access
        (
            ExprKind::Field {
                expr: e1,
                field: f1,
            },
            ExprKind::Field {
                expr: e2,
                field: f2,
            },
        ) => f1.name == f2.name && exprs_equal(e1, e2),

        // Index access
        (
            ExprKind::Index {
                expr: e1,
                index: i1,
            },
            ExprKind::Index {
                expr: e2,
                index: i2,
            },
        ) => exprs_equal(e1, e2) && exprs_equal(i1, i2),

        // Tuples
        (ExprKind::Tuple(t1), ExprKind::Tuple(t2)) => {
            t1.len() == t2.len() && t1.iter().zip(t2.iter()).all(|(x1, x2)| exprs_equal(x1, x2))
        }

        // Cast
        (ExprKind::Cast { expr: e1, ty: t1 }, ExprKind::Cast { expr: e2, ty: t2 }) => {
            // Compare types by kind (simplified)
            t1.kind == t2.kind && exprs_equal(e1, e2)
        }

        // Paren
        (ExprKind::Paren(p1), ExprKind::Paren(p2)) => exprs_equal(p1, p2),

        // Default - not structurally equal (covers all other cases conservatively)
        _ => false,
    }
}

/// Compare the same mathematical integers as the SMT translation.
fn extract_int_literal(expr: &Expr) -> Option<(bool, i128)> {
    match &expr.kind {
        ExprKind::Literal(Literal {
            kind: LiteralKind::Int(i),
            ..
        }) => Some(crate::translate::integer_order_key(i)),
        _ => None,
    }
}

/// Translate Verum expression to Z3 Bool
///
/// Handles both boolean and integer comparison expressions
fn translate_to_z3(expr: &Expr) -> Result<Bool, String> {
    match &expr.kind {
        ExprKind::Literal(Literal {
            kind: LiteralKind::Bool(b),
            ..
        }) => {
            if *b {
                Ok(Bool::from_bool(true))
            } else {
                Ok(Bool::from_bool(false))
            }
        }

        ExprKind::Binary { op, left, right } => {
            // Check if this is an integer comparison
            match op {
                BinOp::Gt | BinOp::Lt | BinOp::Ge | BinOp::Le | BinOp::Eq | BinOp::Ne => {
                    // Integer comparison - translate operands to Int
                    let left_int = translate_to_z3_int(left)?;
                    let right_int = translate_to_z3_int(right)?;

                    match op {
                        BinOp::Gt => Ok(left_int.gt(&right_int)),
                        BinOp::Lt => Ok(left_int.lt(&right_int)),
                        BinOp::Ge => Ok(left_int.ge(&right_int)),
                        BinOp::Le => Ok(left_int.le(&right_int)),
                        BinOp::Eq => Ok(left_int.eq(&right_int)),
                        BinOp::Ne => Ok(left_int.eq(&right_int).not()),
                        _ => unreachable!(),
                    }
                }
                BinOp::And | BinOp::Or => {
                    // Boolean operation
                    let left_z3 = translate_to_z3(left)?;
                    let right_z3 = translate_to_z3(right)?;

                    match op {
                        BinOp::And => Ok(Bool::and(&[&left_z3, &right_z3])),
                        BinOp::Or => Ok(Bool::or(&[&left_z3, &right_z3])),
                        _ => unreachable!(),
                    }
                }
                _ => Err(format!("Unsupported binary operator: {:?}", op)),
            }
        }

        ExprKind::Unary { op, expr } => {
            let expr_z3 = translate_to_z3(expr)?;

            match op {
                UnOp::Not => Ok(expr_z3.not()),
                _ => Err(format!("Unsupported unary operator: {:?}", op)),
            }
        }

        ExprKind::Path(_) => {
            // Variable reference - treat as symbolic boolean
            // For comparisons, this will be handled by translate_to_z3_int
            Err(format!(
                "Bare path expressions not supported in boolean context: {:?}",
                expr.kind
            ))
        }

        _ => Err(format!(
            "Unsupported expression kind for Z3 translation: {:?}",
            expr.kind
        )),
    }
}

/// Translate Verum expression to Z3 Int
fn translate_to_z3_int(expr: &Expr) -> Result<z3::ast::Int, String> {
    use z3::ast::Int;

    match &expr.kind {
        ExprKind::Literal(Literal {
            kind: LiteralKind::Int(i),
            ..
        }) => Ok(crate::translate::exact_integer(i)),

        ExprKind::Path(path) => {
            // Extract variable name
            if let Some(ident) = path.as_ident() {
                let name = ident.as_str();
                Ok(Int::new_const(name))
            } else {
                Err(format!("Complex paths not supported: {:?}", path))
            }
        }

        ExprKind::Binary { op, left, right } => {
            let left_int = translate_to_z3_int(left)?;
            let right_int = translate_to_z3_int(right)?;

            match op {
                BinOp::Add => Ok(left_int + right_int),
                BinOp::Sub => Ok(left_int - right_int),
                BinOp::Mul => Ok(left_int * right_int),
                BinOp::Div => Ok(left_int / right_int),
                BinOp::Rem => Ok(left_int.modulo(&right_int)),
                _ => Err(format!("Unsupported arithmetic operator: {:?}", op)),
            }
        }

        ExprKind::Unary {
            op: UnOp::Neg,
            expr,
        } => {
            let expr_int = translate_to_z3_int(expr)?;
            Ok(-expr_int)
        }

        _ => Err(format!(
            "Unsupported expression kind for Z3 Int translation: {:?}",
            expr.kind
        )),
    }
}

// ==================== Tests ====================
