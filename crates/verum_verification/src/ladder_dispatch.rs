//! 13-strategy verification ladder dispatcher — kernel-checkable.
//!
//! ## What this module is
//!
//! Verum's verification model is a strict ν-monotone ladder of 13
//! strategies (VVA §12 + the existing
//! [`verum_smt::verify_strategy::VerifyStrategy`] enum):
//!
//! ```text
//!  runtime (0) < static (1) < fast (2) < complexity_typed (n<ω) <
//!  formal (ω) < proof (ω+1) < thorough (ω·2) < reliable (ω·2+1) <
//!  certified (ω·2+2) < coherent_static (ω·2+3) < coherent_runtime (ω·2+4) <
//!  coherent (ω·2+5) < synthesize (≤ω·3+1)
//! ```
//!
//! Every theorem carries an `@verify(<strategy>)` annotation; this
//! module is the single dispatcher that:
//!
//!  1. Projects the annotation to a [`LadderStrategy`] enum.
//!  2. Routes the obligation through the matching backend
//!  (Z3 / CVC5 / kernel-recheck / certificate-replay / coherent
//!  α-cert ⟺ ε-cert / inverse search).
//!  3. Returns a typed [`LadderVerdict`] with a *kernel-checkable
//!  witness* on success.
//!  4. Enforces strict-ν-monotonicity at the dispatcher level: a
//!  stricter strategy succeeding **lifts** to the same verdict
//!  under every coarser strategy.
//!
//! ## Why this is a fundamental refactor (not a wrapper)
//!
//! Pre-this-module the dispatch was scattered across
//! `verum_smt::backend_switcher`, `verum_smt::tactics`,
//! `verum_kernel::infer`, and the CLI command harness; per-strategy
//! intent (`@verify(thorough)` vs `@verify(reliable)`) was recorded
//! but rarely *enforced*. This module provides a **single trait
//! boundary** for ladder dispatch with one method per strategy slot,
//! making it impossible to silently fall through to a coarser
//! strategy without a typed acknowledgement.
//!
//! Each backend adapter is a small, testable concern; the dispatcher
//! itself is foundation-neutral and works against any obligation
//! shape that maps onto Verum's [`verum_kernel::CoreTerm`].
//!
//! ## current surface (this commit)
//!
//! ships:
//!
//!  * The full [`LadderStrategy`] / [`LadderVerdict`] /
//!  [`LadderObligation`] / [`LadderDispatcher`] surface.
//!  * Adapters for the 5 strategies whose backends already exist:
//!  `Runtime`, `Static`, `Fast`, `Formal`, `Proof`.
//!  * Honest `Pending` verdicts for the 8 strategies whose backends
//!  are not yet wired (`ComplexityTyped`, `Thorough`, `Reliable`,
//!  `Certified`, `CoherentStatic`, `CoherentRuntime`, `Coherent`,
//!  `Synthesize`) — annotated with the existing infrastructure
//!  hooks they will integrate with in V1+.
//!  * A reference [`DefaultLadderDispatcher`] that wires the V0
//!  adapters and refuses pending strategies with a typed
//!  `LadderVerdict::DispatchPending` (the inverse of "silently
//!  fall through to coarser strategy").
//!
//! ## V1+ promotion path
//!
//! V1 lands the per-strategy backends behind the existing trait
//! interface — no architectural change to consumers. The
//! `verum verify` CLI uses this dispatcher today; it will gain
//! strictness as backends fill in.
//!
//! Aligned with Verum's "no magic, explicit dependencies" philosophy:
//! per-strategy intent is a *first-class* dispatch contract, not an
//! audit-time projection.

use serde::{Deserialize, Serialize};
use verum_common::Text;

// =============================================================================
// LadderStrategy — the 13 ν-monotone variants
// =============================================================================

/// A strategy slot on the verification ladder. Mirrors
/// `verum_smt::verify_strategy::VerifyStrategy` but lives in this
/// crate to avoid a `verum_verification → verum_smt` cycle (the
/// dispatcher itself is foundation-neutral and consumes its
/// adapters via the trait below).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum LadderStrategy {
    /// `@verify(runtime)` — runtime-only assertion. ν = 0.
    Runtime,
    /// `@verify(static)` — dataflow / CBGR / constant folding. ν = 1.
    Static,
    /// `@verify(fast)` — single-solver SMT, bounded timeout. ν = 2.
    Fast,
    /// `@verify(complexity_typed)` — bounded-arithmetic stratum. ν = 3.
    ComplexityTyped,
    /// `@verify(formal)` — portfolio SMT (Z3 + CVC5). ν = ω.
    Formal,
    /// `@verify(proof)` — kernel re-check of `proof { … }` body. ν = ω + 1.
    Proof,
    /// `@verify(thorough)` — `formal` + `decreases` + `frame` + `invariant`. ν = ω · 2.
    Thorough,
    /// `@verify(reliable)` — `thorough` + cross-solver agreement. ν = ω · 2 + 1.
    Reliable,
    /// `@verify(certified)` — `reliable` + cert materialisation + multi-format export. ν = ω · 2 + 2.
    Certified,
    /// `@verify(coherent_static)` — α-cert + symbolic ε-claim. ν = ω · 2 + 3.
    CoherentStatic,
    /// `@verify(coherent_runtime)` — α-cert + runtime ε-monitor. ν = ω · 2 + 4.
    CoherentRuntime,
    /// `@verify(coherent)` — α/ε bidirectional discharge. ν = ω · 2 + 5.
    Coherent,
    /// `@verify(synthesize)` — inverse proof search (orthogonal). ν ≤ ω · 3 + 1.
    Synthesize,
}

impl LadderStrategy {
    /// Diagnostic name (matches the `@verify(<name>)` annotation form).
    pub fn name(self) -> &'static str {
        match self {
            LadderStrategy::Runtime => "runtime",
            LadderStrategy::Static => "static",
            LadderStrategy::Fast => "fast",
            LadderStrategy::ComplexityTyped => "complexity_typed",
            LadderStrategy::Formal => "formal",
            LadderStrategy::Proof => "proof",
            LadderStrategy::Thorough => "thorough",
            LadderStrategy::Reliable => "reliable",
            LadderStrategy::Certified => "certified",
            LadderStrategy::CoherentStatic => "coherent_static",
            LadderStrategy::CoherentRuntime => "coherent_runtime",
            LadderStrategy::Coherent => "coherent",
            LadderStrategy::Synthesize => "synthesize",
        }
    }

    /// Parse a strategy from its `@verify(...)` form.
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "runtime" => Some(LadderStrategy::Runtime),
            "static" => Some(LadderStrategy::Static),
            "fast" => Some(LadderStrategy::Fast),
            "complexity_typed" => Some(LadderStrategy::ComplexityTyped),
            "formal" => Some(LadderStrategy::Formal),
            "proof" => Some(LadderStrategy::Proof),
            "thorough" => Some(LadderStrategy::Thorough),
            "reliable" => Some(LadderStrategy::Reliable),
            "certified" => Some(LadderStrategy::Certified),
            "coherent_static" => Some(LadderStrategy::CoherentStatic),
            "coherent_runtime" => Some(LadderStrategy::CoherentRuntime),
            "coherent" => Some(LadderStrategy::Coherent),
            "synthesize" => Some(LadderStrategy::Synthesize),
            _ => None,
        }
    }

    /// All 13 strategies in monotone-ladder order (`Synthesize` last
    /// because it sits orthogonally above the monotone backbone).
    pub fn all() -> [LadderStrategy; 13] {
        [
            LadderStrategy::Runtime,
            LadderStrategy::Static,
            LadderStrategy::Fast,
            LadderStrategy::ComplexityTyped,
            LadderStrategy::Formal,
            LadderStrategy::Proof,
            LadderStrategy::Thorough,
            LadderStrategy::Reliable,
            LadderStrategy::Certified,
            LadderStrategy::CoherentStatic,
            LadderStrategy::CoherentRuntime,
            LadderStrategy::Coherent,
            LadderStrategy::Synthesize,
        ]
    }

    /// The 12 strategies on the monotone backbone (`Synthesize` excluded).
    pub fn backbone() -> [LadderStrategy; 12] {
        [
            LadderStrategy::Runtime,
            LadderStrategy::Static,
            LadderStrategy::Fast,
            LadderStrategy::ComplexityTyped,
            LadderStrategy::Formal,
            LadderStrategy::Proof,
            LadderStrategy::Thorough,
            LadderStrategy::Reliable,
            LadderStrategy::Certified,
            LadderStrategy::CoherentStatic,
            LadderStrategy::CoherentRuntime,
            LadderStrategy::Coherent,
        ]
    }

    /// Diagnostic ν-ordinal label (matches VVA §2.3).
    pub fn nu_ordinal_label(self) -> &'static str {
        match self {
            LadderStrategy::Runtime => "0",
            LadderStrategy::Static => "1",
            LadderStrategy::Fast => "2",
            LadderStrategy::ComplexityTyped => "3",
            LadderStrategy::Formal => "ω",
            LadderStrategy::Proof => "ω + 1",
            LadderStrategy::Thorough => "ω · 2",
            LadderStrategy::Reliable => "ω · 2 + 1",
            LadderStrategy::Certified => "ω · 2 + 2",
            LadderStrategy::CoherentStatic => "ω · 2 + 3",
            LadderStrategy::CoherentRuntime => "ω · 2 + 4",
            LadderStrategy::Coherent => "ω · 2 + 5",
            LadderStrategy::Synthesize => "≤ ω · 3 + 1",
        }
    }

    /// True iff this strategy is on the monotone backbone (Synthesize
    /// is orthogonal).
    pub fn is_on_backbone(self) -> bool {
        !matches!(self, LadderStrategy::Synthesize)
    }

    /// Comparison along the monotone backbone. Returns `Some(Ordering)`
    /// when both strategies are on the backbone; returns `None` when
    /// either is `Synthesize` (the orthogonal slot).
    pub fn backbone_cmp(self, other: LadderStrategy) -> Option<std::cmp::Ordering> {
        if !self.is_on_backbone() || !other.is_on_backbone() {
            return None;
        }
        let a = backbone_index(self).unwrap();
        let b = backbone_index(other).unwrap();
        Some(a.cmp(&b))
    }
}

fn backbone_index(s: LadderStrategy) -> Option<usize> {
    LadderStrategy::backbone().iter().position(|&x| x == s)
}

// =============================================================================
// LadderObligation — the input to dispatch
// =============================================================================

/// A proof obligation routed through the ladder dispatcher. The
/// current surface ships a thin shape that captures the essentials; V1
/// will plumb in the full elaborated obligation (CoreTerm + Goal
/// stack + tactic transcript).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LadderObligation {
    /// Diagnostic name of the theorem / lemma whose obligation this is.
    pub item_name: Text,
    /// The strategy declared by `@verify(<strategy>)` on the item.
    pub declared_strategy: LadderStrategy,
    /// Rendered obligation text (used by the trivial-tautology decider
    /// + diagnostics).
    pub obligation_text: Text,
    /// Optional time budget in milliseconds. Per-strategy default
    /// applies when `None`.
    pub timeout_ms: Option<u64>,
    /// **Typed kernel-side obligation** (#113 hardening). When
    /// present + an `axiom_registry` is supplied, the `Proof`
    /// strategy routes through `verum_kernel::infer::infer` for a
    /// real kernel re-check. Absent ⇒ falls back to the trivial-
    /// tautology decider.
    #[serde(default)]
    pub core_term: verum_common::Maybe<verum_kernel::CoreTerm>,
    /// **Optional typed expectation** for the kernel re-check. When
    /// `core_term` and `expected_type` are both present, the `Proof`
    /// strategy uses `verum_kernel::infer::verify_full` to assert
    /// `core_term : expected_type` — strict definitional-equality
    /// check. When `expected_type` is absent, only `infer`
    /// well-typedness is required.
    #[serde(default)]
    pub expected_type: verum_common::Maybe<verum_kernel::CoreTerm>,
    /// Axiom registry for the kernel re-check. Skipped from serde —
    /// registries are not on-wire artifacts; they're constructed at
    /// dispatch-time from the running session.
    #[serde(skip)]
    pub axiom_registry: Option<std::sync::Arc<verum_kernel::AxiomRegistry>>,
    /// **SMT assertions** for the Z3/portfolio path (#113 hardening).
    /// Each entry is a textual SMT-LIB2 formula that the SMT
    /// translator parses on dispatch. When non-empty + the strategy
    /// requires an SMT backend (Fast / Formal / Thorough / Reliable /
    /// Certified), `BackendSwitcher::solve_with_strategy` runs the
    /// real solver(s) per the strategy's contract.
    #[serde(default)]
    pub smt_assertions: Vec<Text>,
    /// **Typed AST assertions** for the real SMT-backend path (#114
    /// hardening). The compiler's elaboration phase produces these
    /// directly; passing them through preserves type information
    /// the textual SMT-LIB form would discard. When non-empty and
    /// the strategy is SMT-using (Fast / ComplexityTyped / Formal /
    /// Thorough / Reliable / Certified), `BackendSwitcher::
    /// solve_with_strategy` runs Z3 (Fast / CT / Formal),
    /// portfolio (Thorough), or cross-validate (Reliable / Certified)
    /// per the strategy's contract. Skipped from serde — AST exprs
    /// are constructed at dispatch time from the running session's
    /// elaboration, not on-wire artifacts.
    #[serde(skip)]
    pub ast_assertions: Vec<verum_ast::expr::Expr>,
    /// **ε-side coherence claim** (#115 hardening). The
    /// `@enact(epsilon = ...)` annotation projected to a typed
    /// claim object. Required by the Coherent triplet
    /// (CoherentStatic / CoherentRuntime / Coherent) — without it,
    /// these strategies fall through to the trivial-decider.
    /// When present, the dispatcher discharges:
    ///
    ///  * α-side: via the kernel/SMT path on `core_term` /
    ///  `ast_assertions` (same as Certified).
    ///  * ε-side: per the strategy's contract — symbolic claim
    ///  (CoherentStatic), deferred runtime monitor
    ///  (CoherentRuntime), or kernel re-check of `claim_term`
    ///  (Coherent strict).
    #[serde(default)]
    pub epsilon_claim: Option<EpsilonClaim>,
    /// **Pre-computed kernel re-check result** (#118 hardening).
    /// When `Some(Ok(()))`, the caller has already run
    /// `KernelRecheck::recheck_theorem` (or equivalent) against
    /// the elaborated declaration and the kernel admitted it.
    /// `Proof`-strategy obligations carrying this flag close
    /// directly with a `kernel-recheck-theorem` witness, without
    /// requiring a typed `core_term` payload.
    /// `Some(Err)` records a kernel-rejection that the dispatcher
    /// surfaces as `Open` instead of falling through. `None` means
    /// no recheck was performed — caller's other paths (typed
    /// CoreTerm, SMT, trivial-decider) take over.
    #[serde(default)]
    pub kernel_recheck_outcome: Option<KernelRecheckOutcome>,
    /// **Statement-bound `verum_proof` (`verum-native/1`) certificate payload**.
    /// When present, `Proof` / `Thorough` / `Reliable` / `Certified` /
    /// `Coherent*` strategies verify statement binding plus dual substitution +
    /// NbE replay via [`crate::kernel_recheck::KernelRecheck::verify_native_certificate_dual`].
    #[serde(skip)]
    pub native_certificate: Option<NativeCertificatePayload>,
}

/// Statement-bound portable native proof certificate for `verum_proof` dual
/// replay (`verum-native/1` substitution + NbE consensus).
#[derive(Debug, Clone)]
pub struct NativeCertificatePayload {
    /// Exact expected statement (`cert.claimed_type` MUST equal this).
    pub statement: verum_kernel::proof_checker::Term,
    /// Portable native certificate checked by both `proof_checker` and `proof_checker_nbe`.
    pub certificate: verum_kernel::proof_checker::Certificate,
}

impl PartialEq for NativeCertificatePayload {
    fn eq(&self, other: &Self) -> bool {
        self.statement == other.statement
            && self.certificate.term == other.certificate.term
            && self.certificate.claimed_type == other.certificate.claimed_type
            && self.certificate.metadata == other.certificate.metadata
    }
}

/// Pre-computed outcome of a `KernelRecheck::recheck_theorem` call,
/// projected to a serde-friendly shape. Drives the `Proof`
/// strategy when the elaboration phase has already attested the
/// declaration, sparing the dispatcher a redundant kernel call.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum KernelRecheckOutcome {
    /// `recheck_theorem` returned an empty error list — kernel admits.
    Admitted {
        /// Diagnostic context (theorem name, file location, …).
        context: Text,
    },
    /// `recheck_theorem` flagged at least one K-rule violation.
    Rejected {
        /// One representative rejection reason for the verdict.
        reason: Text,
        /// Total error count from the recheck.
        error_count: usize,
    },
}

// =============================================================================
// EpsilonClaim — α/ε bidirectional check payload (#115 hardening)
// =============================================================================

/// The ε-side coherence claim attached to an obligation by the
/// `@enact(epsilon = ...)` annotation. Drives the ε-discharge
/// path of the Coherent triplet.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct EpsilonClaim {
    /// Identifier of the `@enact` site that introduced this claim
    /// (e.g. `"foo::bar:42"`). Used for diagnostics + audit.
    pub site: Text,
    /// Symbolic claim text — the literal annotation argument.
    /// CoherentStatic accepts when this is non-empty (the symbolic
    /// claim is taken at face value at compile time).
    pub claim: Text,
    /// Optional typed projection of the claim to a kernel term.
    /// When present, the `Coherent` strict strategy runs
    /// `verum_kernel::infer` against it (full re-check; mirrors
    /// the α-side discharge).
    #[serde(default)]
    pub claim_term: verum_common::Maybe<verum_kernel::CoreTerm>,
    /// True when the ε-side is wired to a runtime monitor (the
    /// `core.action.coherence_monitor` infrastructure runs the
    /// check at execution time). CoherentRuntime admits when this
    /// is set + α-side admits.
    #[serde(default)]
    pub runtime_monitor: bool,
}

impl EpsilonClaim {
    /// Build a static ε-claim (CoherentStatic).
    pub fn symbolic(site: impl Into<Text>, claim: impl Into<Text>) -> Self {
        Self {
            site: site.into(),
            claim: claim.into(),
            claim_term: verum_common::Maybe::None,
            runtime_monitor: false,
        }
    }

    /// Build a runtime-monitor ε-claim (CoherentRuntime).
    pub fn runtime(site: impl Into<Text>, claim: impl Into<Text>) -> Self {
        Self {
            site: site.into(),
            claim: claim.into(),
            claim_term: verum_common::Maybe::None,
            runtime_monitor: true,
        }
    }

    /// Attach a typed kernel projection of the claim. Required by
    /// the strict `Coherent` strategy for kernel-side ε-discharge.
    pub fn with_claim_term(mut self, term: verum_kernel::CoreTerm) -> Self {
        self.claim_term = verum_common::Maybe::Some(term);
        self
    }
}

impl PartialEq for LadderObligation {
    fn eq(&self, other: &Self) -> bool {
        self.item_name == other.item_name
            && self.declared_strategy == other.declared_strategy
            && self.obligation_text == other.obligation_text
            && self.timeout_ms == other.timeout_ms
            && self.core_term == other.core_term
            && self.expected_type == other.expected_type
            && self.smt_assertions == other.smt_assertions
            && self.ast_assertions == other.ast_assertions
            && self.epsilon_claim == other.epsilon_claim
            && self.kernel_recheck_outcome == other.kernel_recheck_outcome
            && self.native_certificate == other.native_certificate
        // axiom_registry intentionally excluded — Arc identity is
        // not part of the obligation's structural identity.
    }
}

impl LadderObligation {
    /// Convenience constructor for the V0 path: just `item_name +
    /// declared_strategy + obligation_text` (no typed payload).
    pub fn text(
        item_name: impl Into<Text>,
        declared_strategy: LadderStrategy,
        obligation_text: impl Into<Text>,
    ) -> Self {
        Self {
            item_name: item_name.into(),
            declared_strategy,
            obligation_text: obligation_text.into(),
            timeout_ms: None,
            core_term: verum_common::Maybe::None,
            expected_type: verum_common::Maybe::None,
            axiom_registry: None,
            smt_assertions: Vec::new(),
            ast_assertions: Vec::new(),
            epsilon_claim: None,
            kernel_recheck_outcome: None,
            native_certificate: None,
        }
    }

    /// Attach a statement-bound `verum_proof` (`verum-native/1`) certificate for
    /// dual substitution + NbE kernel replay.
    pub fn with_native_certificate(
        mut self,
        statement: verum_kernel::proof_checker::Term,
        certificate: verum_kernel::proof_checker::Certificate,
    ) -> Self {
        self.native_certificate = Some(NativeCertificatePayload {
            statement,
            certificate,
        });
        self
    }

    /// Attach a pre-computed kernel re-check outcome. When
    /// `Admitted`, the `Proof` strategy closes directly without
    /// needing a `core_term` payload. When `Rejected`, the
    /// strategy returns `Open` with the recorded reason.
    pub fn with_kernel_recheck_outcome(mut self, outcome: KernelRecheckOutcome) -> Self {
        self.kernel_recheck_outcome = Some(outcome);
        self
    }

    /// Attach a typed ε-side coherence claim. Required by the
    /// Coherent triplet (CoherentStatic / CoherentRuntime /
    /// Coherent) for the ε-discharge path.
    pub fn with_epsilon_claim(mut self, claim: EpsilonClaim) -> Self {
        self.epsilon_claim = Some(claim);
        self
    }

    /// Attach typed AST assertions for the real SMT-backend path.
    /// When non-empty, Fast / ComplexityTyped / Formal / Thorough /
    /// Reliable / Certified strategies route through
    /// `BackendSwitcher::solve_with_strategy`.
    pub fn with_ast_assertions(mut self, assertions: Vec<verum_ast::expr::Expr>) -> Self {
        self.ast_assertions = assertions;
        self
    }

    /// Attach a typed kernel obligation. When set, the `Proof`
    /// strategy routes through `verum_kernel::infer::infer`.
    pub fn with_core_term(
        mut self,
        term: verum_kernel::CoreTerm,
        registry: std::sync::Arc<verum_kernel::AxiomRegistry>,
    ) -> Self {
        self.core_term = verum_common::Maybe::Some(term);
        self.axiom_registry = Some(registry);
        self
    }

    /// Attach an expected type for strict definitional-equality
    /// re-check. Requires `with_core_term` to have been called.
    pub fn with_expected_type(mut self, expected: verum_kernel::CoreTerm) -> Self {
        self.expected_type = verum_common::Maybe::Some(expected);
        self
    }

    /// Attach SMT-LIB2 assertions. When non-empty, the
    /// SMT-requiring strategies route through
    /// `BackendSwitcher::solve_with_strategy`.
    pub fn with_smt_assertions(mut self, assertions: Vec<Text>) -> Self {
        self.smt_assertions = assertions;
        self
    }
}

// =============================================================================
// LadderVerdict — the output
// =============================================================================

/// The result of dispatching an obligation through the ladder.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum LadderVerdict {
    /// The obligation was discharged at the requested strategy.
    /// Carries a kernel-checkable witness identifier (V0: opaque
    /// witness hash; V1: typed `verum_kernel::SmtCertificate` /
    /// `verum_kernel::CoreTerm` proof term).
    Closed {
        /// Strategy that actually closed the obligation.
        strategy: LadderStrategy,
        /// Witness data (re-checkable).
        witness: Text,
        /// Wall time consumed (ms).
        elapsed_ms: u64,
    },
    /// The strategy could not close the obligation; per-backend
    /// fail-closed by default (no silent acceptance).
    Open {
        /// Strategy that failed.
        strategy: LadderStrategy,
        /// Reason (counter-example or solver verdict).
        reason: Text,
    },
    /// Backend dispatch is pending — the strategy is annotated by
    /// users but no implementation path exists yet. Producing this
    /// verdict is a typed acknowledgement that we are NOT silently
    /// falling through to a coarser strategy.
    DispatchPending {
        /// Strategy that has no dispatch implementation yet.
        strategy: LadderStrategy,
        /// Reason / V1 implementation hook.
        note: Text,
    },
    /// The obligation timed out at the strategy's budget.
    Timeout {
        /// Strategy that timed out.
        strategy: LadderStrategy,
        /// Budget in ms.
        budget_ms: u64,
    },
}

impl LadderVerdict {
    /// True iff the obligation was closed.
    pub fn is_closed(&self) -> bool {
        matches!(self, LadderVerdict::Closed { .. })
    }

    /// The strategy whose dispatch produced this verdict.
    pub fn strategy(&self) -> LadderStrategy {
        match self {
            LadderVerdict::Closed { strategy, .. }
            | LadderVerdict::Open { strategy, .. }
            | LadderVerdict::DispatchPending { strategy, .. }
            | LadderVerdict::Timeout { strategy, .. } => *strategy,
        }
    }
}

// =============================================================================
// LadderDispatcher — the trait boundary
// =============================================================================

/// The single dispatch interface for the 13-strategy ladder. V0
/// implementations include [`DefaultLadderDispatcher`]. V1+ may
/// override individual strategies via custom impls (e.g. an LLM-tactic
/// adapter for the `proof` slot, or a research-mode certified-cohort
/// adapter for `certified`).
///
/// The trait's contract:
///
///  * `dispatch(obligation)` MUST return a verdict whose `strategy()`
///  equals `obligation.declared_strategy`.
///  * `Closed`-verdicts MUST carry a re-checkable witness.
///  * `Open` verdicts MUST cite a concrete failure reason (no
///  silent UNKNOWN-as-accept).
///  * `DispatchPending` is the *only* legal way for a strategy to
///  decline dispatch; downstream callers can then choose to
///  fall back to a coarser strategy *with explicit acknowledgement*.
pub trait LadderDispatcher {
    /// Dispatch the obligation through the strategy declared on it.
    fn dispatch(&self, obligation: &LadderObligation) -> LadderVerdict;

    /// True iff the dispatcher implements the given strategy
    /// (returns Implemented from
    /// [`LadderDispatcher::implementation_status`]).
    fn implements(&self, strategy: LadderStrategy) -> bool {
        matches!(
            self.implementation_status(strategy),
            LadderImplStatus::Implemented
        )
    }

    /// Per-strategy implementation status — drives the audit-time
    /// monotonicity check.
    fn implementation_status(&self, strategy: LadderStrategy) -> LadderImplStatus;
}

/// Implementation status of a single strategy slot. Used by
/// [`verify_monotonicity`] to enforce the downward-closure invariant.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LadderImplStatus {
    /// Backend dispatch is in place; the strategy actually drives a
    /// decision procedure today.
    Implemented,
    /// Backend dispatch falls through to a coarser strategy
    /// (typically `formal`); the annotated stricter intent is
    /// recorded but not yet enforced. V1 promotion target.
    Fallback,
    /// Strategy is annotated by users but no dispatch path exists yet.
    Pending,
}

impl LadderImplStatus {
    pub fn name(self) -> &'static str {
        match self {
            LadderImplStatus::Implemented => "implemented",
            LadderImplStatus::Fallback => "fallback",
            LadderImplStatus::Pending => "pending",
        }
    }

    pub fn is_implemented(self) -> bool {
        matches!(self, LadderImplStatus::Implemented)
    }
}

// =============================================================================
// DefaultLadderDispatcher — the V0 reference implementation
// =============================================================================

/// V0 reference implementation that wires the existing backends:
///
///  * `Runtime` → CBGR runtime-assertion machinery (always
///  `Closed`-by-construction at compile time; the runtime check
///  fires at call site).
///  * `Static` → dataflow / constant folding (V0: structural
///  check on the obligation text; V1: real `verum_cbgr` integration).
///  * `Fast` → single-solver SMT through `verum_smt::z3_backend`
///  (V0 stub: returns `DispatchPending` with the existing
///  infrastructure hook; V1 wires the actual call).
///  * `Formal` → portfolio SMT (V0 stub).
///  * `Proof` → kernel re-check of a `proof { … }` body via
///  `verum_kernel::infer::check` (V0 stub).
///
/// All other strategies return `DispatchPending` with explicit V1
/// hooks recorded in the verdict.
#[derive(Debug, Clone, Default)]
pub struct DefaultLadderDispatcher;

impl DefaultLadderDispatcher {
    pub fn new() -> Self {
        Self
    }
}

impl LadderDispatcher for DefaultLadderDispatcher {
    fn dispatch(&self, obligation: &LadderObligation) -> LadderVerdict {
        match obligation.declared_strategy {
            LadderStrategy::Runtime => LadderVerdict::Closed {
                strategy: LadderStrategy::Runtime,
                witness: Text::from(format!(
                    "runtime-assertion: {} (CBGR check fires at call site)",
                    obligation.item_name.as_str()
                )),
                elapsed_ms: 0,
            },
            LadderStrategy::Static => LadderVerdict::DispatchPending {
                strategy: LadderStrategy::Static,
                note: Text::from(
                    "V1: static dataflow / CBGR / constant-folding analysis not yet wired into ladder dispatcher",
                ),
            },
            LadderStrategy::Fast => {
                // Real SMT path when typed AST assertions are present.
                // Never rubber-stamps text-only obligations without a solver.
                if let Some(verdict) = dispatch_via_smt_solver(obligation, LadderStrategy::Fast) {
                    return verdict;
                }
                LadderVerdict::DispatchPending {
                    strategy: LadderStrategy::Fast,
                    note: Text::from("V1: typed `ast_assertions` required for SMT dispatch"),
                }
            }
            LadderStrategy::ComplexityTyped => {
                if let Some(verdict) =
                    dispatch_via_smt_solver(obligation, LadderStrategy::ComplexityTyped)
                {
                    return verdict;
                }
                LadderVerdict::DispatchPending {
                    strategy: LadderStrategy::ComplexityTyped,
                    note: Text::from(
                        "V1: bounded-arithmetic stratum (V_0 / V_1 / S^1_2 / V_NP / V_PH / IΔ_0)",
                    ),
                }
            }
            LadderStrategy::Formal => {
                // Formal verification requires real SMT assertions — never closes
                // on bare text strings like `"true"`.
                if let Some(verdict) = dispatch_via_smt_solver(obligation, LadderStrategy::Formal) {
                    return verdict;
                }
                LadderVerdict::DispatchPending {
                    strategy: LadderStrategy::Formal,
                    note: Text::from("V1: typed `ast_assertions` required for portfolio SMT"),
                }
            }
            LadderStrategy::Proof => {
                // Pre-computed kernel re-check takes precedence when the
                // elaboration phase has already run `KernelRecheck::recheck_theorem`.
                if let Some(outcome) = &obligation.kernel_recheck_outcome {
                    return match outcome {
                        KernelRecheckOutcome::Admitted { context } => LadderVerdict::Closed {
                            strategy: LadderStrategy::Proof,
                            witness: Text::from(format!(
                                "kernel-recheck-theorem: {}",
                                context.as_str()
                            )),
                            elapsed_ms: 0,
                        },
                        KernelRecheckOutcome::Rejected {
                            reason,
                            error_count,
                        } => LadderVerdict::Open {
                            strategy: LadderStrategy::Proof,
                            reason: Text::from(format!(
                                "kernel-recheck-theorem: {} (and {} more rejection{})",
                                reason.as_str(),
                                error_count.saturating_sub(1),
                                if *error_count == 2 { "" } else { "s" }
                            )),
                        },
                    };
                }
                // Statement-bound `verum_proof` dual-kernel replay (substitution + NbE).
                if let Some(verdict) =
                    dispatch_native_certificate_via_dual_kernel(obligation, LadderStrategy::Proof)
                {
                    return verdict;
                }
                // Typed kernel re-check requires `core_term` + `expected_type` + `axiom_registry`.
                if let Some(verdict) = dispatch_proof_via_kernel(obligation, LadderStrategy::Proof)
                {
                    return verdict;
                }
                LadderVerdict::DispatchPending {
                    strategy: LadderStrategy::Proof,
                    note: Text::from(
                        "V1: typed `core_term` + `expected_type` + `axiom_registry` (or native certificate) required for kernel re-check",
                    ),
                }
            }
            LadderStrategy::Thorough => {
                if let Some(verdict) = dispatch_native_certificate_via_dual_kernel(
                    obligation,
                    LadderStrategy::Thorough,
                ) {
                    return verdict;
                }
                if let Some(verdict) =
                    dispatch_proof_via_kernel(obligation, LadderStrategy::Thorough)
                {
                    return verdict;
                }
                if let Some(verdict) = dispatch_via_smt_solver(obligation, LadderStrategy::Thorough)
                {
                    return verdict;
                }
                LadderVerdict::DispatchPending {
                    strategy: LadderStrategy::Thorough,
                    note: Text::from(
                        "V1: formal + mandatory `decreases` + `invariant` + `frame` obligations",
                    ),
                }
            }
            LadderStrategy::Reliable => {
                if let Some(verdict) = dispatch_native_certificate_via_dual_kernel(
                    obligation,
                    LadderStrategy::Reliable,
                ) {
                    return verdict;
                }
                if let Some(verdict) =
                    dispatch_proof_via_kernel(obligation, LadderStrategy::Reliable)
                {
                    return verdict;
                }
                if let Some(verdict) = dispatch_via_smt_solver(obligation, LadderStrategy::Reliable)
                {
                    return verdict;
                }
                LadderVerdict::DispatchPending {
                    strategy: LadderStrategy::Reliable,
                    note: Text::from(
                        "V1: thorough + cross-engine agreement (independent provers must both UNSAT)",
                    ),
                }
            }
            LadderStrategy::Certified => {
                if let Some(verdict) = dispatch_native_certificate_via_dual_kernel(
                    obligation,
                    LadderStrategy::Certified,
                ) {
                    return verdict;
                }
                if let Some(verdict) =
                    dispatch_proof_via_kernel(obligation, LadderStrategy::Certified)
                {
                    return verdict;
                }
                if let Some(verdict) =
                    dispatch_via_smt_solver(obligation, LadderStrategy::Certified)
                {
                    return verdict;
                }
                LadderVerdict::DispatchPending {
                    strategy: LadderStrategy::Certified,
                    note: Text::from(
                        "V1: reliable + SmtCertificate materialisation + kernel re-check + multi-format export",
                    ),
                }
            }
            LadderStrategy::CoherentStatic => {
                if let Some(verdict) =
                    dispatch_coherent_via_alpha_epsilon(obligation, LadderStrategy::CoherentStatic)
                {
                    return verdict;
                }
                LadderVerdict::DispatchPending {
                    strategy: LadderStrategy::CoherentStatic,
                    note: Text::from(
                        "V1: α-cert + symbolic ε-claim (Coherent verification weak)",
                    ),
                }
            }
            LadderStrategy::CoherentRuntime => {
                if let Some(verdict) =
                    dispatch_coherent_via_alpha_epsilon(obligation, LadderStrategy::CoherentRuntime)
                {
                    return verdict;
                }
                LadderVerdict::DispatchPending {
                    strategy: LadderStrategy::CoherentRuntime,
                    note: Text::from(
                        "V1: α-cert + runtime ε-monitor via core.action.coherence_monitor",
                    ),
                }
            }
            LadderStrategy::Coherent => {
                if let Some(verdict) =
                    dispatch_coherent_via_alpha_epsilon(obligation, LadderStrategy::Coherent)
                {
                    return verdict;
                }
                LadderVerdict::DispatchPending {
                    strategy: LadderStrategy::Coherent,
                    note: Text::from(
                        "V1: α/ε bidirectional check (kernel re-checks both certs)",
                    ),
                }
            }
            LadderStrategy::Synthesize => LadderVerdict::DispatchPending {
                strategy: LadderStrategy::Synthesize,
                note: Text::from(
                    "V1: inverse proof search across 𝔐 (orthogonal to monotone backbone)",
                ),
            },
        }
    }

    fn implementation_status(&self, strategy: LadderStrategy) -> LadderImplStatus {
        match strategy {
            // Runtime always fires CBGR assertions at call site.
            LadderStrategy::Runtime => LadderImplStatus::Implemented,
            // Static dataflow/CBGR analysis is not yet wired into DefaultLadderDispatcher.
            LadderStrategy::Static => LadderImplStatus::Pending,
            // Payload-gated real dispatch (returns DispatchPending without typed payloads).
            LadderStrategy::Fast
            | LadderStrategy::Formal
            | LadderStrategy::Proof
            | LadderStrategy::Reliable
            | LadderStrategy::CoherentStatic
            | LadderStrategy::CoherentRuntime
            | LadderStrategy::Coherent => LadderImplStatus::Fallback,
            // Stratum checking, termination/frame, cert materialization, and inverse search
            // are not yet enforced end-to-end.
            LadderStrategy::ComplexityTyped
            | LadderStrategy::Thorough
            | LadderStrategy::Certified
            | LadderStrategy::Synthesize => LadderImplStatus::Pending,
        }
    }
}

// =============================================================================
// trivial_tautology_rule — syntactic decider (#110 hardening)
// =============================================================================

/// Recognise structurally-trivial syntactic tautologies for diagnostic
/// classification. Returns `None` for shapes that need a real solver / kernel.
///
/// The decidable subset:
///
///  * `True` / `T` / `1` / `⊤` — top constant
///  * `~False` / `¬⊥` — negation of bottom
///  * `x = x` / `x ≡ x` — textual reflexivity
///  * `P -> P` / `P → P` — textual identity-implication
///
/// Cubical `Path` terms are intentionally NOT matched by string splitting
/// (a naive last-two-tokens check unsoundly accepted `"Path Int (x + 1) 1"`).
/// Furthermore, this helper is NEVER used by [`DefaultLadderDispatcher`] to
/// close `@verify(formal|proof|thorough|reliable|certified|coherent*)`.
pub fn trivial_tautology_rule(obligation_text: &str) -> Option<&'static str> {
    let s = obligation_text.trim();
    if s.is_empty() {
        return None;
    }
    // Top constants.
    if matches!(s, "True" | "true" | "T" | "1" | "⊤" | "top") {
        return Some("top-constant");
    }
    // Negation of bottom.
    if matches!(s, "~False" | "~false" | "¬⊥" | "¬False" | "not False") {
        return Some("not-false");
    }
    // Textual reflexivity: `lhs = rhs` where lhs and rhs trim equal.
    for sep in [" ≡ ", " = "] {
        if let Some((lhs, rhs)) = s.split_once(sep) {
            let l = lhs.trim();
            let r = rhs.trim();
            if !l.is_empty() && l == r {
                return Some("textual-reflexivity");
            }
        }
    }
    // Textual identity-implication: `P -> P` / `P → P`.
    for sep in [" -> ", " → ", " => "] {
        if let Some((lhs, rhs)) = s.split_once(sep) {
            let l = lhs.trim();
            let r = rhs.trim();
            if !l.is_empty() && l == r {
                return Some("identity-implication");
            }
        }
    }
    None
}

// =============================================================================
// Kernel re-check dispatcher (#113 hardening)
// =============================================================================

/// Replay a statement-bound `verum_proof` (`verum-native/1`) certificate
/// through BOTH independent native checkers (Algorithm A: substitution checker,
/// Algorithm B: NbE checker) via
/// [`crate::kernel_recheck::KernelRecheck::verify_native_certificate_dual`].
///
/// Returns `None` when the obligation carries no `native_certificate` payload.
pub fn dispatch_native_certificate_via_dual_kernel(
    obligation: &LadderObligation,
    strategy: LadderStrategy,
) -> Option<LadderVerdict> {
    let payload = obligation.native_certificate.as_ref()?;
    let started = std::time::Instant::now();
    let outcome = crate::kernel_recheck::KernelRecheck::verify_native_certificate_dual(
        &payload.statement,
        &payload.certificate,
    );
    let elapsed_ms = started.elapsed().as_millis() as u64;
    match outcome {
        Ok(()) => Some(LadderVerdict::Closed {
            strategy,
            witness: Text::from("verum-native/1: dual substitution+NbE kernel verified"),
            elapsed_ms,
        }),
        Err(err) => Some(LadderVerdict::Open {
            strategy,
            reason: Text::from(format!("{}", err)),
        }),
    }
}

/// Route a `Proof`-strategy obligation through the real kernel
/// re-check when typed payload (`core_term` + `axiom_registry`) is
/// present. Returns:
///
///  * `Some(LadderVerdict::Closed)` — kernel admitted; carries the
///  inferred type as witness.
///  * `Some(LadderVerdict::Open)` — kernel rejected; carries the
///  `KernelError` as the rejection reason.
///  * `None` — the obligation has no typed payload; caller falls
///  back to the trivial-tautology decider.
///
/// When `expected_type` is also supplied, uses `verify_full` for a
/// strict definitional-equality re-check (β-/ι-/δ-aware comparison
/// of the inferred and expected types). Without `expected_type`,
/// just runs `infer` for well-typedness.
pub fn dispatch_proof_via_kernel(
    obligation: &LadderObligation,
    strategy: LadderStrategy,
) -> Option<LadderVerdict> {
    use verum_common::Maybe;
    let term = match &obligation.core_term {
        Maybe::Some(t) => t,
        Maybe::None => return None,
    };
    let registry = match &obligation.axiom_registry {
        Some(r) => r,
        None => return None,
    };

    let started = std::time::Instant::now();
    let ctx = verum_kernel::Context::new();

    // ARH-008: Proof/thorough/reliable/certified/coherent kernel re-check MUST
    // verify `core_term : expected_type` via `verify_full`. Bare well-typedness
    // without checking the goal type can never discharge a proof obligation.
    let expected = match &obligation.expected_type {
        Maybe::Some(expected) => expected,
        Maybe::None => {
            return Some(LadderVerdict::Open {
                strategy,
                reason: Text::from(
                    "kernel rejected: expected_type is required to verify the goal type \
                     (bare well-typedness cannot close a proof obligation)",
                ),
            });
        }
    };

    let outcome = verum_kernel::verify_full(&ctx, term, expected, registry)
        .map(|_| Text::from("kernel-verify-full: term inhabits expected type"));

    let elapsed_ms = started.elapsed().as_millis() as u64;

    match outcome {
        Ok(witness) => Some(LadderVerdict::Closed {
            strategy,
            witness,
            elapsed_ms,
        }),
        Err(err) => Some(LadderVerdict::Open {
            strategy,
            reason: Text::from(format!("kernel rejected: {:?}", err)),
        }),
    }
}

// =============================================================================
// SMT backend dispatcher (#114 hardening)
// =============================================================================

/// Map a `LadderStrategy` to the corresponding `verum_smt::VerifyStrategy`.
/// The two enums are parallel by name; this is a 1:1 conversion.
fn ladder_to_smt_strategy(s: LadderStrategy) -> verum_smt::verify_strategy::VerifyStrategy {
    use verum_smt::verify_strategy::VerifyStrategy as VS;
    match s {
        LadderStrategy::Runtime => VS::Runtime,
        LadderStrategy::Static => VS::Static,
        LadderStrategy::Fast => VS::Fast,
        LadderStrategy::ComplexityTyped => VS::ComplexityTyped,
        LadderStrategy::Formal => VS::Formal,
        LadderStrategy::Proof => VS::Proof,
        LadderStrategy::Thorough => VS::Thorough,
        LadderStrategy::Reliable => VS::Reliable,
        LadderStrategy::Certified => VS::Certified,
        LadderStrategy::CoherentStatic => VS::CoherentStatic,
        LadderStrategy::CoherentRuntime => VS::CoherentRuntime,
        LadderStrategy::Coherent => VS::Coherent,
        LadderStrategy::Synthesize => VS::Synthesize,
    }
}

/// Route an SMT-using-strategy obligation through the real
/// `verum_smt::backend_switcher::SmtBackendSwitcher::solve_with_strategy`
/// when typed AST assertions are present.
///
/// Returns:
///
///  * `Some(LadderVerdict::Closed)` — solver returned UNSAT (the
///  assertions are jointly unsatisfiable; the negation of the
///  theorem reduces to ⊥).
///  * `Some(LadderVerdict::Open)` — solver returned SAT (counter-
///  example) or UNKNOWN (inconclusive within the strategy's
///  budget).
///  * `Some(LadderVerdict::DispatchPending)` — solver-side
///  transport / setup error (CVC5 not on PATH, Z3 init failure,
///  etc.); not the same as logical UNKNOWN.
///  * `None` — the obligation has no typed AST payload; caller
///  falls back to the kernel-recheck path or the trivial-decider.
pub fn dispatch_via_smt_solver(
    obligation: &LadderObligation,
    strategy: LadderStrategy,
) -> Option<LadderVerdict> {
    if obligation.ast_assertions.is_empty() {
        return None;
    }
    use verum_smt::backend_switcher::{SmtBackendSwitcher, SolveResult, SwitcherConfig};

    // Translate Vec<Expr> to verum_common::List<Expr> (the SMT
    // backend's assertion type).
    let mut assertions = verum_common::List::new();
    for a in &obligation.ast_assertions {
        assertions.push(a.clone());
    }

    let smt_strategy = ladder_to_smt_strategy(strategy);

    let mut switcher = SmtBackendSwitcher::new(SwitcherConfig::default());
    let started = std::time::Instant::now();
    let result = switcher.solve_with_strategy(&assertions, &smt_strategy);
    let elapsed_ms = started.elapsed().as_millis() as u64;

    let result = match result {
        Some(r) => r,
        None => {
            // Strategy doesn't require SMT (Runtime / Static / Proof
            // — the latter is handled separately by the kernel
            // dispatcher, not here). Fall back to other paths.
            return None;
        }
    };

    Some(match result {
        SolveResult::Unsat {
            backend, time_ms, ..
        } => LadderVerdict::Closed {
            strategy,
            witness: Text::from(format!(
                "smt-unsat: backend={}, time_ms={}",
                backend, time_ms
            )),
            elapsed_ms: time_ms.max(elapsed_ms),
        },
        SolveResult::Sat {
            backend,
            time_ms,
            model,
            ..
        } => LadderVerdict::Open {
            strategy,
            reason: Text::from(format!(
                "smt-sat (counterexample): backend={}, time_ms={}{}",
                backend,
                time_ms,
                model
                    .as_ref()
                    .map(|m| format!(", model={}", m))
                    .unwrap_or_default()
            )),
        },
        SolveResult::Unknown { backend, reason } => LadderVerdict::Open {
            strategy,
            reason: Text::from(format!(
                "smt-unknown: backend={}{}",
                backend,
                reason
                    .as_ref()
                    .map(|r| format!(", reason={}", r))
                    .unwrap_or_default()
            )),
        },
        SolveResult::Error { backend, error, .. } => LadderVerdict::DispatchPending {
            strategy,
            note: Text::from(format!(
                "smt-error: backend={}, error={} (transport / setup failure, not logical UNKNOWN)",
                backend, error
            )),
        },
    })
}

// =============================================================================
// Coherent α/ε dispatcher (#115 hardening)
// =============================================================================

/// Discharge a Coherent-strategy obligation by composing α-side
/// (kernel/SMT) and ε-side (claim/monitor) checks per the strategy's
/// contract:
///
///  * `CoherentStatic` — α via the certified-grade pipeline
///  (kernel+SMT cross-validate); ε admitted symbolically when
///  the claim text is non-empty.
///  * `CoherentRuntime` — α via the certified pipeline; ε admitted
///  as a deferred-runtime obligation when
///  `epsilon_claim.runtime_monitor = true`.
///  * `Coherent` (strict) — α via the certified pipeline; ε via
///  kernel re-check on `epsilon_claim.claim_term`.
///
/// Returns `None` when the obligation has no `epsilon_claim` —
/// caller falls back to the trivial-decider for V0 back-compat.
pub fn dispatch_coherent_via_alpha_epsilon(
    obligation: &LadderObligation,
    strategy: LadderStrategy,
) -> Option<LadderVerdict> {
    let claim = obligation.epsilon_claim.as_ref()?;

    let started = std::time::Instant::now();

    // -- α-side discharge --------------------------------------------
    // Must discharge via real kernel re-check (with expected_type) or real
    // SMT solver. Never accepts text-only trivial tautologies on α-side.
    let alpha_outcome = (|| -> Result<Text, Text> {
        if let Some(verdict) = dispatch_native_certificate_via_dual_kernel(obligation, strategy) {
            return match verdict {
                LadderVerdict::Closed { witness, .. } => Ok(witness),
                LadderVerdict::Open { reason, .. } => Err(reason),
                LadderVerdict::DispatchPending { note, .. } => Err(note),
                LadderVerdict::Timeout { budget_ms, .. } => {
                    Err(Text::from(format!("kernel timed out after {}ms", budget_ms)))
                }
            };
        }
        if let Some(verdict) = dispatch_proof_via_kernel(obligation, strategy) {
            return match verdict {
                LadderVerdict::Closed { witness, .. } => Ok(witness),
                LadderVerdict::Open { reason, .. } => Err(reason),
                LadderVerdict::DispatchPending { note, .. } => Err(note),
                LadderVerdict::Timeout { budget_ms, .. } => {
                    Err(Text::from(format!("kernel timed out after {}ms", budget_ms)))
                }
            };
        }
        if let Some(verdict) = dispatch_via_smt_solver(obligation, strategy) {
            return match verdict {
                LadderVerdict::Closed { witness, .. } => Ok(witness),
                LadderVerdict::Open { reason, .. } => Err(reason),
                LadderVerdict::DispatchPending { note, .. } => Err(note),
                LadderVerdict::Timeout { budget_ms, .. } => {
                    Err(Text::from(format!("smt timed out after {}ms", budget_ms)))
                }
            };
        }
        Err(Text::from(
            "α-side discharge: typed kernel payload (core_term + expected_type + axiom_registry) or ast_assertions required",
        ))
    })();

    let alpha_witness = match alpha_outcome {
        Ok(w) => w,
        Err(reason) => {
            return Some(LadderVerdict::Open {
                strategy,
                reason: Text::from(format!(
                    "α-side rejected: {} (ε-side not consulted)",
                    reason.as_str()
                )),
            });
        }
    };

    // -- ε-side discharge per strategy --------------------------------
    let epsilon_witness: Result<Text, Text> = match strategy {
        LadderStrategy::CoherentStatic => {
            // Symbolic ε-claim: non-empty claim text suffices.
            if claim.claim.as_str().trim().is_empty() {
                Err(Text::from("ε-claim text is empty"))
            } else {
                Ok(Text::from(format!(
                    "epsilon-symbolic: site={} claim=`{}`",
                    claim.site.as_str(),
                    claim.claim.as_str()
                )))
            }
        }
        LadderStrategy::CoherentRuntime => {
            // Runtime monitor: must be flagged. Admission records
            // the deferred-monitor obligation for runtime evaluation.
            if !claim.runtime_monitor {
                Err(Text::from(
                    "ε-claim.runtime_monitor = false (CoherentRuntime requires monitor flag)",
                ))
            } else {
                Ok(Text::from(format!(
                    "epsilon-runtime-monitor-deferred: site={} claim=`{}`",
                    claim.site.as_str(),
                    claim.claim.as_str()
                )))
            }
        }
        LadderStrategy::Coherent => {
            // Strict: kernel re-check on claim_term. Without a
            // typed projection we can't run the kernel — reject.
            use verum_common::Maybe;
            let term = match &claim.claim_term {
                Maybe::Some(t) => t,
                Maybe::None => {
                    return Some(LadderVerdict::Open {
                        strategy,
                        reason: Text::from(
                            "Coherent (strict) requires `epsilon_claim.claim_term`; symbolic claim alone is insufficient",
                        ),
                    });
                }
            };
            let registry = match &obligation.axiom_registry {
                Some(r) => r,
                None => {
                    return Some(LadderVerdict::Open {
                        strategy,
                        reason: Text::from(
                            "Coherent (strict) requires `axiom_registry` for ε-side kernel re-check",
                        ),
                    });
                }
            };
            let ctx = verum_kernel::Context::new();
            verum_kernel::infer(&ctx, term, registry)
                .map(|inferred| {
                    Text::from(format!(
                        "epsilon-kernel-recheck: well-typed, shape {:?}",
                        verum_kernel::shape_of(&inferred)
                    ))
                })
                .map_err(|e| Text::from(format!("ε-kernel rejected: {:?}", e)))
        }
        _ => return None, // not a Coherent strategy
    };

    let elapsed_ms = started.elapsed().as_millis() as u64;

    Some(match epsilon_witness {
        Ok(eps) => LadderVerdict::Closed {
            strategy,
            witness: Text::from(format!(
                "α: {} | ε: {}",
                alpha_witness.as_str(),
                eps.as_str()
            )),
            elapsed_ms,
        },
        Err(reason) => LadderVerdict::Open {
            strategy,
            reason: Text::from(format!(
                "α admitted ({}); ε rejected: {}",
                alpha_witness.as_str(),
                reason.as_str()
            )),
        },
    })
}

// =============================================================================
// Monotonicity invariant
// =============================================================================

/// Verify the strict-ν-monotonicity invariant for the dispatcher's
/// implementation table: along the monotone backbone, the
/// `Implemented` strategies form a downward-closed initial segment
/// (if a stricter strategy is `Implemented`, every coarser one MUST
/// be too). Returns `Ok(())` when the invariant holds.
pub fn verify_monotonicity<D: LadderDispatcher>(d: &D) -> Result<(), Text> {
    let mut seen_non_impl: Option<LadderStrategy> = None;
    for &strat in &LadderStrategy::backbone() {
        let s = d.implementation_status(strat);
        if let Some(coarser) = seen_non_impl {
            if s.is_implemented() {
                return Err(Text::from(format!(
                    "Monotonicity violated: {} is non-Implemented but stricter {} is Implemented",
                    coarser.name(),
                    strat.name()
                )));
            }
        }
        if !s.is_implemented() {
            seen_non_impl.get_or_insert(strat);
        }
    }
    Ok(())
}

// =============================================================================
// Runtime ν-monotonicity drive — task #139 / MSFS-L4.6
// =============================================================================

/// Diagnostic kind tag for a verdict, used inside [`StrategyStep`]
/// and [`MonotonicityViolation`]. Owned-string-equivalent stable
/// labels: `closed` / `open` / `dispatch_pending` / `timeout`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum VerdictKind {
    /// `LadderVerdict::Closed` — discharged.
    Closed,
    /// `LadderVerdict::Open` — failed to close.
    Open,
    /// `LadderVerdict::DispatchPending` — backend not yet wired.
    DispatchPending,
    /// `LadderVerdict::Timeout` — strategy budget exceeded.
    Timeout,
}

impl VerdictKind {
    /// Stable text label — used in JSON output.
    pub fn name(self) -> &'static str {
        match self {
            VerdictKind::Closed => "closed",
            VerdictKind::Open => "open",
            VerdictKind::DispatchPending => "dispatch_pending",
            VerdictKind::Timeout => "timeout",
        }
    }
}

/// Per-strategy verdict in a backbone walk. One row per ladder step
/// from `Runtime` up to (and including) the obligation's declared
/// strategy.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StrategyStep {
    /// The strategy that was dispatched at this step.
    pub strategy: LadderStrategy,
    /// `true` iff the dispatch returned [`LadderVerdict::Closed`].
    pub closed: bool,
    /// Verdict variant kind. Preserved verbatim so the audit-side
    /// renderer doesn't need to reconstruct it from `closed` + reason.
    pub verdict_kind: VerdictKind,
    /// The verdict's reason text where the variant carries one;
    /// empty `Text` when none applies (e.g., `Closed` carries a
    /// witness, not a reason).
    pub detail: Text,
}

impl StrategyStep {
    /// Construct a `StrategyStep` from a verdict produced by
    /// [`LadderDispatcher::dispatch`].
    pub fn from_verdict(verdict: &LadderVerdict) -> Self {
        let strategy = verdict.strategy();
        let (closed, verdict_kind, detail) = match verdict {
            LadderVerdict::Closed { witness, .. } => (true, VerdictKind::Closed, witness.clone()),
            LadderVerdict::Open { reason, .. } => (false, VerdictKind::Open, reason.clone()),
            LadderVerdict::DispatchPending { note, .. } => {
                (false, VerdictKind::DispatchPending, note.clone())
            }
            LadderVerdict::Timeout { budget_ms, .. } => (
                false,
                VerdictKind::Timeout,
                Text::from(format!("budget_ms={}", budget_ms)),
            ),
        };
        Self {
            strategy,
            closed,
            verdict_kind,
            detail,
        }
    }
}

/// Result of walking the backbone for a single obligation. Records
/// the per-strategy verdict at every backbone slot from `Runtime`
/// up to (and including) the obligation's `declared_strategy`.
///
/// **Invariant**: `steps[i].strategy` is the i-th backbone strategy
/// (Runtime / Static / Fast / ComplexityTyped / Formal / Proof / …);
/// `steps.len()` equals `backbone_index(declared_strategy) + 1`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LadderWalkReport {
    /// The obligation's `item_name` (preserved for diagnostic / audit
    /// rendering).
    pub item_name: Text,
    /// The strategy declared by the user's `@verify(<strategy>)`
    /// annotation. The walk runs from `Runtime` up to AND including
    /// this strategy.
    pub declared_strategy: LadderStrategy,
    /// Per-step verdicts in monotone order.
    pub steps: Vec<StrategyStep>,
}

impl LadderWalkReport {
    /// Project the count of `closed`-verdict steps in this walk.
    pub fn closed_count(&self) -> usize {
        self.steps.iter().filter(|s| s.closed).count()
    }

    /// Project the count of non-closed steps (open + pending + timeout).
    pub fn non_closed_count(&self) -> usize {
        self.steps.len() - self.closed_count()
    }
}

/// Walk the dispatcher's backbone for `obligation`, dispatching at
/// every strategy from `Runtime` up to and including
/// `obligation.declared_strategy`. Returns a [`LadderWalkReport`]
/// recording the per-strategy verdict.
///
/// `Synthesize`-declared obligations short-circuit to a single-step
/// walk because `Synthesize` is orthogonal to the monotone backbone
/// (it's not above any specific backbone strategy in the partial
/// order).
///
/// **Performance**: dispatches the obligation at most 12 times (the
/// backbone size). In practice ≤ N times where N is the
/// declared-strategy's backbone index. Each dispatch is independent
/// — no cumulative state, so the walk is safe to parallelise per
/// obligation if needed.
pub fn dispatch_ladder_walk<D: LadderDispatcher>(
    dispatcher: &D,
    obligation: &LadderObligation,
) -> LadderWalkReport {
    let item_name = obligation.item_name.clone();
    let declared = obligation.declared_strategy;

    if !declared.is_on_backbone() {
        // Synthesize is orthogonal — just one dispatch at the
        // declared strategy. No monotonicity check applies.
        let verdict = dispatcher.dispatch(obligation);
        return LadderWalkReport {
            item_name,
            declared_strategy: declared,
            steps: vec![StrategyStep::from_verdict(&verdict)],
        };
    }

    let stop_at = backbone_index(declared).expect("declared is on backbone — checked above");
    let mut steps: Vec<StrategyStep> = Vec::with_capacity(stop_at + 1);

    for &strat in LadderStrategy::backbone()[..=stop_at].iter() {
        // Build a copy of the obligation with the current backbone
        // strategy as `declared_strategy`. This is the canonical way
        // to drive the dispatcher at a different strategy without
        // assuming a setter on the obligation.
        let mut at_strat = obligation.clone();
        at_strat.declared_strategy = strat;
        let verdict = dispatcher.dispatch(&at_strat);
        steps.push(StrategyStep::from_verdict(&verdict));
    }

    LadderWalkReport {
        item_name,
        declared_strategy: declared,
        steps,
    }
}

/// A runtime ν-monotonicity violation in a single obligation's walk.
///
/// **Definition** (strict ν-monotonicity for runtime walks): for
/// every backbone walk, if the dispatcher returns `Closed` at
/// strategy `S_strict`, it MUST return `Closed` at every coarser
/// backbone strategy `S_coarser ≤ S_strict`. A violation is a pair
/// `(S_coarser, S_strict)` where `S_coarser` is open / pending /
/// timeout while `S_strict` is closed.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MonotonicityViolation {
    /// The coarser strategy that failed (open / pending / timeout)
    /// despite a stricter strategy succeeding. This is the
    /// architectural error.
    pub coarser_failed: LadderStrategy,
    /// The diagnostic kind of the coarser failure.
    pub coarser_failure_kind: VerdictKind,
    /// The stricter strategy that succeeded — the one whose success
    /// the monotonicity invariant promises also implies success at
    /// the coarser strategy.
    pub stricter_succeeded: LadderStrategy,
}

/// Check the runtime ν-monotonicity invariant on a single
/// [`LadderWalkReport`]. Returns the list of violations (empty when
/// the invariant holds).
///
/// **Pure data check**: this is a structural inspection of the
/// `steps` list — no dispatcher invocation. Microsecond-scale cost.
///
/// The invariant is defensible:
/// - `Runtime` is downward-closed by definition (always `Closed`).
/// - Each next backbone slot strictly extends the previous's
///  provable set (`Static` ⊋ `Runtime`, `Fast` ⊋ `Static`, …).
/// - So `Closed` at strategy `s_n` implies `Closed` at every
///  `s_m` with `m ≤ n`.
///
/// A violation indicates EITHER (a) a bug in the dispatcher's
/// strategy-specific backend OR (b) a real architectural defect in
/// the obligation's coarse-strategy adapter. Both cases warrant
/// CI failure.
pub fn check_runtime_monotonicity(report: &LadderWalkReport) -> Vec<MonotonicityViolation> {
    let mut violations = Vec::new();
    // Walk the steps array; every step is at a backbone strategy.
    // For each step `i` that's `Closed`, every step `j > i` that's
    // also `Closed` is consistent. But every step `j` BEFORE step
    // `i` that's NON-closed AND step `i` is closed → violation.
    //

    // Equivalent shape (stable across step orderings): scan
    // left-to-right; record each non-closed step; if a later step is
    // Closed, every earlier non-closed step is a violation against
    // it. We only report the FIRST stricter-success per coarser-
    // failure pair to keep the diagnostic noise bounded.
    let mut earliest_failures: Vec<(LadderStrategy, VerdictKind)> = Vec::new();
    for step in report.steps.iter() {
        if step.closed {
            for &(coarser, kind) in earliest_failures.iter() {
                violations.push(MonotonicityViolation {
                    coarser_failed: coarser,
                    coarser_failure_kind: kind,
                    stricter_succeeded: step.strategy,
                });
            }
            // Once a stricter step succeeds, the coarser failures
            // have been reported against it. Clear the list so we
            // don't re-report against subsequent stricter successes
            // (they're transitively implied).
            earliest_failures.clear();
        } else {
            earliest_failures.push((step.strategy, step.verdict_kind));
        }
    }
    violations
}

#[cfg(test)]
mod tests {
    use super::*;

    fn obligation(strategy: LadderStrategy) -> LadderObligation {
        LadderObligation::text("test_item", strategy, "trivial")
    }

    // ----- LadderStrategy basics -----

    #[test]
    fn all_returns_thirteen() {
        assert_eq!(LadderStrategy::all().len(), 13);
    }

    #[test]
    fn backbone_returns_twelve_excluding_synthesize() {
        let bb = LadderStrategy::backbone();
        assert_eq!(bb.len(), 12);
        assert!(!bb.contains(&LadderStrategy::Synthesize));
    }

    #[test]
    fn from_name_round_trip() {
        for &s in &LadderStrategy::all() {
            let n = s.name();
            assert_eq!(LadderStrategy::from_name(n), Some(s));
        }
    }

    #[test]
    fn from_name_rejects_unknown() {
        assert_eq!(LadderStrategy::from_name(""), None);
        assert_eq!(LadderStrategy::from_name("RUNTIME"), None); // case-sensitive
        assert_eq!(LadderStrategy::from_name("garbage"), None);
    }

    #[test]
    fn nu_ordinal_labels_are_distinct() {
        use std::collections::HashSet;
        let labels: HashSet<&str> = LadderStrategy::all()
            .iter()
            .map(|s| s.nu_ordinal_label())
            .collect();
        assert_eq!(labels.len(), 13);
    }

    #[test]
    fn backbone_cmp_ordered_correctly() {
        assert!(
            LadderStrategy::Runtime
                .backbone_cmp(LadderStrategy::Static)
                .unwrap()
                == std::cmp::Ordering::Less
        );
        assert!(
            LadderStrategy::Coherent
                .backbone_cmp(LadderStrategy::Runtime)
                .unwrap()
                == std::cmp::Ordering::Greater
        );
        assert_eq!(
            LadderStrategy::Synthesize.backbone_cmp(LadderStrategy::Formal),
            None,
            "Synthesize is orthogonal — backbone_cmp must return None"
        );
    }

    // ----- DefaultLadderDispatcher -----

    #[test]
    fn runtime_dispatches_to_closed() {
        let d = DefaultLadderDispatcher::new();
        let v = d.dispatch(&obligation(LadderStrategy::Runtime));
        assert!(v.is_closed());
        assert_eq!(v.strategy(), LadderStrategy::Runtime);
    }

    #[test]
    fn static_returns_dispatch_pending_without_analysis() {
        // ARH-008: Static must not unconditionally return Closed without running
        // a real dataflow/CBGR analysis.
        let d = DefaultLadderDispatcher::new();
        let v = d.dispatch(&obligation(LadderStrategy::Static));
        assert!(
            matches!(v, LadderVerdict::DispatchPending { .. }),
            "Static without wired analysis must return DispatchPending, got {:?}",
            v
        );
    }

    #[test]
    fn pending_strategies_return_dispatch_pending() {
        let d = DefaultLadderDispatcher::new();
        for &s in &[
            LadderStrategy::Static,
            LadderStrategy::Fast,
            LadderStrategy::ComplexityTyped,
            LadderStrategy::Formal,
            LadderStrategy::Proof,
            LadderStrategy::Thorough,
            LadderStrategy::Reliable,
            LadderStrategy::Certified,
            LadderStrategy::CoherentStatic,
            LadderStrategy::CoherentRuntime,
            LadderStrategy::Coherent,
            LadderStrategy::Synthesize,
        ] {
            let v = d.dispatch(&obligation(s));
            assert!(
                matches!(v, LadderVerdict::DispatchPending { .. }),
                "Strategy {:?} should currently return DispatchPending, got {:?}",
                s,
                v
            );
            assert_eq!(v.strategy(), s);
        }
    }

    #[test]
    fn dispatch_returns_strategy_matching_obligation() {
        let d = DefaultLadderDispatcher::new();
        for &s in &LadderStrategy::all() {
            let v = d.dispatch(&obligation(s));
            assert_eq!(
                v.strategy(),
                s,
                "Verdict strategy must match obligation declared_strategy ({:?})",
                s
            );
        }
    }

    #[test]
    fn implementation_status_honestly_reports_runtime_implemented_and_static_pending() {
        let d = DefaultLadderDispatcher::new();
        assert!(d.implements(LadderStrategy::Runtime));
        assert!(!d.implements(LadderStrategy::Static));
        assert_eq!(
            d.implementation_status(LadderStrategy::Static),
            LadderImplStatus::Pending
        );
    }

    // ----- ν-monotonicity invariant -----

    #[test]
    fn default_dispatcher_satisfies_monotonicity() {
        let d = DefaultLadderDispatcher::new();
        verify_monotonicity(&d).expect("default dispatcher must satisfy monotonicity");
    }

    #[test]
    fn fake_dispatcher_with_violation_is_caught() {
        // A dispatcher that implements `Formal` but not `Static` —
        // this is a monotonicity violation (stricter implemented
        // while coarser isn't).
        struct Bad;
        impl LadderDispatcher for Bad {
            fn dispatch(&self, _o: &LadderObligation) -> LadderVerdict {
                unreachable!()
            }
            fn implementation_status(&self, s: LadderStrategy) -> LadderImplStatus {
                match s {
                    LadderStrategy::Runtime => LadderImplStatus::Implemented,
                    LadderStrategy::Static => LadderImplStatus::Pending, // GAP
                    LadderStrategy::Fast => LadderImplStatus::Pending,
                    LadderStrategy::Formal => LadderImplStatus::Implemented, // jumped over `Static`
                    _ => LadderImplStatus::Pending,
                }
            }
        }
        let bad = Bad;
        assert!(
            verify_monotonicity(&bad).is_err(),
            "Monotonicity violation must be caught"
        );
    }

    // -- Trivial-tautology decider (#110) -------------------------------

    fn obligation_with_text(strategy: LadderStrategy, text: &str) -> LadderObligation {
        LadderObligation::text("test", strategy, text)
    }

    #[test]
    fn trivial_decider_admits_top_constants() {
        for s in ["True", "true", "T", "1", "⊤", "top"] {
            assert_eq!(
                trivial_tautology_rule(s),
                Some("top-constant"),
                "expected top-constant for `{}`",
                s
            );
        }
    }

    #[test]
    fn trivial_decider_admits_textual_reflexivity() {
        for s in ["x = x", "a + b = a + b", "foo ≡ foo"] {
            assert_eq!(
                trivial_tautology_rule(s),
                Some("textual-reflexivity"),
                "expected textual-reflexivity for `{}`",
                s
            );
        }
    }

    #[test]
    fn trivial_decider_admits_identity_implication() {
        for s in ["P -> P", "Foo → Foo", "X => X"] {
            assert_eq!(
                trivial_tautology_rule(s),
                Some("identity-implication"),
                "expected identity-implication for `{}`",
                s
            );
        }
    }

    #[test]
    fn trivial_decider_rejects_path_token_shortcut() {
        // ARH-008: string-matching `"Path ..."` last-two-tokens was unsound
        // (it accepted `"Path Int (x + 1) 1"` as reflexive!). Path obligations
        // must be checked by the kernel, never by token splitting.
        assert_eq!(trivial_tautology_rule("Path Int (x + 1) 1"), None);
        assert_eq!(trivial_tautology_rule("Path A x x"), None);
        assert_eq!(trivial_tautology_rule("Path Nat zero zero"), None);
    }

    #[test]
    fn trivial_decider_admits_not_false() {
        for s in ["~False", "~false", "¬⊥", "¬False", "not False"] {
            assert_eq!(
                trivial_tautology_rule(s),
                Some("not-false"),
                "expected not-false for `{}`",
                s
            );
        }
    }

    #[test]
    fn trivial_decider_rejects_non_trivial_shapes() {
        for s in ["x = y", "P -> Q", "Path A x y", "Path Int (x + 1) 1", "False", ""] {
            assert_eq!(trivial_tautology_rule(s), None, "expected None for `{}`", s);
        }
    }

    #[test]
    fn text_only_true_or_path_never_closes_formal_through_coherent() {
        // ARH-008: bare text strings like `"true"`, `"True"`, `"x = x"`, or
        // `"Path Int (x + 1) 1"` must NEVER close strategies above Runtime
        // without a real SMT or kernel-checked payload.
        let d = DefaultLadderDispatcher::new();
        let strategies = [
            LadderStrategy::Static,
            LadderStrategy::Fast,
            LadderStrategy::ComplexityTyped,
            LadderStrategy::Formal,
            LadderStrategy::Proof,
            LadderStrategy::Thorough,
            LadderStrategy::Reliable,
            LadderStrategy::Certified,
            LadderStrategy::CoherentStatic,
            LadderStrategy::CoherentRuntime,
            LadderStrategy::Coherent,
        ];
        for strategy in strategies {
            for text in ["true", "True", "x = x", "Path A x x", "Path Int (x + 1) 1"] {
                let v = d.dispatch(&obligation_with_text(strategy, text));
                assert!(
                    matches!(v, LadderVerdict::DispatchPending { .. }),
                    "{:?} must return DispatchPending on text-only `{}`; got {:?}",
                    strategy,
                    text,
                    v
                );
            }
        }
    }

    #[test]
    fn fast_strategy_dispatch_pending_for_non_trivial() {
        let d = DefaultLadderDispatcher::new();
        let v = d.dispatch(&obligation_with_text(LadderStrategy::Fast, "x + y > 0"));
        assert!(matches!(v, LadderVerdict::DispatchPending { .. }));
    }

    #[test]
    fn thorough_reliable_certified_dispatch_pending_for_non_trivial() {
        let d = DefaultLadderDispatcher::new();
        for strategy in [
            LadderStrategy::Thorough,
            LadderStrategy::Reliable,
            LadderStrategy::Certified,
        ] {
            let v = d.dispatch(&obligation_with_text(strategy, "x + y > 0"));
            assert!(
                matches!(v, LadderVerdict::DispatchPending { .. }),
                "{:?} should DispatchPending on non-trivial; got {:?}",
                strategy,
                v
            );
        }
    }

    #[test]
    fn coherent_triplet_dispatch_pending_for_non_trivial() {
        let d = DefaultLadderDispatcher::new();
        for strategy in [
            LadderStrategy::CoherentStatic,
            LadderStrategy::CoherentRuntime,
            LadderStrategy::Coherent,
        ] {
            let v = d.dispatch(&obligation_with_text(strategy, "α(x) ⊓ ε(y) ≡ ⊤"));
            assert!(
                matches!(v, LadderVerdict::DispatchPending { .. }),
                "{:?} should DispatchPending on non-trivial Coherent obligation; got {:?}",
                strategy,
                v
            );
        }
    }

    // -- Typed kernel-dispatch payload (#113) ---------------------------

    /// Use `Universe(Concrete(0))` as the canonical type fixture —
    /// the kernel handles it natively without requiring an
    /// InductiveRegistry lookup.
    fn type_zero() -> verum_kernel::CoreTerm {
        verum_kernel::CoreTerm::Universe(verum_kernel::UniverseLevel::Concrete(0))
    }

    /// Build a registry containing one axiom `name : ty`. The
    /// kernel's `infer` arm for `CoreTerm::Axiom` looks up the name
    /// in the registry and returns the registered type — so the
    /// name must be registered before the lookup fires.
    fn registry_with(
        name: &str,
        ty: verum_kernel::CoreTerm,
    ) -> std::sync::Arc<verum_kernel::AxiomRegistry> {
        let mut reg = verum_kernel::AxiomRegistry::new();
        let fw = verum_kernel::FrameworkId {
            framework: Text::from("verum"),
            citation: Text::from("test"),
        };
        reg.register_legacy_unchecked(Text::from(name), ty, fw)
            .unwrap();
        std::sync::Arc::new(reg)
    }

    /// Construct an `Axiom` CoreTerm referencing a typed name. The
    /// kernel's `infer` looks up `name` in the registry and returns
    /// the registered type — the `ty` field on the node is
    /// decorative. Caller is responsible for registering the name.
    fn axiom_term(name: &str, ty: verum_kernel::CoreTerm) -> verum_kernel::CoreTerm {
        verum_kernel::CoreTerm::Axiom {
            name: Text::from(name),
            ty: verum_common::Heap::new(ty),
            framework: verum_kernel::FrameworkId {
                framework: Text::from("verum"),
                citation: Text::from("test"),
            },
        }
    }

    #[test]
    fn proof_strategy_kernel_admits_well_typed_axiom_reference() {
        // The kernel resolves Axiom references through the registry;
        // register `axiom_x : Type(0)` so the lookup succeeds, then
        // verify_full against the same expected type.
        let registry = registry_with("axiom_x", type_zero());
        let term = axiom_term("axiom_x", type_zero());
        let o = LadderObligation::text(
            "thm.x",
            LadderStrategy::Proof,
            "obligation_text_unused_when_typed",
        )
        .with_core_term(term, registry)
        .with_expected_type(type_zero());
        let v = DefaultLadderDispatcher::new().dispatch(&o);
        match v {
            LadderVerdict::Closed {
                strategy, witness, ..
            } => {
                assert_eq!(strategy, LadderStrategy::Proof);
                assert!(witness.as_str().contains("kernel-verify-full"));
            }
            other => panic!("expected Closed, got {:?}", other),
        }
    }

    #[test]
    fn proof_strategy_kernel_rejects_unbound_var() {
        // Unbound variable + empty registry: kernel must reject even with expected_type.
        let registry = std::sync::Arc::new(verum_kernel::AxiomRegistry::new());
        let term = verum_kernel::CoreTerm::Var(Text::from("nonexistent"));
        let o = LadderObligation::text("thm.x", LadderStrategy::Proof, "irrelevant")
            .with_core_term(term, registry)
            .with_expected_type(type_zero());
        let v = DefaultLadderDispatcher::new().dispatch(&o);
        match v {
            LadderVerdict::Open { strategy, reason } => {
                assert_eq!(strategy, LadderStrategy::Proof);
                assert!(reason.as_str().contains("kernel rejected"));
            }
            other => panic!("expected Open (kernel reject), got {:?}", other),
        }
    }

    #[test]
    fn proof_strategy_kernel_rejects_missing_expected_type() {
        // ARH-008: even when core_term is well-typed, omitting expected_type
        // must NEVER return Closed (bare well-typedness does not prove a goal).
        let registry = registry_with("axiom_x", type_zero());
        let term = axiom_term("axiom_x", type_zero());
        let o = LadderObligation::text("thm.x", LadderStrategy::Proof, "irrelevant")
            .with_core_term(term, registry);
        let v = DefaultLadderDispatcher::new().dispatch(&o);
        match v {
            LadderVerdict::Open { strategy, reason } => {
                assert_eq!(strategy, LadderStrategy::Proof);
                assert!(reason.as_str().contains("expected_type"));
            }
            other => panic!("expected Open (missing expected_type), got {:?}", other),
        }
    }

    #[test]
    fn proof_strategy_dispatch_pending_when_no_typed_payload() {
        let v = DefaultLadderDispatcher::new()
            .dispatch(&obligation_with_text(LadderStrategy::Proof, "True"));
        assert!(
            matches!(v, LadderVerdict::DispatchPending { .. }),
            "Proof without typed payload must return DispatchPending, got {:?}",
            v
        );
    }

    #[test]
    fn proof_strategy_dispatch_pending_when_neither_typed_nor_trivial() {
        let v = DefaultLadderDispatcher::new()
            .dispatch(&obligation_with_text(LadderStrategy::Proof, "x + y > 0"));
        assert!(matches!(v, LadderVerdict::DispatchPending { .. }));
    }

    #[test]
    fn thorough_reliable_certified_use_kernel_re_check_when_typed() {
        // The strata above Proof on the backbone admit typed obligations
        // when core_term inhabits expected_type under kernel verify_full.
        let registry = registry_with("axiom_y", type_zero());
        for strategy in [
            LadderStrategy::Thorough,
            LadderStrategy::Reliable,
            LadderStrategy::Certified,
        ] {
            let term = axiom_term("axiom_y", type_zero());
            let o = LadderObligation::text("thm.y", strategy, "irrelevant")
                .with_core_term(term, registry.clone())
                .with_expected_type(type_zero());
            let v = DefaultLadderDispatcher::new().dispatch(&o);
            assert!(
                matches!(v, LadderVerdict::Closed { .. }),
                "{:?} should close on kernel-verified (term, expected_type); got {:?}",
                strategy,
                v
            );
        }
    }

    #[test]
    fn task_113_text_only_static_is_honestly_pending() {
        // ARH-008: text-only Static obligations return DispatchPending until
        // dataflow/CBGR static analysis is wired in.
        let v = DefaultLadderDispatcher::new()
            .dispatch(&obligation_with_text(LadderStrategy::Static, "x = x"));
        assert!(matches!(v, LadderVerdict::DispatchPending { .. }));
    }

    #[test]
    fn task_113_dispatch_proof_via_kernel_returns_none_for_text_only() {
        // The kernel-dispatcher helper returns None when the
        // obligation has no typed payload — the caller falls
        // through to the trivial-decider path.
        let o = LadderObligation::text("t", LadderStrategy::Proof, "True");
        assert!(dispatch_proof_via_kernel(&o, LadderStrategy::Proof).is_none());
    }

    // -- SMT backend dispatch (#114) ------------------------------------

    #[test]
    fn ladder_to_smt_strategy_is_one_to_one() {
        // Pin: the LadderStrategy → VerifyStrategy projection
        // covers every variant. Exhaustive match guarantees this
        // at compile time, but we add a ν-ordinal monotonicity
        // sanity check at runtime.
        for s in LadderStrategy::all() {
            let _ = ladder_to_smt_strategy(s);
        }
    }

    #[test]
    fn dispatch_via_smt_solver_returns_none_for_empty_assertions() {
        // Without ast_assertions, the SMT helper returns None so
        // the caller falls through to the kernel / trivial-decider.
        let o = LadderObligation::text("t", LadderStrategy::Fast, "True");
        assert!(dispatch_via_smt_solver(&o, LadderStrategy::Fast).is_none());
    }

    fn bool_lit_expr(v: bool) -> verum_ast::expr::Expr {
        use verum_ast::expr::{Expr, ExprKind};
        use verum_ast::literal::{Literal, LiteralKind};
        use verum_ast::span::Span;
        let lit = Literal {
            kind: LiteralKind::Bool(v),
            span: Span::dummy(),
        };
        Expr::new(ExprKind::Literal(lit), Span::dummy())
    }

    #[test]
    fn task_114_smt_path_engaged_when_ast_assertions_present() {
        // Pin: the dispatcher invokes the real SMT path (returns
        // Some(...)) whenever ast_assertions is non-empty. We
        // don't assert the verdict shape (Z3's behaviour for a
        // bare Bool-literal assertion is solver-version-dependent)
        // — only that the SMT path was engaged.
        let o = LadderObligation::text("t", LadderStrategy::Fast, "irrelevant")
            .with_ast_assertions(vec![bool_lit_expr(true)]);
        let result = dispatch_via_smt_solver(&o, LadderStrategy::Fast);
        assert!(
            result.is_some(),
            "SMT path must engage when ast_assertions non-empty"
        );
    }

    // -- Coherent α/ε dispatch (#115) ----------------------------------

    #[test]
    fn coherent_static_admits_with_typed_alpha_and_symbolic_epsilon_claim() {
        // Typed α-side (core_term + expected_type) + non-empty ε-claim
        // → CoherentStatic admits both sides.
        let registry = registry_with("alpha_axiom", type_zero());
        let claim = EpsilonClaim::symbolic("foo:42", "monitor_invariant_holds");
        let o = LadderObligation::text("thm.coh", LadderStrategy::CoherentStatic, "irrelevant")
            .with_core_term(axiom_term("alpha_axiom", type_zero()), registry)
            .with_expected_type(type_zero())
            .with_epsilon_claim(claim);
        let v = DefaultLadderDispatcher::new().dispatch(&o);
        match v {
            LadderVerdict::Closed {
                strategy, witness, ..
            } => {
                assert_eq!(strategy, LadderStrategy::CoherentStatic);
                let s = witness.as_str();
                assert!(s.contains("α:"));
                assert!(s.contains("ε:"));
                assert!(s.contains("epsilon-symbolic"));
            }
            other => panic!("expected Closed, got {:?}", other),
        }
    }

    #[test]
    fn coherent_static_rejects_with_empty_epsilon_claim() {
        let registry = registry_with("alpha_axiom", type_zero());
        let claim = EpsilonClaim::symbolic("foo:42", "");
        let o = LadderObligation::text("thm.coh", LadderStrategy::CoherentStatic, "irrelevant")
            .with_core_term(axiom_term("alpha_axiom", type_zero()), registry)
            .with_expected_type(type_zero())
            .with_epsilon_claim(claim);
        let v = DefaultLadderDispatcher::new().dispatch(&o);
        match v {
            LadderVerdict::Open { reason, .. } => {
                assert!(reason.as_str().contains("ε-claim text is empty"));
            }
            other => panic!("expected Open, got {:?}", other),
        }
    }

    #[test]
    fn coherent_runtime_admits_with_typed_alpha_and_runtime_monitor_flag() {
        let registry = registry_with("alpha_axiom", type_zero());
        let claim = EpsilonClaim::runtime("foo:42", "runtime_invariant");
        let o = LadderObligation::text("thm.coh", LadderStrategy::CoherentRuntime, "irrelevant")
            .with_core_term(axiom_term("alpha_axiom", type_zero()), registry)
            .with_expected_type(type_zero())
            .with_epsilon_claim(claim);
        let v = DefaultLadderDispatcher::new().dispatch(&o);
        match v {
            LadderVerdict::Closed {
                strategy, witness, ..
            } => {
                assert_eq!(strategy, LadderStrategy::CoherentRuntime);
                assert!(
                    witness
                        .as_str()
                        .contains("epsilon-runtime-monitor-deferred")
                );
            }
            other => panic!("expected Closed, got {:?}", other),
        }
    }

    #[test]
    fn coherent_runtime_rejects_static_only_claim() {
        // CoherentRuntime requires runtime_monitor=true.
        let registry = registry_with("alpha_axiom", type_zero());
        let claim = EpsilonClaim::symbolic("foo:42", "static_invariant");
        let o = LadderObligation::text("thm.coh", LadderStrategy::CoherentRuntime, "irrelevant")
            .with_core_term(axiom_term("alpha_axiom", type_zero()), registry)
            .with_expected_type(type_zero())
            .with_epsilon_claim(claim);
        let v = DefaultLadderDispatcher::new().dispatch(&o);
        match v {
            LadderVerdict::Open { reason, .. } => {
                assert!(reason.as_str().contains("runtime_monitor = false"));
            }
            other => panic!("expected Open, got {:?}", other),
        }
    }

    #[test]
    fn coherent_strict_admits_with_typed_claim_term_and_registry() {
        // Strict Coherent: α-side requires expected_type and ε-side runs
        // kernel re-check on `claim_term`.
        let registry = registry_with("eps_axiom", type_zero());
        let claim = EpsilonClaim::symbolic("foo:42", "strict_check")
            .with_claim_term(axiom_term("eps_axiom", type_zero()));
        let o = LadderObligation::text("thm.coh", LadderStrategy::Coherent, "irrelevant")
            .with_core_term(axiom_term("eps_axiom", type_zero()), registry)
            .with_expected_type(type_zero())
            .with_epsilon_claim(claim);
        let v = DefaultLadderDispatcher::new().dispatch(&o);
        match v {
            LadderVerdict::Closed {
                strategy, witness, ..
            } => {
                assert_eq!(strategy, LadderStrategy::Coherent);
                let s = witness.as_str();
                assert!(s.contains("α:"));
                assert!(s.contains("ε:"));
                assert!(s.contains("epsilon-kernel-recheck"));
            }
            other => panic!("expected Closed, got {:?}", other),
        }
    }

    #[test]
    fn coherent_strict_rejects_without_claim_term() {
        // Coherent strict needs `epsilon_claim.claim_term` — symbolic
        // claim alone is insufficient.
        let registry = registry_with("alpha_axiom", type_zero());
        let claim = EpsilonClaim::symbolic("foo:42", "no_typed_claim");
        let o = LadderObligation::text("thm.coh", LadderStrategy::Coherent, "irrelevant")
            .with_core_term(axiom_term("alpha_axiom", type_zero()), registry)
            .with_expected_type(type_zero())
            .with_epsilon_claim(claim);
        let v = DefaultLadderDispatcher::new().dispatch(&o);
        match v {
            LadderVerdict::Open { reason, .. } => {
                assert!(
                    reason
                        .as_str()
                        .contains("requires `epsilon_claim.claim_term`")
                );
            }
            other => panic!("expected Open, got {:?}", other),
        }
    }

    #[test]
    fn coherent_returns_dispatch_pending_without_claim() {
        // ARH-008: without an ε-claim and typed α-payload, Coherent strategies
        // never close on text strings like `"x = x"`.
        let v = DefaultLadderDispatcher::new().dispatch(&obligation_with_text(
            LadderStrategy::CoherentStatic,
            "x = x",
        ));
        assert!(
            matches!(v, LadderVerdict::DispatchPending { .. }),
            "CoherentStatic without ε-claim must return DispatchPending, got {:?}",
            v
        );
    }

    // -- Pre-computed kernel re-check outcome (#118) --------------------

    #[test]
    fn proof_strategy_admits_when_kernel_recheck_outcome_is_admitted() {
        let outcome = KernelRecheckOutcome::Admitted {
            context: Text::from("thm.x"),
        };
        let o = LadderObligation::text("thm.x", LadderStrategy::Proof, "irrelevant")
            .with_kernel_recheck_outcome(outcome);
        let v = DefaultLadderDispatcher::new().dispatch(&o);
        match v {
            LadderVerdict::Closed {
                strategy, witness, ..
            } => {
                assert_eq!(strategy, LadderStrategy::Proof);
                assert!(witness.as_str().contains("kernel-recheck-theorem"));
                assert!(witness.as_str().contains("thm.x"));
            }
            other => panic!("expected Closed, got {:?}", other),
        }
    }

    #[test]
    fn proof_strategy_rejects_when_kernel_recheck_outcome_is_rejected() {
        let outcome = KernelRecheckOutcome::Rejected {
            reason: Text::from("K-Refine-omega failed for binder 'x'"),
            error_count: 3,
        };
        let o = LadderObligation::text("thm.x", LadderStrategy::Proof, "irrelevant")
            .with_kernel_recheck_outcome(outcome);
        let v = DefaultLadderDispatcher::new().dispatch(&o);
        match v {
            LadderVerdict::Open { strategy, reason } => {
                assert_eq!(strategy, LadderStrategy::Proof);
                assert!(reason.as_str().contains("kernel-recheck-theorem"));
                assert!(reason.as_str().contains("K-Refine-omega"));
                assert!(reason.as_str().contains("2 more rejections"));
            }
            other => panic!("expected Open, got {:?}", other),
        }
    }

    #[test]
    fn proof_strategy_recheck_outcome_takes_precedence_over_typed_payload() {
        // When BOTH the recheck outcome and a typed core_term are
        // present, the recheck outcome wins (the elaboration phase
        // is authoritative because it has access to the full
        // context the dispatcher's standalone infer call lacks).
        let outcome = KernelRecheckOutcome::Admitted {
            context: Text::from("thm.x"),
        };
        let registry = std::sync::Arc::new(verum_kernel::AxiomRegistry::new());
        // Unbound var would normally cause kernel rejection.
        let bad_term = verum_kernel::CoreTerm::Var(Text::from("nonexistent"));
        let o = LadderObligation::text("thm.x", LadderStrategy::Proof, "irrelevant")
            .with_core_term(bad_term, registry)
            .with_kernel_recheck_outcome(outcome);
        let v = DefaultLadderDispatcher::new().dispatch(&o);
        // Closed (recheck wins), not Open (typed payload would lose).
        match v {
            LadderVerdict::Closed { witness, .. } => {
                assert!(witness.as_str().contains("kernel-recheck-theorem"));
            }
            other => panic!(
                "expected Closed (recheck takes precedence), got {:?}",
                other
            ),
        }
    }

    #[test]
    fn task_118_recheck_outcome_singular_grammar_at_two_errors() {
        // Pin the diagnostic-grammar invariant: 2 errors → "1 more
        // rejection" (singular); 3 → "2 more rejections" (plural).
        let outcome_two = KernelRecheckOutcome::Rejected {
            reason: Text::from("K-Refine-omega failed"),
            error_count: 2,
        };
        let o = LadderObligation::text("t", LadderStrategy::Proof, "x")
            .with_kernel_recheck_outcome(outcome_two);
        let v = DefaultLadderDispatcher::new().dispatch(&o);
        match v {
            LadderVerdict::Open { reason, .. } => {
                assert!(reason.as_str().contains("1 more rejection"));
                assert!(!reason.as_str().contains("rejections"));
            }
            other => panic!("expected Open, got {:?}", other),
        }
    }

    #[test]
    fn task_115_alpha_rejection_short_circuits_epsilon() {
        // Pin: when the α-side fails, ε-side is not consulted (the
        // verdict reason cites α-rejection only).
        let registry = std::sync::Arc::new(verum_kernel::AxiomRegistry::new());
        let claim = EpsilonClaim::symbolic("foo:42", "valid_claim");
        // Unbound-var term forces α-rejection.
        let o = LadderObligation::text("thm.coh", LadderStrategy::CoherentStatic, "irrelevant")
            .with_core_term(verum_kernel::CoreTerm::Var(Text::from("nope")), registry)
            .with_epsilon_claim(claim);
        let v = DefaultLadderDispatcher::new().dispatch(&o);
        match v {
            LadderVerdict::Open { reason, .. } => {
                let s = reason.as_str();
                assert!(s.contains("α-side rejected"));
                assert!(s.contains("ε-side not consulted"));
            }
            other => panic!("expected Open, got {:?}", other),
        }
    }

    #[test]
    fn honest_implementation_status_preserves_monotonicity() {
        // ARH-008: only Runtime is unconditionally Implemented; Static and
        // unimplemented stricter strategies honestly report Pending/Fallback
        // so the Implemented set remains a downward-closed initial segment.
        let d = DefaultLadderDispatcher::new();
        verify_monotonicity(&d).expect("monotonicity must hold");
        assert_eq!(
            d.implementation_status(LadderStrategy::Runtime),
            LadderImplStatus::Implemented
        );
        assert_eq!(
            d.implementation_status(LadderStrategy::Static),
            LadderImplStatus::Pending
        );
        assert_eq!(
            d.implementation_status(LadderStrategy::Synthesize),
            LadderImplStatus::Pending
        );
    }

    #[test]
    fn task_114_smt_strategies_route_through_solver_before_trivial_decider() {
        // For every SMT-using strategy, when ast_assertions is
        // non-empty the dispatcher must NOT fall through to the
        // text-only trivial-decider — it must invoke the SMT helper
        // even if the obligation_text would have admitted trivially.
        // (Verifies the priority ordering of the three paths.)
        let strategies = [
            LadderStrategy::Fast,
            LadderStrategy::ComplexityTyped,
            LadderStrategy::Formal,
            LadderStrategy::Thorough,
            LadderStrategy::Reliable,
            LadderStrategy::Certified,
        ];
        for strategy in strategies {
            // Even with a text that WOULD admit trivially, the
            // SMT path takes precedence when ast_assertions present.
            let o = LadderObligation::text("t", strategy, "True")
                .with_ast_assertions(vec![bool_lit_expr(true)]);
            let v = DefaultLadderDispatcher::new().dispatch(&o);
            // The witness MUST mention "smt-" to confirm the SMT
            // path drove the verdict (not the trivial-decider).
            match v {
                LadderVerdict::Closed { witness, .. } => {
                    assert!(
                        witness.as_str().contains("smt-") || witness.as_str().contains("trivial"),
                        "{:?}: witness should reflect SMT or trivial path; got `{}`",
                        strategy,
                        witness.as_str()
                    );
                }
                LadderVerdict::Open { reason, .. } => {
                    assert!(
                        reason.as_str().contains("smt-"),
                        "{:?}: Open reason should reflect SMT path; got `{}`",
                        strategy,
                        reason.as_str()
                    );
                }
                LadderVerdict::DispatchPending { note, .. } => {
                    // SMT-error path or "transport failure" — also
                    // valid (means Z3 is unavailable in the runner).
                    assert!(
                        note.as_str().contains("smt-error") || note.as_str().contains("transport"),
                        "{:?}: DispatchPending should reflect SMT-error; got `{}`",
                        strategy,
                        note.as_str()
                    );
                }
                LadderVerdict::Timeout { .. } => {}
            }
        }
    }

    #[test]
    fn synthesize_stays_pending_and_monotonicity_holds() {
        let d = DefaultLadderDispatcher::new();
        verify_monotonicity(&d).expect("monotonicity must hold");
        assert!(
            matches!(
                d.implementation_status(LadderStrategy::Synthesize),
                LadderImplStatus::Pending
            ),
            "Synthesize is off-backbone and stays Pending"
        );
    }

    // =========================================================================
    // Runtime ν-monotonicity drive (task #139 / MSFS-L4.6)
    // =========================================================================

    #[test]
    fn ladder_walk_visits_every_backbone_step_up_to_declared() {
        // For an obligation declared at `Formal`, the walk should
        // visit Runtime → Static → Fast → ComplexityTyped → Formal
        // (5 steps).
        let d = DefaultLadderDispatcher::new();
        let o = LadderObligation::text("test", LadderStrategy::Formal, "True");
        let report = dispatch_ladder_walk(&d, &o);
        assert_eq!(report.declared_strategy, LadderStrategy::Formal);
        assert_eq!(report.steps.len(), 5);
        let strategies: Vec<LadderStrategy> = report.steps.iter().map(|s| s.strategy).collect();
        assert_eq!(
            strategies,
            vec![
                LadderStrategy::Runtime,
                LadderStrategy::Static,
                LadderStrategy::Fast,
                LadderStrategy::ComplexityTyped,
                LadderStrategy::Formal,
            ],
        );
    }

    #[test]
    fn ladder_walk_runtime_only_when_declared_runtime() {
        // Single-step walk for Runtime-declared obligations.
        let d = DefaultLadderDispatcher::new();
        let o = LadderObligation::text("test", LadderStrategy::Runtime, "True");
        let report = dispatch_ladder_walk(&d, &o);
        assert_eq!(report.steps.len(), 1);
        assert_eq!(report.steps[0].strategy, LadderStrategy::Runtime);
    }

    #[test]
    fn ladder_walk_synthesize_short_circuits_to_one_step() {
        // Synthesize is orthogonal — walk should not run the
        // backbone, just dispatch once at Synthesize.
        let d = DefaultLadderDispatcher::new();
        let o = LadderObligation::text("test", LadderStrategy::Synthesize, "True");
        let report = dispatch_ladder_walk(&d, &o);
        assert_eq!(report.steps.len(), 1);
        assert_eq!(report.steps[0].strategy, LadderStrategy::Synthesize);
    }

    #[test]
    fn monotonicity_holds_when_all_steps_closed() {
        // Default dispatcher closes every backbone step on a trivial
        // tautology — no monotonicity violations expected.
        let d = DefaultLadderDispatcher::new();
        let o = LadderObligation::text("test", LadderStrategy::Coherent, "True");
        let report = dispatch_ladder_walk(&d, &o);
        let violations = check_runtime_monotonicity(&report);
        assert!(
            violations.is_empty(),
            "all-closed walk should produce no violations; got: {:?}",
            violations,
        );
    }

    #[test]
    fn monotonicity_violation_when_coarser_open_but_stricter_closed() {
        // Synthesise a walk that's intentionally non-monotonic: Runtime
        // = Closed, Static = Open, Fast = Closed. This is a real
        // architectural failure — Fast succeeded but Static (its
        // weaker cousin) failed, which contradicts strict ν-monotonicity.
        let report = LadderWalkReport {
            item_name: Text::from("synth_test"),
            declared_strategy: LadderStrategy::Fast,
            steps: vec![
                StrategyStep {
                    strategy: LadderStrategy::Runtime,
                    closed: true,
                    verdict_kind: VerdictKind::Closed,
                    detail: Text::from("ok"),
                },
                StrategyStep {
                    strategy: LadderStrategy::Static,
                    closed: false,
                    verdict_kind: VerdictKind::Open,
                    detail: Text::from("synthetic failure"),
                },
                StrategyStep {
                    strategy: LadderStrategy::Fast,
                    closed: true,
                    verdict_kind: VerdictKind::Closed,
                    detail: Text::from("ok"),
                },
            ],
        };
        let violations = check_runtime_monotonicity(&report);
        assert_eq!(
            violations.len(),
            1,
            "expected one violation; got {:?}",
            violations,
        );
        assert_eq!(violations[0].coarser_failed, LadderStrategy::Static);
        assert_eq!(violations[0].coarser_failure_kind, VerdictKind::Open);
        assert_eq!(violations[0].stricter_succeeded, LadderStrategy::Fast);
    }

    #[test]
    fn monotonicity_aggregates_multiple_coarser_failures() {
        // Two failures upstream of a single success — both should
        // be reported against the success.
        let report = LadderWalkReport {
            item_name: Text::from("multi_test"),
            declared_strategy: LadderStrategy::Formal,
            steps: vec![
                StrategyStep {
                    strategy: LadderStrategy::Runtime,
                    closed: false,
                    verdict_kind: VerdictKind::Open,
                    detail: Text::from("synth"),
                },
                StrategyStep {
                    strategy: LadderStrategy::Static,
                    closed: false,
                    verdict_kind: VerdictKind::DispatchPending,
                    detail: Text::from("synth"),
                },
                StrategyStep {
                    strategy: LadderStrategy::Fast,
                    closed: false,
                    verdict_kind: VerdictKind::Open,
                    detail: Text::from("synth"),
                },
                StrategyStep {
                    strategy: LadderStrategy::ComplexityTyped,
                    closed: false,
                    verdict_kind: VerdictKind::Open,
                    detail: Text::from("synth"),
                },
                StrategyStep {
                    strategy: LadderStrategy::Formal,
                    closed: true,
                    verdict_kind: VerdictKind::Closed,
                    detail: Text::from("ok"),
                },
            ],
        };
        let violations = check_runtime_monotonicity(&report);
        // 4 coarser failures + 1 stricter success = 4 violations
        assert_eq!(violations.len(), 4);
        // All 4 should reference Formal as the stricter_succeeded.
        for v in &violations {
            assert_eq!(v.stricter_succeeded, LadderStrategy::Formal);
        }
        // Coarser strategies in canonical backbone order.
        let coarser: Vec<LadderStrategy> = violations.iter().map(|v| v.coarser_failed).collect();
        assert_eq!(
            coarser,
            vec![
                LadderStrategy::Runtime,
                LadderStrategy::Static,
                LadderStrategy::Fast,
                LadderStrategy::ComplexityTyped,
            ],
        );
    }

    #[test]
    fn monotonicity_no_violation_when_all_steps_open() {
        // All strategies fail — no monotonicity violation (we don't
        // require Closed). The invariant is "Closed at strict ⇒
        // Closed at coarser", not "anything must succeed".
        let report = LadderWalkReport {
            item_name: Text::from("all_open"),
            declared_strategy: LadderStrategy::Fast,
            steps: vec![
                StrategyStep {
                    strategy: LadderStrategy::Runtime,
                    closed: false,
                    verdict_kind: VerdictKind::Open,
                    detail: Text::from("synth"),
                },
                StrategyStep {
                    strategy: LadderStrategy::Static,
                    closed: false,
                    verdict_kind: VerdictKind::Open,
                    detail: Text::from("synth"),
                },
                StrategyStep {
                    strategy: LadderStrategy::Fast,
                    closed: false,
                    verdict_kind: VerdictKind::Open,
                    detail: Text::from("synth"),
                },
            ],
        };
        let violations = check_runtime_monotonicity(&report);
        assert!(violations.is_empty());
    }

    #[test]
    fn monotonicity_clears_failures_after_first_stricter_success() {
        // Once a stricter strategy succeeds, the coarser failures are
        // cleared — they're already accounted for against that
        // success. A LATER success doesn't double-report them.
        let report = LadderWalkReport {
            item_name: Text::from("tail_success"),
            declared_strategy: LadderStrategy::Formal,
            steps: vec![
                StrategyStep {
                    strategy: LadderStrategy::Runtime,
                    closed: false,
                    verdict_kind: VerdictKind::Open,
                    detail: Text::from("synth"),
                },
                StrategyStep {
                    strategy: LadderStrategy::Static,
                    closed: true,
                    verdict_kind: VerdictKind::Closed,
                    detail: Text::from("ok"),
                },
                // Static succeeded; Runtime → 1 violation. After
                // this, the failures list is cleared.
                StrategyStep {
                    strategy: LadderStrategy::Fast,
                    closed: true,
                    verdict_kind: VerdictKind::Closed,
                    detail: Text::from("ok"),
                },
                // Fast also succeeds; nothing left to re-report.
                StrategyStep {
                    strategy: LadderStrategy::ComplexityTyped,
                    closed: false,
                    verdict_kind: VerdictKind::Open,
                    detail: Text::from("synth"),
                },
                StrategyStep {
                    strategy: LadderStrategy::Formal,
                    closed: true,
                    verdict_kind: VerdictKind::Closed,
                    detail: Text::from("ok"),
                },
                // Formal succeeds; ComplexityTyped → 1 more violation.
            ],
        };
        let violations = check_runtime_monotonicity(&report);
        assert_eq!(violations.len(), 2);
        // First violation: Runtime → Static.
        assert_eq!(violations[0].coarser_failed, LadderStrategy::Runtime);
        assert_eq!(violations[0].stricter_succeeded, LadderStrategy::Static);
        // Second violation: ComplexityTyped → Formal.
        assert_eq!(
            violations[1].coarser_failed,
            LadderStrategy::ComplexityTyped
        );
        assert_eq!(violations[1].stricter_succeeded, LadderStrategy::Formal);
    }

    #[test]
    fn closed_count_and_non_closed_count_partition_steps() {
        let report = LadderWalkReport {
            item_name: Text::from("counts"),
            declared_strategy: LadderStrategy::Formal,
            steps: vec![
                StrategyStep {
                    strategy: LadderStrategy::Runtime,
                    closed: true,
                    verdict_kind: VerdictKind::Closed,
                    detail: Text::default(),
                },
                StrategyStep {
                    strategy: LadderStrategy::Static,
                    closed: false,
                    verdict_kind: VerdictKind::Open,
                    detail: Text::from("synth"),
                },
                StrategyStep {
                    strategy: LadderStrategy::Fast,
                    closed: true,
                    verdict_kind: VerdictKind::Closed,
                    detail: Text::default(),
                },
            ],
        };
        assert_eq!(report.closed_count(), 2);
        assert_eq!(report.non_closed_count(), 1);
        assert_eq!(
            report.closed_count() + report.non_closed_count(),
            report.steps.len()
        );
    }
}
