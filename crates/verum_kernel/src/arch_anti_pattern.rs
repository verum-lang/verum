//! ATS-V anti-pattern catalog — kernel-side refinement predicates.
//!
//! ## Architectural role
//!
//! Each canonical anti-pattern in the ATS-V catalog has:
//!
//! * Stable RFC error code `ATS-V-AP-NNN` (machine-readable).
//! * Refinement predicate over [`crate::arch::Shape`] (algorithmic
//! check).
//! * Structured diagnostic JSON shape (dual-audience: human
//! `human_message` + agent `auto_fix_diff`).
//! * Docs URL (`https://verum.lang/docs/ats-v/ap-NNN`).
//!
//! This module ships the full canonical 32-pattern roster:
//! AP-001..010 capability/composition core, AP-011..026 boundary/
//! lifecycle/capability ontology extensions, AP-027..032 MTAC
//! modal-temporal arms.
//!
//! ## Discharge route
//!
//! Each anti-pattern is checked by a `check_*` function returning
//! `Option<AntiPatternViolation>`. `None` means the predicate
//! holds (no violation); `Some(v)` carries the structured diagnostic.
//!
//! [`check_all_anti_patterns`] walks every check_* function over
//! a given Shape and returns all violations — used by the
//! ATS-V phase + audit gate.
//!
//! ## Stable error code reservation
//!
//! Codes ATS-V-AP-001..032 are RESERVED for the patterns below.
//! Adding new patterns appends to the catalog (ATS-V-AP-033+).
//! Removing a pattern requires a deprecation cycle ≥ 2 minor
//! versions — codes never get re-used.

use crate::arch::{BoundaryInvariant, Capability, Foundation, Lifecycle, ResourceTag, Shape, Tier};

// =============================================================================
// AntiPatternCode — stable RFC code
// =============================================================================

/// Stable RFC error code `ATS-V-AP-NNN`. Pattern-matchable by
/// agents; documented in spec + on docs site.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AntiPatternCode {
    // ----- (AP-001..010) — capability/composition core -----
    /// `ATS-V-AP-001` — capability escalation across a boundary.
    CapabilityEscalation,
    /// `ATS-V-AP-002` — capability leaks past its declared scope.
    CapabilityLeak,
    /// `ATS-V-AP-003` — composes-with graph contains a dependency cycle.
    DependencyCycle,
    /// `ATS-V-AP-004` — module mixes execution tiers without a bridge.
    TierMixing,
    /// `ATS-V-AP-005` — composing modules with incompatible foundations.
    FoundationDrift,
    /// `ATS-V-AP-006` — register-machine state mixes incompatible domains.
    RegisterMixing,
    /// `ATS-V-AP-007` — operation straddles a transactional boundary.
    TxStraddling,
    /// `ATS-V-AP-008` — single resource accessed across boundary lines.
    ResourceStraddling,
    /// `ATS-V-AP-009` — citation regresses to a less-mature lifecycle stage.
    LifecycleRegression,
    /// `ATS-V-AP-010` — CVE-closure triple is missing axes in strict mode.
    CveIncomplete,

    // ----- base (AP-011..026) — boundary / lifecycle / capability ontology -----
    /// `ATS-V-AP-011` — stratum = `LAbs` (AFN-T α violation).
    AbsoluteBoundaryAttempt,
    /// `ATS-V-AP-012` — declared boundary invariant is not preserved.
    InvariantViolation,
    /// `ATS-V-AP-013` — message type declared without a wire encoding.
    DanglingMessageType,
    /// `ATS-V-AP-014` — `Network` boundary without `AuthenticatedFirst`.
    UnauthenticatedCrossing,
    /// `ATS-V-AP-015` — DST test depends on non-deterministic primitives.
    DeterministicViolation,
    /// `ATS-V-AP-016` — `Linear` capability used twice (duplication).
    CapabilityDuplication,
    /// `ATS-V-AP-017` — `Relevant` capability declared but never used.
    OrphanCapability,
    /// `ATS-V-AP-018` — composition capability missing from `composes_with`.
    MissingHandoff,
    /// `ATS-V-AP-019` — strong foundation downgraded without a bridge.
    FoundationDowngrade,
    /// `ATS-V-AP-020` — `TimeBound` capability outlives its declared TTL.
    TimeBoundLeakage,
    /// `ATS-V-AP-021` — `Persist` capability declared for a non-durable op.
    PersistenceMismatch,
    /// `ATS-V-AP-022` — multi-hop privilege escalation chain.
    CapabilityLaundering,
    /// `ATS-V-AP-023` — declared foundation does not match cited axioms.
    FoundationForgery,
    /// `ATS-V-AP-024` — transitive lifecycle regression chain.
    TransitiveLifecycleRegression,
    /// `ATS-V-AP-025` — declared shape diverges from inferred shape.
    DeclarationDrift,
    /// `ATS-V-AP-026` — code body uses constructs from a foreign foundation.
    FoundationContentMismatch,

    // ----- MTAC (AP-027..032) — modal-temporal-architectural calculus -----
    /// `ATS-V-AP-027` — invariant fails to hold across time-points.
    TemporalInconsistency,
    /// `ATS-V-AP-028` — verdict is fragile under counterfactual decision swap.
    CounterfactualBrittleness,
    /// `ATS-V-AP-029` — refactoring claimed without its inverse adjoint.
    MissedAdjoint,
    /// `ATS-V-AP-030` — universal-property uniqueness claim is violated.
    UniversalPropertyViolation,
    /// `ATS-V-AP-031` — evolution path passes through an unsatisfiable trigger.
    PhantomEvolution,
    /// `ATS-V-AP-032` — refactor changes the observer-functor (Yoneda inequivalent).
    YonedaInequivalentRefactor,

    // ----- CVE articulation-hygiene band (AP-033..039) — operationalises
    //       cve-architecture spec §1.5, §2.3.0, §3.5, §4.5, §14.6, §16 -----
    /// `ATS-V-AP-033` — citing a `[✗]` Retracted artefact (spec §3.5).
    RetractedCitationUse,
    /// `ATS-V-AP-034` — `[H]` Hypothesis without `@plan(...)` (spec §3.5).
    HypothesisWithoutMaturationPlan,
    /// `ATS-V-AP-035` — `[I]` Interpretation in mature/strict corpus (spec §3.4).
    InterpretationInMatureCorpus,
    /// `ATS-V-AP-036` — observer role mismatches assertion register (spec §6.7 L6).
    ObserverImpersonation,
    /// `ATS-V-AP-037` — strict-mode audit against Shape without declared
    /// `Purpose` — boundless audit (spec §14.6).
    BoundlessAudit,
    /// `ATS-V-AP-038` — strict-mode `[T]` cog without declared
    /// `CognitiveSubstrate` (spec §1.5 self-disclosure).
    ImplicitSubstrate,
    /// `ATS-V-AP-039` — formal claim outside CHL anchoring without
    /// declared `FormalAnchoring` tradition (spec §4.5).
    AnchoringOverextension,
    /// `ATS-V-AP-040` — self-referential `Shape` pattern without
    /// declared `SelfReferenceWitness` (spec §16 articulation
    /// hygiene: «никогда «само-X», всегда «оператор + неподвижная
    /// точка»).  Closes CVE-architecture open invariant R4.
    SelfReferenceWithoutOperator,

    // ----- Proof-honesty & anti-reward-hacking band (AP-041..046) -----
    /// `ATS-V-AP-041` — vacuous contract or tautological specification
    /// (`ensures true`, `x == x`, `requires == ensures`, `requires false`).
    VacuousContract,
    /// `ATS-V-AP-042` — silent `admit`/`sorry` leak that closes a proof goal
    /// without recording proof incompleteness.
    SilentAdmitLeak,
    /// `ATS-V-AP-043` — bare `bool` witness field masquerading as a formal
    /// proof or universal-property certificate.
    BareBoolWitnessField,
    /// `ATS-V-AP-044` — specification or verification gate lacks a
    /// non-vacuity witness demonstrating satisfiability.
    MissingNonVacuityWitness,
    /// `ATS-V-AP-045` — uncertified builtin, intrinsic, or axiom relied upon
    /// as proof authority without kernel verification.
    UncertifiedBuiltinOrAxiom,
    /// `ATS-V-AP-046` — verification claim or test suite lacks a semantic
    /// negative control proving falsifiability.
    MissingNegativeControl,
}

/// Roadmap band an anti-pattern belongs to. Determines the
/// `season()` cohort for version-compat tracking (per spec §29.5)
/// AND the `is_mtac()` / `is_cve_ah()` / `is_proof_honesty()` band-membership
/// predicates — there is no longer a separate per-pattern table for any band.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AntiPatternBand {
    /// AP-001..010 — capability/composition core (season 1).
    Core,
    /// AP-011..026 — boundary / lifecycle / capability ontology (season 2).
    Base,
    /// AP-027..032 — modal-temporal-architectural calculus (season 2).
    Mtac,
    /// AP-033..040 — CVE articulation-hygiene band (season 3).
    /// Operationalises cve-architecture spec §1.5, §2.3.0, §3.5,
    /// §4.5, §14.6, §16.
    CveAh,
    /// AP-041..046 — proof-honesty & anti-reward-hacking band (season 4).
    /// Operationalises vacuous-contract, admit-tracking, bare-bool-witness,
    /// non-vacuity, certified-authority, and negative-control invariants.
    ProofHonesty,
}

impl AntiPatternBand {
    /// Roadmap season this band landed in. Stable for version-compat
    /// tracking per spec §29.5.
    pub fn season(self) -> u8 {
        match self {
            AntiPatternBand::Core => 1,
            AntiPatternBand::Base | AntiPatternBand::Mtac => 2,
            AntiPatternBand::CveAh => 3,
            AntiPatternBand::ProofHonesty => 4,
        }
    }
}

/// Canonical metadata for a single [`AntiPatternCode`].
///
/// Pre-this-struct, [`AntiPatternCode`] carried five separate data
/// methods (`code` / `name` / `docs_url` / `season` / `is_*` band
/// predicates) plus a `full_list` array, each with its own 40-arm
/// match. Adding a new pattern meant touching seven places, with
/// the per-pattern ordinal encoded twice (in `code()` as the
/// `"ATS-V-AP-NNN"` suffix and in `docs_url()`'s integer-mapping
/// match). The metadata is now anchored on this struct, with the
/// legacy methods reduced to trivial projections — the per-pattern
/// data lives in one match arm in [`AntiPatternCode::meta`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct AntiPatternCodeMeta {
    /// Stable RFC error code, e.g. `"ATS-V-AP-001"`. Computed
    /// internally from the ordinal so the format is enforced
    /// structurally rather than hand-maintained.
    pub code: &'static str,
    /// Canonical short name matching the enum-variant identifier,
    /// e.g. `"CapabilityEscalation"`.
    pub name: &'static str,
    /// Ordinal 1..=46 — the `NNN` in `ATS-V-AP-NNN`.
    pub ordinal: u8,
    /// Roadmap band the pattern belongs to. Drives the `season()`,
    /// `is_mtac()`, and `is_cve_ah()` accessors.
    pub band: AntiPatternBand,
}

impl AntiPatternCode {
    /// Per-pattern metadata: stable code, canonical name, ordinal,
    /// band. **Single source of truth** — every other accessor
    /// (`code()` / `name()` / `docs_url()` / `season()` /
    /// `is_mtac()` / `is_cve_ah()`) is a one-line projection over
    /// this struct, so adding a new pattern requires extending
    /// exactly one match arm here.
    pub fn meta(&self) -> AntiPatternCodeMeta {
        // Helper closure keeps each arm to one line.
        let m = |code: &'static str, name: &'static str, ordinal: u8, band| AntiPatternCodeMeta {
            code,
            name,
            ordinal,
            band,
        };
        use AntiPatternBand::*;
        match self {
            // -- capability/composition core (AP-001..010) --
            AntiPatternCode::CapabilityEscalation => m("ATS-V-AP-001", "CapabilityEscalation", 1, Core),
            AntiPatternCode::CapabilityLeak => m("ATS-V-AP-002", "CapabilityLeak", 2, Core),
            AntiPatternCode::DependencyCycle => m("ATS-V-AP-003", "DependencyCycle", 3, Core),
            AntiPatternCode::TierMixing => m("ATS-V-AP-004", "TierMixing", 4, Core),
            AntiPatternCode::FoundationDrift => m("ATS-V-AP-005", "FoundationDrift", 5, Core),
            AntiPatternCode::RegisterMixing => m("ATS-V-AP-006", "RegisterMixing", 6, Core),
            AntiPatternCode::TxStraddling => m("ATS-V-AP-007", "TxStraddling", 7, Core),
            AntiPatternCode::ResourceStraddling => m("ATS-V-AP-008", "ResourceStraddling", 8, Core),
            AntiPatternCode::LifecycleRegression => m("ATS-V-AP-009", "LifecycleRegression", 9, Core),
            AntiPatternCode::CveIncomplete => m("ATS-V-AP-010", "CveIncomplete", 10, Core),
            // -- base boundary / lifecycle / capability ontology (AP-011..026) --
            AntiPatternCode::AbsoluteBoundaryAttempt => m("ATS-V-AP-011", "AbsoluteBoundaryAttempt", 11, Base),
            AntiPatternCode::InvariantViolation => m("ATS-V-AP-012", "InvariantViolation", 12, Base),
            AntiPatternCode::DanglingMessageType => m("ATS-V-AP-013", "DanglingMessageType", 13, Base),
            AntiPatternCode::UnauthenticatedCrossing => m("ATS-V-AP-014", "UnauthenticatedCrossing", 14, Base),
            AntiPatternCode::DeterministicViolation => m("ATS-V-AP-015", "DeterministicViolation", 15, Base),
            AntiPatternCode::CapabilityDuplication => m("ATS-V-AP-016", "CapabilityDuplication", 16, Base),
            AntiPatternCode::OrphanCapability => m("ATS-V-AP-017", "OrphanCapability", 17, Base),
            AntiPatternCode::MissingHandoff => m("ATS-V-AP-018", "MissingHandoff", 18, Base),
            AntiPatternCode::FoundationDowngrade => m("ATS-V-AP-019", "FoundationDowngrade", 19, Base),
            AntiPatternCode::TimeBoundLeakage => m("ATS-V-AP-020", "TimeBoundLeakage", 20, Base),
            AntiPatternCode::PersistenceMismatch => m("ATS-V-AP-021", "PersistenceMismatch", 21, Base),
            AntiPatternCode::CapabilityLaundering => m("ATS-V-AP-022", "CapabilityLaundering", 22, Base),
            AntiPatternCode::FoundationForgery => m("ATS-V-AP-023", "FoundationForgery", 23, Base),
            AntiPatternCode::TransitiveLifecycleRegression => m("ATS-V-AP-024", "TransitiveLifecycleRegression", 24, Base),
            AntiPatternCode::DeclarationDrift => m("ATS-V-AP-025", "DeclarationDrift", 25, Base),
            AntiPatternCode::FoundationContentMismatch => m("ATS-V-AP-026", "FoundationContentMismatch", 26, Base),
            // -- MTAC modal-temporal (AP-027..032) --
            AntiPatternCode::TemporalInconsistency => m("ATS-V-AP-027", "TemporalInconsistency", 27, Mtac),
            AntiPatternCode::CounterfactualBrittleness => m("ATS-V-AP-028", "CounterfactualBrittleness", 28, Mtac),
            AntiPatternCode::MissedAdjoint => m("ATS-V-AP-029", "MissedAdjoint", 29, Mtac),
            AntiPatternCode::UniversalPropertyViolation => m("ATS-V-AP-030", "UniversalPropertyViolation", 30, Mtac),
            AntiPatternCode::PhantomEvolution => m("ATS-V-AP-031", "PhantomEvolution", 31, Mtac),
            AntiPatternCode::YonedaInequivalentRefactor => m("ATS-V-AP-032", "YonedaInequivalentRefactor", 32, Mtac),
            // -- CVE articulation-hygiene band (AP-033..040) --
            AntiPatternCode::RetractedCitationUse => m("ATS-V-AP-033", "RetractedCitationUse", 33, CveAh),
            AntiPatternCode::HypothesisWithoutMaturationPlan => m("ATS-V-AP-034", "HypothesisWithoutMaturationPlan", 34, CveAh),
            AntiPatternCode::InterpretationInMatureCorpus => m("ATS-V-AP-035", "InterpretationInMatureCorpus", 35, CveAh),
            AntiPatternCode::ObserverImpersonation => m("ATS-V-AP-036", "ObserverImpersonation", 36, CveAh),
            AntiPatternCode::BoundlessAudit => m("ATS-V-AP-037", "BoundlessAudit", 37, CveAh),
            AntiPatternCode::ImplicitSubstrate => m("ATS-V-AP-038", "ImplicitSubstrate", 38, CveAh),
            AntiPatternCode::AnchoringOverextension => m("ATS-V-AP-039", "AnchoringOverextension", 39, CveAh),
            AntiPatternCode::SelfReferenceWithoutOperator => m("ATS-V-AP-040", "SelfReferenceWithoutOperator", 40, CveAh),
            // -- Proof-honesty & anti-reward-hacking band (AP-041..046) --
            AntiPatternCode::VacuousContract => m("ATS-V-AP-041", "VacuousContract", 41, ProofHonesty),
            AntiPatternCode::SilentAdmitLeak => m("ATS-V-AP-042", "SilentAdmitLeak", 42, ProofHonesty),
            AntiPatternCode::BareBoolWitnessField => m("ATS-V-AP-043", "BareBoolWitnessField", 43, ProofHonesty),
            AntiPatternCode::MissingNonVacuityWitness => m("ATS-V-AP-044", "MissingNonVacuityWitness", 44, ProofHonesty),
            AntiPatternCode::UncertifiedBuiltinOrAxiom => m("ATS-V-AP-045", "UncertifiedBuiltinOrAxiom", 45, ProofHonesty),
            AntiPatternCode::MissingNegativeControl => m("ATS-V-AP-046", "MissingNegativeControl", 46, ProofHonesty),
        }
    }

    /// Look up a canonical [`AntiPatternCode`] by its stable RFC code string
    /// (e.g. `"ATS-V-AP-041"`). Returns `None` for unknown codes.
    pub fn from_code(code: &str) -> Option<Self> {
        Self::full_list()
            .into_iter()
            .find(|pattern| pattern.code() == code)
    }

    /// Concise human-readable description of the anti-pattern invariant.
    pub fn description(&self) -> &'static str {
        match self {
            AntiPatternCode::CapabilityEscalation => "Cog uses a capability not declared in its requires constraint",
            AntiPatternCode::CapabilityLeak => "Linear or affine capability escapes its declared scope",
            AntiPatternCode::DependencyCycle => "Architectural composes_with graph contains a dependency cycle",
            AntiPatternCode::TierMixing => "Module mixes incompatible execution tiers without an explicit bridge",
            AntiPatternCode::FoundationDrift => "Composing modules with incompatible logical foundations without a bridge",
            AntiPatternCode::RegisterMixing => "Formal theorem cites a forbidden non-formal register",
            AntiPatternCode::TxStraddling => "Affine transaction crosses an async boundary without scope",
            AntiPatternCode::ResourceStraddling => "Linear resource outlives its owning scope",
            AntiPatternCode::LifecycleRegression => "Artefact cites a strictly less-mature lifecycle stage",
            AntiPatternCode::CveIncomplete => "Strict-mode or theorem artefact is missing CVE-closure axes",
            AntiPatternCode::AbsoluteBoundaryAttempt => "Module claims the forbidden LAbs stratum",
            AntiPatternCode::InvariantViolation => "Declared boundary invariant is not preserved by the body",
            AntiPatternCode::DanglingMessageType => "Cross-boundary message type is not declared in the boundary schema",
            AntiPatternCode::UnauthenticatedCrossing => "Network boundary lacks AuthenticatedFirst invariant",
            AntiPatternCode::DeterministicViolation => "Deterministic test or module depends on non-deterministic primitives",
            AntiPatternCode::CapabilityDuplication => "Linear capability is duplicated or consumed more than once",
            AntiPatternCode::OrphanCapability => "Relevant capability is declared but never used",
            AntiPatternCode::MissingHandoff => "Composition capability is missing from composes_with handoff",
            AntiPatternCode::FoundationDowngrade => "Stronger logical foundation downgraded without an explicit bridge",
            AntiPatternCode::TimeBoundLeakage => "TimeBound capability outlives its declared expiration policy",
            AntiPatternCode::PersistenceMismatch => "Persist capability declared for a non-durable operation",
            AntiPatternCode::CapabilityLaundering => "Multi-hop privilege escalation chain obscures capability provenance",
            AntiPatternCode::FoundationForgery => "Declared foundation disagrees with the cited framework corpus",
            AntiPatternCode::TransitiveLifecycleRegression => "Transitive citation chain reaches a strictly lower lifecycle rank",
            AntiPatternCode::DeclarationDrift => "Declared Shape diverges from body-inferred Shape",
            AntiPatternCode::FoundationContentMismatch => "Body uses constructs from a foreign foundation without a bridge",
            AntiPatternCode::TemporalInconsistency => "Architectural invariant fails to hold across temporal samples",
            AntiPatternCode::CounterfactualBrittleness => "Counterfactual decision pair lacks stability invariants",
            AntiPatternCode::MissedAdjoint => "Refactoring declared without its inverse adjoint counterpart",
            AntiPatternCode::UniversalPropertyViolation => "Universal property claimed without a uniqueness witness",
            AntiPatternCode::PhantomEvolution => "Evolution path carries an unsatisfiable or empty trigger",
            AntiPatternCode::YonedaInequivalentRefactor => "Refactor claimed equivalent but observable by a canonical observer",
            AntiPatternCode::RetractedCitationUse => "Active artefact cites a retracted artefact",
            AntiPatternCode::HypothesisWithoutMaturationPlan => "Hypothesis lacks a @plan maturation schedule",
            AntiPatternCode::InterpretationInMatureCorpus => "Interpretation entry appears inside a strict or mature corpus",
            AntiPatternCode::ObserverImpersonation => "Observer role mismatches the register of its assertion",
            AntiPatternCode::BoundlessAudit => "Strict-mode audit lacks a declared Purpose termination criterion",
            AntiPatternCode::ImplicitSubstrate => "Strict-mode theorem cog omits its CognitiveSubstrate self-disclosure",
            AntiPatternCode::AnchoringOverextension => "Formal claim outside CHL domain omits explicit FormalAnchoring",
            AntiPatternCode::SelfReferenceWithoutOperator => "Self-referential Shape omits an explicit SelfReferenceWitness",
            AntiPatternCode::VacuousContract => "Contract, theorem, or axiom is vacuous, assumption-echoing, or has unsatisfiable premises",
            AntiPatternCode::SilentAdmitLeak => "Proof goal discharged via admit/sorry without recording proof incompleteness",
            AntiPatternCode::BareBoolWitnessField => "Bare boolean witness field used in place of a checked proof term",
            AntiPatternCode::MissingNonVacuityWitness => "Specification or gate lacks a non-vacuity satisfiability witness",
            AntiPatternCode::UncertifiedBuiltinOrAxiom => "Uncertified builtin, intrinsic, or axiom claimed as proof authority",
            AntiPatternCode::MissingNegativeControl => "Verification claim or test suite lacks a semantic negative control",
        }
    }

    /// Stable error code string `ATS-V-AP-NNN`. Thin accessor over
    /// [`Self::meta`].
    #[inline]
    pub fn code(&self) -> &'static str {
        self.meta().code
    }

    /// Canonical short name (matches spec §7 + §26 + §33 catalog).
    /// Thin accessor over [`Self::meta`].
    #[inline]
    pub fn name(&self) -> &'static str {
        self.meta().name
    }

    /// Documentation URL — stable per spec §32.4. Format
    /// `https://verum.lang/docs/ats-v/ap-NNN` where `NNN` is the
    /// ordinal from [`Self::meta`].
    pub fn docs_url(&self) -> String {
        // The band decides the page, the ordinal the anchor — these are
        // the real published routes (docs/architecture-types/
        // anti-patterns/*.md front-matter slugs + `{#ap-NNN}` heading
        // anchors). The old `/docs/ats-v/ap-NNN` spelling named a page
        // that never existed, so every diagnostic ended in a dead link.
        let m = self.meta();
        let page = match m.band {
            AntiPatternBand::Core => "classical",
            AntiPatternBand::Base | AntiPatternBand::CveAh => "articulation",
            AntiPatternBand::Mtac => "mtac",
            AntiPatternBand::ProofHonesty => "proof-honesty",
        };
        format!(
            "https://verum.lang/docs/architecture-types/anti-patterns/{page}#ap-{:03}",
            m.ordinal
        )
    }

    /// Which roadmap section introduced this pattern. Stable for
    /// version-compat tracking (per spec §29.5 versioning policy).
    /// Thin accessor over [`Self::meta`].`band.season()`.
    #[inline]
    pub fn season(&self) -> u8 {
        self.meta().band.season()
    }

    /// True iff the pattern belongs to the CVE-AH band — operationalises
    /// the cve-architecture spec primitives (§§1.5, 2.3.0, 3.5, 4.5,
    /// 14.6, 16). Thin accessor over [`Self::meta`].
    #[inline]
    pub fn is_cve_ah(&self) -> bool {
        matches!(self.meta().band, AntiPatternBand::CveAh)
    }

    /// True iff the pattern is MTAC-specific (modal-temporal,
    /// per spec §20-§23 + §26). Thin accessor over [`Self::meta`].
    #[inline]
    pub fn is_mtac(&self) -> bool {
        matches!(self.meta().band, AntiPatternBand::Mtac)
    }

    /// True iff the pattern belongs to the Season 4 proof-honesty &
    /// anti-reward-hacking band (`AP-041..046`). Thin accessor over [`Self::meta`].
    #[inline]
    pub fn is_proof_honesty(&self) -> bool {
        matches!(self.meta().band, AntiPatternBand::ProofHonesty)
    }

    /// Full canonical list — 46 patterns total, in ascending
    /// ordinal order.
    pub fn full_list() -> [AntiPatternCode; 46] {
        [
            // Core (10)
            AntiPatternCode::CapabilityEscalation,
            AntiPatternCode::CapabilityLeak,
            AntiPatternCode::DependencyCycle,
            AntiPatternCode::TierMixing,
            AntiPatternCode::FoundationDrift,
            AntiPatternCode::RegisterMixing,
            AntiPatternCode::TxStraddling,
            AntiPatternCode::ResourceStraddling,
            AntiPatternCode::LifecycleRegression,
            AntiPatternCode::CveIncomplete,
            // Base (16)
            AntiPatternCode::AbsoluteBoundaryAttempt,
            AntiPatternCode::InvariantViolation,
            AntiPatternCode::DanglingMessageType,
            AntiPatternCode::UnauthenticatedCrossing,
            AntiPatternCode::DeterministicViolation,
            AntiPatternCode::CapabilityDuplication,
            AntiPatternCode::OrphanCapability,
            AntiPatternCode::MissingHandoff,
            AntiPatternCode::FoundationDowngrade,
            AntiPatternCode::TimeBoundLeakage,
            AntiPatternCode::PersistenceMismatch,
            AntiPatternCode::CapabilityLaundering,
            AntiPatternCode::FoundationForgery,
            AntiPatternCode::TransitiveLifecycleRegression,
            AntiPatternCode::DeclarationDrift,
            AntiPatternCode::FoundationContentMismatch,
            // MTAC modal-temporal (6)
            AntiPatternCode::TemporalInconsistency,
            AntiPatternCode::CounterfactualBrittleness,
            AntiPatternCode::MissedAdjoint,
            AntiPatternCode::UniversalPropertyViolation,
            AntiPatternCode::PhantomEvolution,
            AntiPatternCode::YonedaInequivalentRefactor,
            // CVE articulation-hygiene (8)
            AntiPatternCode::RetractedCitationUse,
            AntiPatternCode::HypothesisWithoutMaturationPlan,
            AntiPatternCode::InterpretationInMatureCorpus,
            AntiPatternCode::ObserverImpersonation,
            AntiPatternCode::BoundlessAudit,
            AntiPatternCode::ImplicitSubstrate,
            AntiPatternCode::AnchoringOverextension,
            AntiPatternCode::SelfReferenceWithoutOperator,
            // Proof-honesty & anti-reward-hacking (6)
            AntiPatternCode::VacuousContract,
            AntiPatternCode::SilentAdmitLeak,
            AntiPatternCode::BareBoolWitnessField,
            AntiPatternCode::MissingNonVacuityWitness,
            AntiPatternCode::UncertifiedBuiltinOrAxiom,
            AntiPatternCode::MissingNegativeControl,
        ]
    }
}

// =============================================================================
// AntiPatternViolation — structured diagnostic
// =============================================================================

/// Structured diagnostic produced when an anti-pattern check fails.
/// Per spec §32.4 — dual-audience: `human_message` for review,
/// `auto_fix_suggestion` for agent automated remediation.
#[derive(Debug, Clone)]
pub struct AntiPatternViolation {
 /// Stable RFC code.
    pub code: AntiPatternCode,
 /// Severity (anti-patterns default to error in strict mode,
 /// warning in soft).
    pub severity: Severity,
 /// One-line summary (machine-friendly).
    pub summary: String,
 /// Human-friendly message (review-friendly).
    pub human_message: String,
 /// Auto-fix hint (agent-actionable).
    pub auto_fix_suggestion: Option<String>,
}

impl AntiPatternViolation {
 /// Convert to canonical `VerificationVerdict::Rejected` per the
 /// foundation type in `verum_kernel::verdict`. Used when the
 /// ATS-V phase wants to surface the anti-pattern through the
 /// canonical verdict pipeline.
    pub fn into_verdict(self) -> crate::verdict::VerificationVerdict {
        use crate::verdict::*;
        VerificationVerdict::Rejected {
            method: DischargeMethod::AtsVAntiPatternCheck {
                pattern_tag: self.code.name(),
            },
            counterexample: Counterexample::from_summary(self.summary)
                .with("code", self.code.code())
                .with("docs_url", self.code.docs_url())
                .with("severity", self.severity.tag())
                .with("human_message", self.human_message),
        }
    }
}

/// Diagnostic severity assigned to an [`AntiPatternViolation`]. Maps onto
/// the host diagnostic system's three-level surface.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Severity {
    /// Hard error — fails the audit; mature corpus must close.
    Error,
    /// Warning — non-blocking but visible; soft-mode default for
    /// not-yet-strict cogs.
    Warning,
    /// Hint — gentle nudge for code that could be cleaner.
    Hint,
}

impl Severity {
    /// Stable diagnostic tag used in audit JSON + ATS-V error codes.
    pub fn tag(&self) -> &'static str {
        match self {
            Severity::Error => "error",
            Severity::Warning => "warning",
            Severity::Hint => "hint",
        }
    }
}

// =============================================================================
// Anti-pattern checks — per-pattern refinement predicates
// =============================================================================

/// ATS-V-AP-001 — CapabilityEscalation.
/// Cog uses a capability not declared in `requires`.
///
/// An omitted `requires` is not an empty constraint. Other metadata and
/// `exposes` neither create nor widen the author's requirement.
///
/// **Predicate**: `forall c ∈ used_capabilities. c ∈ requires`.
/// (Used capabilities are inferred from the cog source by the
/// ATS-V phase; this checker takes the inferred set as input.)
pub fn check_capability_escalation(
    shape: &Shape,
    inferred_used: &[Capability],
) -> Option<AntiPatternViolation> {
    let constraint = shape.required_capability_constraint()?;
    // Performance: build a HashSet over shape.requires once (O(N)),
    // then test each inferred_used membership in O(1) hashed lookup.
    // Net: O(N + M) instead of the naive O(N * M) `.contains()` scan.
    // Capability derives Hash so HashSet works out of the box.
    use std::collections::HashSet;
    let required: HashSet<&Capability> = constraint.iter().collect();
    let undeclared: Vec<&Capability> = inferred_used
        .iter()
        .filter(|c| !required.contains(*c))
        .collect();
    if undeclared.is_empty() {
        return None;
    }
    let undeclared_tags: Vec<&str> = undeclared.iter().map(|c| c.tag()).collect();
    Some(AntiPatternViolation {
        code: AntiPatternCode::CapabilityEscalation,
        severity: if shape.strict {
            Severity::Error
        } else {
            Severity::Warning
        },
        summary: format!(
            "Capability/ies not declared in @arch_module(requires): {}",
            undeclared_tags.join(", "),
        ),
        human_message: format!(
            "Cog uses {} capability/ies that are not declared in its @arch_module(requires). \
             Add them to the requires list, or remove the usage.",
            undeclared.len(),
        ),
        auto_fix_suggestion: Some(format!(
            "Add to @arch_module(requires = [..., {}])",
            undeclared_tags.join(", "),
        )),
    })
}

/// ATS-V-AP-002 — CapabilityLeak.
/// Linear/affine capability passed beyond its scope without
/// explicit handoff.
///
/// **Predicate**: `forall c : Linear ∈ uses(cog). c.scope ⊆ cog.scope`.
/// (Scope analysis is delegated to the ATS-V phase; this checker
/// receives a list of capabilities flagged as escaping.)
pub fn check_capability_leak(
    shape: &Shape,
    leaked_capabilities: &[Capability],
) -> Option<AntiPatternViolation> {
    if leaked_capabilities.is_empty() {
        return None;
    }
    Some(AntiPatternViolation {
        code: AntiPatternCode::CapabilityLeak,
        severity: Severity::Error,
        summary: format!(
            "{} linear/affine capability/ies escape their scope",
            leaked_capabilities.len(),
        ),
        human_message: "A capability marked linear or affine via @quantity(1) was passed beyond its declared scope. \
                        Linear capabilities must be consumed exactly once within their issuing scope."
            .to_string(),
        auto_fix_suggestion: Some(
            "Either consume the capability within scope, or change @quantity(1) to @quantity(omega) if duplication is acceptable."
                .to_string(),
        ),
    })
    .filter(|_| !shape.consumes.is_empty() || !leaked_capabilities.is_empty())
}

/// ATS-V-AP-003 — DependencyCycle.
/// `composes_with` graph contains a cycle.
///
/// **Predicate**: `acyclic(import_graph)`.
pub fn check_dependency_cycle(
    shape: &Shape,
    cog_name: &str,
    composes_graph: &[(String, Vec<String>)],
) -> Option<AntiPatternViolation> {
    let _ = shape;
 // Tarjan-style SCC: any cycle involving `cog_name` is a
 // violation.
    if has_cycle_involving(cog_name, composes_graph) {
        return Some(AntiPatternViolation {
            code: AntiPatternCode::DependencyCycle,
            severity: Severity::Error,
            summary: format!("Cog {} participates in a dependency cycle", cog_name),
            human_message: format!(
                "Cog {} appears in a cycle of @arch_module(composes_with) declarations. \
                 Architectural composition graphs must be acyclic.",
                cog_name,
            ),
            auto_fix_suggestion: Some(
                "Break the cycle by introducing a protocol boundary or a separate compositional layer."
                    .into(),
            ),
        });
    }
    None
}

/// Helper: cycle detection in the composition graph.  Returns true
/// iff `cog_name` is itself a member of a strongly-connected
/// component of size > 1 OR has a self-loop.  Pure reachability to
/// some cyclic component (without `cog_name` participating) does
/// NOT trigger — the spec asks "does the cog belong to a cycle?",
/// not "does the cog see a cycle anywhere downstream?".
fn has_cycle_involving(cog_name: &str, edges: &[(String, Vec<String>)]) -> bool {
    use std::collections::HashMap;
    let graph: HashMap<&str, &[String]> = edges
        .iter()
        .map(|(k, v)| (k.as_str(), v.as_slice()))
        .collect();
    // Walk every direct successor of `cog_name` and check whether
    // `cog_name` is reachable from it.  If any successor reaches
    // back to `cog_name`, there's a cycle through `cog_name`.
    let starts: &[String] = match graph.get(cog_name) {
        Some(s) => s,
        None => return false,
    };
    for start in starts {
        if reachable_from(start.as_str(), cog_name, &graph) {
            return true;
        }
    }
    false
}

fn reachable_from<'a>(
    start: &'a str,
    target: &'a str,
    graph: &std::collections::HashMap<&'a str, &'a [String]>,
) -> bool {
    use std::collections::HashSet;
    let mut visited: HashSet<&str> = HashSet::new();
    let mut stack: Vec<&str> = vec![start];
    while let Some(node) = stack.pop() {
        if node == target {
            return true;
        }
        if !visited.insert(node) {
            continue;
        }
        if let Some(neighbours) = graph.get(node) {
            for n in *neighbours {
                stack.push(n.as_str());
            }
        }
    }
    false
}

/// ATS-V-AP-004 — TierMixing.
/// A function in tier A calls a function in tier B without bridge.
///
/// **Predicate**: `forall fn_call. tier_compat(caller.at_tier, callee.at_tier)`.
pub fn check_tier_mixing(
    shape: &Shape,
    callee_tiers: &[(String, Tier)],
) -> Option<AntiPatternViolation> {
    let incompat: Vec<(&str, &Tier)> = callee_tiers
        .iter()
        .filter(|(_, callee)| !shape.at_tier.compatible_with(callee))
        .map(|(name, t)| (name.as_str(), t))
        .collect();
    if incompat.is_empty() {
        return None;
    }
    let names: Vec<String> = incompat
        .iter()
        .map(|(n, t)| format!("{} ({})", n, t.tag()))
        .collect();
    Some(AntiPatternViolation {
        code: AntiPatternCode::TierMixing,
        severity: Severity::Error,
        summary: format!(
            "Tier {} cog calls into incompatible tier(s): {}",
            shape.at_tier.tag(),
            names.join(", "),
        ),
        human_message: format!(
            "This cog runs at @arch_module(at_tier = {}), but it calls into functions at incompatible tiers. \
             Tier mixing requires an explicit @arch_tier_bridge annotation.",
            shape.at_tier.tag(),
        ),
        auto_fix_suggestion: Some(
            "Either change at_tier to MultiTier with the called tiers included, or introduce an arch_tier_bridge."
                .into(),
        ),
    })
}

/// ATS-V-AP-005 — FoundationDrift.
/// Composition with a cog of incompatible foundation, no bridge.
///
/// **Predicate**: `forall (A, B) ∈ composes. A.foundation = B.foundation ∨ ∃ bridge(A, B)`.
pub fn check_foundation_drift(
    shape: &Shape,
    composed_foundations: &[(String, Foundation)],
) -> Option<AntiPatternViolation> {
    let drifted: Vec<(&str, &Foundation)> = composed_foundations
        .iter()
        .filter(|(_, f)| !shape.foundation.directly_subsumed_by(f) && !f.directly_subsumed_by(&shape.foundation))
        .map(|(n, f)| (n.as_str(), f))
        .collect();
    if drifted.is_empty() {
        return None;
    }
    let names: Vec<String> = drifted
        .iter()
        .map(|(n, f)| format!("{} ({})", n, f.tag()))
        .collect();
    Some(AntiPatternViolation {
        code: AntiPatternCode::FoundationDrift,
        severity: Severity::Error,
        summary: format!(
            "Foundation {} composed with incompatible foundation(s): {}",
            shape.foundation.tag(),
            names.join(", "),
        ),
        human_message: format!(
            "This cog uses foundation {} but composes with cogs in incompatible foundations \
             without an explicit functor-bridge.",
            shape.foundation.tag(),
        ),
        auto_fix_suggestion: Some(
            "Add a @framework(bridge_corpus, ...) declaration to translate between foundations, \
             or align the foundation across composing cogs."
                .into(),
        ),
    })
}

/// ATS-V-AP-006 — RegisterMixing.
/// Formal theorem cites authoritative-appeal / phenomenological /
/// traditional source. CVE §6.7 L6 antiphilosophical invariant.
///
/// **Predicate**: `forall theorem.cited. ¬∃ ref ∈ cites. ref.kind ∈ {AuthoritativeAppeal, Phenomenological, Traditional}`.
pub fn check_register_mixing(
    shape: &Shape,
    forbidden_citations: &[ForbiddenCitation],
) -> Option<AntiPatternViolation> {
    let _ = shape;
    if forbidden_citations.is_empty() {
        return None;
    }
    let kinds: Vec<&str> = forbidden_citations.iter().map(|c| c.kind.tag()).collect();
    Some(AntiPatternViolation {
        code: AntiPatternCode::RegisterMixing,
        severity: Severity::Error,
        summary: format!(
            "Forbidden register citation(s): {}",
            kinds.join(", "),
        ),
        human_message: "Per CVE §6.7 (L6 antiphilosophical invariant), formal theorems must not cite \
                        authoritative-appeal, phenomenological, or traditional sources as justification."
            .to_string(),
        auto_fix_suggestion: Some(
            "Replace the forbidden register citation with a structural / kernel-discharged / formally-cited reference."
                .into(),
        ),
    })
}

/// One forbidden-register citation discovered in a cog's source.
/// Surface for the `RegisterMixing` anti-pattern checker.
#[derive(Debug, Clone)]
pub struct ForbiddenCitation {
    /// Which forbidden register the citation belongs to.
    pub kind: ForbiddenRegisterKind,
    /// Source-file location of the offending citation.
    pub location: String,
    /// The cited source string (human-readable).
    pub source: String,
}

/// Closed taxonomy of forbidden citation registers (per CVE §6.7
/// "L6 antiphilosophical invariant"). A formal theorem must not
/// cite any of these as load-bearing justification.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ForbiddenRegisterKind {
    /// Appeal to an authority (person / institution) instead of a structural argument.
    AuthoritativeAppeal,
    /// Phenomenological / experiential framing ("it feels true").
    Phenomenological,
    /// Tradition / consensus framing ("everyone agrees").
    Traditional,
    /// Hermeneutic / interpretive framing instead of a formal one.
    Interpretive,
    /// Ontological declaration without structural commitment.
    OntologicalDeclaration,
}

impl ForbiddenRegisterKind {
    /// Stable diagnostic tag used in audit JSON + ATS-V error codes.
    pub fn tag(&self) -> &'static str {
        match self {
            ForbiddenRegisterKind::AuthoritativeAppeal => "authoritative_appeal",
            ForbiddenRegisterKind::Phenomenological => "phenomenological",
            ForbiddenRegisterKind::Traditional => "traditional",
            ForbiddenRegisterKind::Interpretive => "interpretive",
            ForbiddenRegisterKind::OntologicalDeclaration => "ontological_declaration",
        }
    }
}

/// ATS-V-AP-007 — TxStraddling.
/// Transaction lives across an async/await boundary without scope.
///
/// **Predicate**: `forall tx : Affine. !crosses_async(tx)`.
pub fn check_tx_straddling(
    shape: &Shape,
    straddling_txs: &[String],
) -> Option<AntiPatternViolation> {
    let _ = shape;
    if straddling_txs.is_empty() {
        return None;
    }
    Some(AntiPatternViolation {
        code: AntiPatternCode::TxStraddling,
        severity: Severity::Error,
        summary: format!(
            "Transaction(s) straddle async boundaries: {}",
            straddling_txs.join(", "),
        ),
        human_message: "An affine transaction (held under @quantity(1)) outlives its async scope. \
                        Either commit/rollback before the await point, or restructure to keep the \
                        transaction scoped to a single async region."
            .to_string(),
        auto_fix_suggestion: Some(
            "Wrap the transaction-bearing block in `nursery { ... }` so structured concurrency \
             enforces scope."
                .into(),
        ),
    })
}

/// ATS-V-AP-008 — ResourceStraddling.
/// Linear resource (file handle, db connection) outlives its scope.
///
/// **Predicate**: `forall h : LinearResource. !escapes_scope(h)`.
pub fn check_resource_straddling(
    shape: &Shape,
    straddling_resources: &[String],
) -> Option<AntiPatternViolation> {
    let _ = shape;
    if straddling_resources.is_empty() {
        return None;
    }
    Some(AntiPatternViolation {
        code: AntiPatternCode::ResourceStraddling,
        severity: Severity::Error,
        summary: format!(
            "Linear resource(s) escape their scope: {}",
            straddling_resources.join(", "),
        ),
        human_message: "A linear resource (file handle, db connection) was returned/stored \
                        beyond its issuing scope. Linear resources must be released before \
                        their scope ends."
            .to_string(),
        auto_fix_suggestion: Some(
            "Use `defer resource.close()` to ensure scope-bound release, or restructure to \
             return ownership to the caller via @quantity(1)."
                .into(),
        ),
    })
}

/// ATS-V-AP-009 — LifecycleRegression.
/// `[Т]Theorem` cites `[Г]Hypothesis` / `[П]Plan` (transitive).
///
/// **Predicate**: `forall (citing, cited). citing.lifecycle.rank() ≤ cited.lifecycle.rank()`.
pub fn check_lifecycle_regression(
    shape: &Shape,
    cited_lifecycles: &[(String, Lifecycle)],
) -> Option<AntiPatternViolation> {
    let citing_rank = shape.lifecycle.rank();
    let regressions: Vec<(&str, &Lifecycle)> = cited_lifecycles
        .iter()
        .filter(|(_, cited)| citing_rank > cited.rank())
        .map(|(n, l)| (n.as_str(), l))
        .collect();
    if regressions.is_empty() {
        return None;
    }
    let names: Vec<String> = regressions
        .iter()
        .map(|(n, l)| format!("{} ({})", n, l.tag()))
        .collect();
    Some(AntiPatternViolation {
        code: AntiPatternCode::LifecycleRegression,
        severity: Severity::Error,
        summary: format!(
            "Lifecycle {} cog cites lower-rank: {}",
            shape.lifecycle.tag(),
            names.join(", "),
        ),
        human_message: format!(
            "A cog at lifecycle stage [{}] cites cogs at lower stages. \
             Higher-confidence artifacts must not depend on lower-confidence ones.",
            shape.lifecycle.tag(),
        ),
        auto_fix_suggestion: Some(
            "Either upgrade the cited cogs to a matching lifecycle stage, or downgrade this cog."
                .into(),
        ),
    })
}

impl AntiPatternCode {
    /// Is this verdict an unmet OBLIGATION rather than a false CLAIM?
    ///
    /// T0866. The two read alike in a catalogue and are utterly
    /// different in kind:
    ///
    /// * A false claim states something the system can show is not so
    ///   — a stratum a theorem proves empty, a declared shape the code
    ///   contradicts, a capability laundered through a boundary. The
    ///   declaration is WRONG, and a wrong declaration is a defect of
    ///   the same order as a type error: compilation refuses it.
    /// * An unmet obligation states something true that is not yet
    ///   DISCHARGED — a `Theorem` lifecycle whose CVE triple is
    ///   incomplete, a proof debt. Nothing here is false; work is
    ///   owed. Refusing to compile over owed work stops a project
    ///   from running because of a promise about its future, and (as
    ///   the registry corpus showed) one such module cascades: its
    ///   registration fails, dependents lose its names, and a hundred
    ///   spurious errors bury the real ones.
    ///
    /// Obligations are judged by `verum arch check --strict` and
    /// `verum audit`, which own the exit code CI gates on. The
    /// compiler still SHOWS them, as warnings carrying the same
    /// stable code.
    pub fn is_unmet_obligation(self) -> bool {
        matches!(self, AntiPatternCode::CveIncomplete)
    }
}

/// ATS-V-AP-010 — CveIncomplete (strict mode only).
/// Public theorem without complete CVE-closure (all 3 axes).
///
/// **Predicate**: `forall public_theorem. cve_closure.is_fully_closed()`.
/// Active only when `@arch_module(strict = true)`.
pub fn check_cve_incomplete(shape: &Shape) -> Option<AntiPatternViolation> {
    if !shape.strict {
        return None;
    }
    if shape.cve_closure.is_fully_closed() {
        return None;
    }
    let mut missing = Vec::new();
    if shape.cve_closure.constructive.is_none() {
        missing.push("C (Constructive)");
    }
    if shape.cve_closure.verifiable_strategy.is_none() {
        missing.push("V (Verifiable)");
    }
    if shape.cve_closure.executable.is_none() {
        missing.push("E (Executable)");
    }
    Some(AntiPatternViolation {
        code: AntiPatternCode::CveIncomplete,
        severity: Severity::Error,
        summary: format!("CVE-closure incomplete: missing {}", missing.join(", ")),
        human_message: format!(
            "This cog is in strict mode but its CVE-closure triple is incomplete. Missing axes: {}. \
             Per CVE §2 + ATS-V §4.8, all three axes must be specified.",
            missing.join(", "),
        ),
        auto_fix_suggestion: Some(format!(
            "Add the missing axes to @arch_module: {}",
            missing
                .iter()
                .map(|m| match *m {
                    "C (Constructive)" => "cve_closure_C = <constructor_path>",
                    "V (Verifiable)" => "cve_closure_V_strategy = <strategy>",
                    "E (Executable)" => "cve_closure_E = <entry_point>",
                    _ => "",
                })
                .collect::<Vec<_>>()
                .join(", "),
        )),
    })
}

// =============================================================================
// Stratum admissibility — separate from main 10 anti-patterns
// =============================================================================

/// THE stratum-admissibility rule: a cog declaring `LAbs` violates
/// AFN-T α (MSFS Theorem 5.1 — `L_Abs` is empty) and is flagged as
/// AP-011 `AbsoluteBoundaryAttempt`, the code whose own doc reads
/// "stratum = LAbs (AFN-T α violation)".  Reuses MsfsStratum's
/// `is_admissible()` predicate.
///
/// This is the ONLY place the rule lives — the composition path
/// (`arch_composition::compose_shapes` rule 4) calls this function
/// rather than restating it.  It used to emit AP-005 FoundationDrift
/// "for now", which contradicted the code's own catalog entry, the
/// in-language twin (`core/architecture/types.vr` — "Any cog claiming
/// LAbs triggers AP-011"), and the kernel↔.vr alignment roster all at
/// once (T0834).
pub fn check_stratum_admissible(shape: &Shape) -> Option<AntiPatternViolation> {
    if shape.stratum.is_admissible() {
        return None;
    }
    Some(AntiPatternViolation {
        code: AntiPatternCode::AbsoluteBoundaryAttempt,
        severity: Severity::Error,
        summary: format!("Inadmissible MSFS stratum: {}", shape.stratum.tag()),
        human_message: "MSFS Theorem 5.1 (AFN-T α) proves L_Abs is empty. \
                        No cog can legitimately declare stratum = LAbs."
            .to_string(),
        auto_fix_suggestion: Some(
            "Choose stratum from {LFnd, LCls, LClsTop} per spec §4.7.".into(),
        ),
    })
}

// =============================================================================
// check_all — walk every check function over a Shape + diagnostic ctx
// =============================================================================

/// Diagnostic context — extra inputs the per-pattern checks need
/// beyond the Shape itself. Populated by the ATS-V phase from
/// cog source analysis.
#[derive(Debug, Default)]
pub struct DiagnosticContext {
    /// Name of the cog the checks run over.
    pub cog_name: String,
    /// `composes-with` graph as (cog, neighbours) edges.
    pub composes_graph: Vec<(String, Vec<String>)>,
    /// Capabilities inferred from the cog's body (vs those declared).
    pub inferred_used_capabilities: Vec<Capability>,
    /// Capabilities flagged as escaping the declared scope.
    pub leaked_capabilities: Vec<Capability>,
    /// Tier of each callee the cog reaches.
    pub callee_tiers: Vec<(String, Tier)>,
    /// Foundation of each cog the current cog composes with.
    pub composed_foundations: Vec<(String, Foundation)>,
    /// Citations the corpus walker classified as forbidden registers.
    pub forbidden_citations: Vec<ForbiddenCitation>,
    /// Transactions that cross an async boundary without a structured scope.
    pub straddling_txs: Vec<String>,
    /// Linear resources that outlive their declared scope.
    pub straddling_resources: Vec<String>,
    /// Lifecycle stage of each cited cog (used for regression checks).
    pub cited_lifecycles: Vec<(String, Lifecycle)>,
    // ----- MTAC fields -----
    /// Sample shapes at different time points for temporal-inconsistency
    /// detection (AP-027).
    pub temporal_samples: Vec<(crate::arch_mtac::TimePoint, Shape)>,
    /// Counterfactual stability properties claimed by the cog
    /// (AP-028 `CounterfactualBrittleness`).
    pub counterfactual_pairs: Vec<crate::arch_mtac::CounterfactualPair>,
    /// Refactorings claimed on the cog without an adjoint pair
    /// (AP-029 `MissedAdjoint`).
    pub refactorings_without_adjoint: Vec<String>,
    /// Universal-property claim attached to the cog without a uniqueness
    /// witness (AP-030 `UniversalPropertyViolation`).
    pub claimed_universal_property: Option<String>,
    /// Optional witness term that discharges the universal-property claim.
    pub uniqueness_witness: Option<String>,
    /// Evolution paths declared by the cog with potentially-unsat triggers
    /// (AP-031 `PhantomEvolution`).
    pub declared_evolutions: Vec<crate::arch_mtac::ArchEvolution>,
    /// Refactoring claimed equivalent under Yoneda where the
    /// observer-functor actually differs (AP-032
    /// `YonedaInequivalentRefactor`).
    pub yoneda_observer_diff: Vec<(crate::arch_mtac::Observer, bool)>,
    // ----- AP-012..AP-026 fields -----
    /// Per-boundary status of declared invariants (AP-012).
    /// `(boundary_name, invariant, holds_at_runtime)`.  When
    /// `holds_at_runtime` is `false`, the cog declares an invariant
    /// the body fails to preserve.
    pub boundary_invariant_status: Vec<(String, BoundaryInvariant, bool)>,
    /// Message types the body uses but the boundary does not declare
    /// in `messages_in` / `messages_out` (AP-013).  Each entry names
    /// the offending message type by `MessageType::tag()`-style label.
    pub dangling_message_types: Vec<String>,
    /// Network boundary names that lack `BoundaryInvariant::AuthenticatedFirst`
    /// (AP-014).  The phase populates this when it sees a `Boundary`
    /// with `BoundaryPhysicalLayer::Network` whose invariants list
    /// does not include AuthenticatedFirst.
    pub network_boundaries_without_auth: Vec<String>,
    /// Functions marked `@deterministic` that nonetheless invoke
    /// non-deterministic primitives (AP-015).  Each entry: `(fn_name,
    /// primitive_used)`.
    pub deterministic_violations: Vec<(String, String)>,
    /// Linear capabilities (`@quantity(1)`) the body consumed more
    /// than once (AP-016).
    pub linear_capability_duplications: Vec<Capability>,
    /// Relevant capabilities (`@quantity(omega)` with at-least-once
    /// discipline) declared but never used (AP-017).
    pub relevant_capability_orphans: Vec<Capability>,
    /// Composition-handoff gaps: `(peer_cog, capability_required_but_not_listed)`.
    /// Populated by the composition walker (AP-018).
    pub composition_handoff_gaps: Vec<(String, Capability)>,
    /// Foundation downgrade chain: `(peer_cog, peer_foundation,
    /// downgraded_foundation)` — populated when the cog accepts a
    /// foundation strictly weaker than its declared one without an
    /// explicit bridge (AP-019).
    pub foundation_downgrades: Vec<(String, Foundation, Foundation)>,
    /// `Capability::TimeBound` instances the cog uses past their
    /// declared TTL (AP-020).
    pub time_bound_leaks: Vec<Capability>,
    /// `Capability::Persist` declared on operations the body proves
    /// to be non-durable (AP-021).  Each entry: the offending
    /// capability + the function name.
    pub persistence_mismatches: Vec<(Capability, String)>,
    /// Privilege-escalation chain length when the cog laundered
    /// capabilities through multiple hops (AP-022).  `0` means no
    /// chain detected; `>= 2` raises the violation.
    pub capability_laundering_chain_length: u32,
    /// Foundation declared by `@arch_module(foundation: ...)` does
    /// NOT match the framework-corpus actually cited by `@framework(...)`
    /// inside the cog (AP-023).  `(declared_foundation, cited_corpus_label)`.
    pub foundation_forgeries: Vec<(Foundation, String)>,
    /// Transitive closure of the lifecycle regression check (AP-024).
    /// Each entry: `(intermediate_cog, terminal_cog, terminal_lifecycle)`
    /// — the cog's transitive citation reaches a strictly-lower-rank
    /// artefact through `intermediate_cog`.
    pub transitive_lifecycle_regressions: Vec<(String, String, Lifecycle)>,
    /// Inferred Shape from body analysis when it diverges from the
    /// declared Shape (AP-025).  `Some(delta)` carries a structured
    /// description of the divergence; `None` means inference agrees
    /// or is unavailable.
    pub declaration_drift: Option<ShapeDelta>,
    /// Body uses constructs (axiom citations, primitive types) from
    /// a foundation other than the cog's declared one without a
    /// bridge (AP-026).  `(construct_label, foreign_foundation)`.
    pub foreign_foundation_constructs: Vec<(String, Foundation)>,
    // ----- Red-team closure inputs -----
    /// Capability ontology — set of registered Custom-tag names.
    /// Empty means the registry is unavailable (skip AT-1 check
    /// rather than false-positive).
    pub capability_ontology_registry: Vec<String>,
    /// Yoneda verdicts attached to the cog whose `agreements`
    /// list claims `equivalent: true` (AT-3 input).  Each entry:
    /// `(verdict_label, observer_tags_in_agreement)`.
    pub yoneda_verdicts_claimed: Vec<(String, Vec<String>)>,
    // ----- CVE articulation-hygiene band inputs (AP-033..040) -----
    /// True iff the parser found a `@plan(...)` attribute on the cog
    /// (AP-034 input). Default `false` is the conservative choice:
    /// without explicit detection, every `[H]` triggers AP-034.
    pub has_plan_attribute: bool,
    /// True iff the cog is inside a corpus boundary declared mature
    /// (AP-035 input). Mature corpora forbid `[I]` regardless of the
    /// cog's own `strict` flag.
    pub in_mature_corpus: bool,
    /// Observer role-register mismatches found in the audit chronicle
    /// prose attached to the cog (AP-036 input). Each entry is
    /// `(observer_role, conflicting_register)`.
    pub observer_role_register_mismatches: Vec<(String, String)>,
    /// Fully-qualified module path of the cog under audit, used by
    /// the AP-040 self-reference detector to recognise self-X
    /// patterns in `composes_with` and capability-target text.
    /// Default empty string means "self-reference detection disabled
    /// for this audit pass" (used in unit tests where the cog name
    /// is irrelevant).
    pub self_module_path: String,
    // ----- Proof-honesty & anti-reward-hacking band inputs (AP-041..046) -----
    /// Vacuous contracts or tautological theorem/axiom clauses detected in
    /// the cog (AP-041 input).
    pub vacuous_contracts: Vec<String>,
    /// Proof sites that silently admitted or sorried a goal without recording
    /// proof incompleteness (AP-042 input).
    pub silent_admit_leaks: Vec<String>,
    /// Witness structs carrying bare `bool` flags in place of checked proof
    /// terms (AP-043 input).
    pub bare_bool_witness_fields: Vec<String>,
    /// Specifications or verification gates lacking a non-vacuity witness
    /// demonstrating satisfiability (AP-044 input).
    pub missing_non_vacuity_witnesses: Vec<String>,
    /// Uncertified builtins, intrinsics, or axioms relied upon as proof
    /// authority without kernel verification (AP-045 input).
    pub uncertified_builtins_or_axioms: Vec<String>,
    /// Verification claims or test suites lacking a semantic negative control
    /// proving falsifiability (AP-046 input).
    pub missing_negative_controls: Vec<String>,
}

/// Structured description of how the inferred Shape diverges from
/// the declared one (AP-025 DeclarationDrift).  Populated by the
/// ATS-V phase when body-level inference produces capability /
/// boundary-invariant / consumes lists that disagree with the
/// `@arch_module(...)` declaration.
#[derive(Debug, Clone)]
pub struct ShapeDelta {
    /// Capabilities the body uses but the declaration omits.
    pub missing_in_declared: Vec<Capability>,
    /// Capabilities the declaration claims but the body never exercises.
    pub missing_in_body: Vec<Capability>,
    /// Free-form summary the diagnostic surfaces in the human message.
    pub summary: String,
}

// =============================================================================
// MTAC anti-pattern checks — AP-027..032
// =============================================================================

/// ATS-V-AP-027 — TemporalInconsistency.
/// Cog at time t1 has invariant I, at t2 violates it.
///
/// **Predicate**: forall (t1, shape1), (t2, shape2) in temporal_samples.
/// shape1.foundation == shape2.foundation (foundation must be stable
/// across time).
pub fn check_temporal_inconsistency(
    _shape: &Shape,
    samples: &[(crate::arch_mtac::TimePoint, Shape)],
) -> Option<AntiPatternViolation> {
    if samples.len() < 2 {
        return None;
    }
    let first_foundation = &samples[0].1.foundation;
    let drift_at: Option<&crate::arch_mtac::TimePoint> = samples
        .iter()
        .skip(1)
        .find(|(_, s)| &s.foundation != first_foundation)
        .map(|(t, _)| t);
    if drift_at.is_none() {
        return None;
    }
    Some(AntiPatternViolation {
        code: AntiPatternCode::TemporalInconsistency,
        severity: Severity::Error,
        summary: format!(
            "Foundation drifts across time samples (detected at {:?})",
            drift_at.unwrap().tag()
        ),
        human_message:
            "An MTAC `Always(Φ)` invariant requires the foundation to be stable across all time \
             points. This cog's temporal samples show foundation drift between time points."
                .to_string(),
        auto_fix_suggestion: Some(
            "Add an explicit @arch_corpus(foundation_bridge, ...) declaration if the foundation \
             must change, or align foundation across the temporal trajectory."
                .into(),
        ),
    })
}

/// ATS-V-AP-028 — CounterfactualBrittleness.
/// Cog works only under one decision; alternatives break stability invariants.
pub fn check_counterfactual_brittleness(
    _shape: &Shape,
    pairs: &[crate::arch_mtac::CounterfactualPair],
) -> Option<AntiPatternViolation> {
    let brittle: Vec<&crate::arch_mtac::CounterfactualPair> = pairs
        .iter()
        .filter(|p| p.stability_invariants.is_empty())
        .collect();
    if brittle.is_empty() {
        return None;
    }
    Some(AntiPatternViolation {
        code: AntiPatternCode::CounterfactualBrittleness,
        severity: Severity::Warning,
        summary: format!(
            "{} counterfactual pair(s) declared без stability invariants",
            brittle.len()
        ),
        human_message: "Counterfactual decision pairs claimed without explicit stability \
                        invariants — the cog may break under alternative decisions. Per spec §22.2 \
                        a stable counterfactual MUST declare which invariants hold across \
                        decision swaps."
            .to_string(),
        auto_fix_suggestion: Some(
            "Add stability_invariants list to each CounterfactualPair (e.g. PublicApiUnchanged)."
                .into(),
        ),
    })
}

/// ATS-V-AP-029 — MissedAdjoint.
/// Refactoring without inverse — one-way irreversible.
pub fn check_missed_adjoint(
    _shape: &Shape,
    refactorings_without_adjoint: &[String],
) -> Option<AntiPatternViolation> {
    if refactorings_without_adjoint.is_empty() {
        return None;
    }
    Some(AntiPatternViolation {
        code: AntiPatternCode::MissedAdjoint,
        severity: Severity::Warning,
        summary: format!(
            "{} refactoring(s) declared without adjoint pair",
            refactorings_without_adjoint.len()
        ),
        human_message: "Per spec §20.6, every refactoring is a pair (F, G) of functors with F ⊣ G \
                        (left adjoint). One-way irreversible refactorings violate this discipline."
            .to_string(),
        auto_fix_suggestion: Some(
            "Pair each refactoring with its adjoint counterpart, or mark explicitly as \
             irreversible via @arch_module(reversibility = Irreversible)."
                .into(),
        ),
    })
}

/// ATS-V-AP-030 — UniversalPropertyViolation.
/// Cog claims universal property без uniqueness witness.
pub fn check_universal_property_violation(
    _shape: &Shape,
    claimed: &Option<String>,
    witness: &Option<String>,
) -> Option<AntiPatternViolation> {
    if claimed.is_none() {
        return None; // no claim → no violation
    }
    if witness.is_some() {
        return None; // claim + witness → ok
    }
    Some(AntiPatternViolation {
        code: AntiPatternCode::UniversalPropertyViolation,
        severity: Severity::Error,
        summary: format!(
            "Universal property `{}` claimed без uniqueness witness",
            claimed.as_ref().unwrap()
        ),
        human_message:
            "Per spec §23, every claimed universal property must come with an explicit uniqueness \
             witness (no other cog provides the same property the same way). Without it, the cog \
             cannot be a Yoneda-canonical model."
                .to_string(),
        auto_fix_suggestion: Some(
            "Provide uniqueness_witness via @arch_module(universal_property = ..., \
             uniqueness_witness = ...)."
                .into(),
        ),
    })
}

/// ATS-V-AP-031 — PhantomEvolution.
/// Lifecycle declares evolution path с unsatisfiable trigger.
pub fn check_phantom_evolution(
    _shape: &Shape,
    evolutions: &[crate::arch_mtac::ArchEvolution],
) -> Option<AntiPatternViolation> {
    let phantoms: Vec<&crate::arch_mtac::ArchEvolution> = evolutions
        .iter()
        .filter(|e| e.trigger.is_empty() || e.trigger == "never")
        .collect();
    if phantoms.is_empty() {
        return None;
    }
    Some(AntiPatternViolation {
        code: AntiPatternCode::PhantomEvolution,
        severity: Severity::Warning,
        summary: format!(
            "{} declared evolution path(s) с unsatisfiable trigger",
            phantoms.len()
        ),
        human_message: "Per spec §21.3, ArchEvolution declarations must have satisfiable triggers. \
                        Empty / 'never' triggers indicate phantom evolutions that mislead readers \
                        and agent reasoning."
            .to_string(),
        auto_fix_suggestion: Some(
            "Either provide a concrete trigger condition or remove the evolution declaration."
                .into(),
        ),
    })
}

/// ATS-V-AP-032 — YonedaInequivalentRefactor.
/// Refactoring claimed equivalent но observer-functor changes.
pub fn check_yoneda_inequivalent_refactor(
    _shape: &Shape,
    observer_diff: &[(crate::arch_mtac::Observer, bool)],
) -> Option<AntiPatternViolation> {
    let mismatched: Vec<&(crate::arch_mtac::Observer, bool)> = observer_diff
        .iter()
        .filter(|(_, equivalent)| !*equivalent)
        .collect();
    if mismatched.is_empty() {
        return None;
    }
    let observer_tags: Vec<&str> = mismatched.iter().map(|(o, _)| o.tag()).collect();
    Some(AntiPatternViolation {
        code: AntiPatternCode::YonedaInequivalentRefactor,
        severity: Severity::Error,
        summary: format!(
            "Refactoring claims Yoneda equivalence но observer-functor differs for: {}",
            observer_tags.join(", ")
        ),
        human_message:
            "Per spec §20.7 + §23, two architectures are Yoneda-equivalent IFF they produce the \
             same observable behaviour for every observer. The refactoring changes behaviour for \
             at least one observer — equivalence claim is unsound."
                .to_string(),
        auto_fix_suggestion: Some(
            "Either correct the refactoring to preserve observer-functor equivalence, or downgrade \
             the equivalence claim to a weaker structural relation."
                .into(),
        ),
    })
}

// =============================================================================
// AP-012..AP-026 implementations — boundary / lifecycle / capability ontology
// =============================================================================

/// ATS-V-AP-012 — InvariantViolation.
/// Cog declares a boundary invariant the body fails to preserve.
///
/// **Predicate**: forall (boundary_name, invariant, holds) in
/// `boundary_invariant_status`. holds == true.
///
/// **Severity**: Error in any mode — declaring an invariant the
/// body violates is a load-bearing safety claim that does not hold.
pub fn check_invariant_violation(
    shape: &Shape,
    statuses: &[(String, BoundaryInvariant, bool)],
) -> Option<AntiPatternViolation> {
    let _ = shape;
    let failed: Vec<_> = statuses.iter().filter(|(_, _, h)| !h).collect();
    if failed.is_empty() {
        return None;
    }
    let labels: Vec<String> = failed
        .iter()
        .map(|(b, inv, _)| format!("{}::{:?}", b, inv))
        .collect();
    Some(AntiPatternViolation {
        code: AntiPatternCode::InvariantViolation,
        severity: Severity::Error,
        summary: format!(
            "{} boundary invariant(s) declared but not preserved: {}",
            failed.len(),
            labels.join(", "),
        ),
        human_message: "A `@arch_module(preserves = [...])` declaration is a load-bearing claim. \
                        The body must preserve every listed invariant on every reachable path; \
                        the body of this cog violates one or more declared invariants."
            .to_string(),
        auto_fix_suggestion: Some(
            "Either remove the invariant from `preserves` or fix the body to preserve it.".into(),
        ),
    })
}

/// ATS-V-AP-013 — DanglingMessageType.
/// Body sends/receives a message type that the boundary does not
/// declare in messages_in/messages_out.
pub fn check_dangling_message_type(
    shape: &Shape,
    dangling: &[String],
) -> Option<AntiPatternViolation> {
    let _ = shape;
    if dangling.is_empty() {
        return None;
    }
    Some(AntiPatternViolation {
        code: AntiPatternCode::DanglingMessageType,
        severity: Severity::Error,
        summary: format!(
            "{} message type(s) cross the boundary without a declaration: {}",
            dangling.len(),
            dangling.join(", "),
        ),
        human_message: "Cross-module messages MUST appear in the boundary's `messages_in` or \
                        `messages_out` list. Raw / undeclared traffic is the canonical source \
                        of schema-drift incidents — every cross-module message-type gets a \
                        stable name + schema_hash."
            .to_string(),
        auto_fix_suggestion: Some(
            "Add the offending types to `messages_in` / `messages_out`, or wrap them in a \
             declared `MessageType::Typed { name, schema_hash }`."
                .into(),
        ),
    })
}

/// ATS-V-AP-014 — UnauthenticatedCrossing.
/// Network boundary lacks `BoundaryInvariant::AuthenticatedFirst`.
pub fn check_unauthenticated_crossing(
    shape: &Shape,
    boundaries: &[String],
) -> Option<AntiPatternViolation> {
    let _ = shape;
    if boundaries.is_empty() {
        return None;
    }
    Some(AntiPatternViolation {
        code: AntiPatternCode::UnauthenticatedCrossing,
        severity: Severity::Error,
        summary: format!(
            "{} network boundary/ies missing AuthenticatedFirst: {}",
            boundaries.len(),
            boundaries.join(", "),
        ),
        human_message: "Network boundaries cross trust domains.  A boundary with \
                        `BoundaryPhysicalLayer::Network` MUST list \
                        `BoundaryInvariant::AuthenticatedFirst` so the receiver authenticates \
                        the peer before any payload is processed.  Skipping authentication is \
                        the classic remote-code-execution amplifier."
            .to_string(),
        auto_fix_suggestion: Some(
            "Add `BoundaryInvariant.AuthenticatedFirst` to the boundary's invariants list."
                .into(),
        ),
    })
}

/// ATS-V-AP-015 — DeterministicViolation.
/// Function marked `@deterministic` calls a non-deterministic primitive.
pub fn check_deterministic_violation(
    shape: &Shape,
    violations: &[(String, String)],
) -> Option<AntiPatternViolation> {
    let _ = shape;
    if violations.is_empty() {
        return None;
    }
    let labels: Vec<String> = violations
        .iter()
        .map(|(f, p)| format!("{} → {}", f, p))
        .collect();
    Some(AntiPatternViolation {
        code: AntiPatternCode::DeterministicViolation,
        severity: Severity::Error,
        summary: format!(
            "{} `@deterministic` function(s) invoke non-deterministic primitives: {}",
            violations.len(),
            labels.join(", "),
        ),
        human_message: "A `@deterministic` function MUST produce identical output on identical \
                        inputs across runs / hosts / clock domains.  Calling Random / SystemTime / \
                        FilesystemMtime / network primitives violates this contract.  \
                        Determinism is the foundation of replay verification and DST testing."
            .to_string(),
        auto_fix_suggestion: Some(
            "Either remove the `@deterministic` annotation, or refactor the function to thread \
             the non-deterministic value in as an explicit parameter."
                .into(),
        ),
    })
}

/// ATS-V-AP-016 — CapabilityDuplication.
/// Linear (`@quantity(1)`) capability used twice.
pub fn check_capability_duplication(
    shape: &Shape,
    duplicated: &[Capability],
) -> Option<AntiPatternViolation> {
    let _ = shape;
    if duplicated.is_empty() {
        return None;
    }
    let tags: Vec<&str> = duplicated.iter().map(|c| c.tag()).collect();
    Some(AntiPatternViolation {
        code: AntiPatternCode::CapabilityDuplication,
        severity: Severity::Error,
        summary: format!(
            "{} linear capability/ies used more than once: {}",
            duplicated.len(),
            tags.join(", "),
        ),
        human_message: "Linear capabilities (declared with `@quantity(1)`) carry a single-use \
                        contract — exactly one consumption per binding.  Duplicating use is \
                        equivalent to creating a fresh capability ex nihilo, breaking the \
                        substructural-logic discipline that backs ATS-V's resource accounting."
            .to_string(),
        auto_fix_suggestion: Some(
            "Promote the binding from `@quantity(1)` to `@quantity(omega)`, OR explicitly \
             clone/split the resource via the capability's split combinator."
                .into(),
        ),
    })
}

/// ATS-V-AP-017 — OrphanCapability.
/// Relevant (`@quantity` with at-least-once discipline) capability declared but unused.
pub fn check_orphan_capability(
    shape: &Shape,
    orphans: &[Capability],
) -> Option<AntiPatternViolation> {
    let _ = shape;
    if orphans.is_empty() {
        return None;
    }
    let tags: Vec<&str> = orphans.iter().map(|c| c.tag()).collect();
    Some(AntiPatternViolation {
        code: AntiPatternCode::OrphanCapability,
        severity: Severity::Warning,
        summary: format!(
            "{} relevant capability/ies declared but never used: {}",
            orphans.len(),
            tags.join(", "),
        ),
        human_message: "Relevant capabilities carry an at-least-once contract — the binding \
                        MUST be consumed at least once on every reachable path.  An unused \
                        relevant binding either signals dead code or a stale `requires` \
                        declaration; in both cases the capability surface lies about what the \
                        cog actually needs."
            .to_string(),
        auto_fix_suggestion: Some(
            "Remove the orphan capability from `requires`, or add a body site that consumes it."
                .into(),
        ),
    })
}

/// ATS-V-AP-018 — MissingHandoff.
/// Composition partner needs a capability the cog does not list in `composes_with` handoff.
pub fn check_missing_handoff(
    shape: &Shape,
    gaps: &[(String, Capability)],
) -> Option<AntiPatternViolation> {
    let _ = shape;
    if gaps.is_empty() {
        return None;
    }
    let labels: Vec<String> = gaps
        .iter()
        .map(|(p, c)| format!("{} ← {}", p, c.tag()))
        .collect();
    Some(AntiPatternViolation {
        code: AntiPatternCode::MissingHandoff,
        severity: Severity::Error,
        summary: format!(
            "{} composition handoff gap(s): {}",
            gaps.len(),
            labels.join(", "),
        ),
        human_message: "Composition `A ⊗ B` is well-formed iff `B.requires ⊆ A.exposes`.  \
                        A peer cog requires capabilities the current cog does not expose; the \
                        composition cannot type-check."
            .to_string(),
        auto_fix_suggestion: Some(
            "Add the missing capability to `exposes`, OR remove the peer from `composes_with` \
             and route through an intermediate cog that provides the handoff."
                .into(),
        ),
    })
}

/// ATS-V-AP-019 — FoundationDowngrade.
/// Cog accepts a foundation strictly weaker than its declared one without a bridge.
pub fn check_foundation_downgrade(
    shape: &Shape,
    downgrades: &[(String, Foundation, Foundation)],
) -> Option<AntiPatternViolation> {
    let _ = shape;
    if downgrades.is_empty() {
        return None;
    }
    let labels: Vec<String> = downgrades
        .iter()
        .map(|(p, from, to)| format!("{}: {} → {}", p, from.tag(), to.tag()))
        .collect();
    Some(AntiPatternViolation {
        code: AntiPatternCode::FoundationDowngrade,
        severity: Severity::Error,
        summary: format!(
            "{} foundation downgrade(s) without bridge: {}",
            downgrades.len(),
            labels.join(", "),
        ),
        human_message: "A foundation downgrade — composing with a peer whose foundation is \
                        strictly weaker than yours — silently demotes the cog's load-bearing \
                        proofs from the strong foundation to the weaker one.  Refinement \
                        predicates that hold under HoTT may not hold under MLTT; downgrading \
                        without an explicit bridge invalidates the entire chain."
            .to_string(),
        auto_fix_suggestion: Some(
            "Insert an explicit `@framework(bridge_corpus, ...)` declaration covering the \
             downgrade, or refuse the composition."
                .into(),
        ),
    })
}

/// ATS-V-AP-020 — TimeBoundLeakage.
/// `Capability::TimeBound` used past its declared TTL.
pub fn check_time_bound_leakage(
    shape: &Shape,
    leaks: &[Capability],
) -> Option<AntiPatternViolation> {
    let _ = shape;
    if leaks.is_empty() {
        return None;
    }
    let tags: Vec<&str> = leaks.iter().map(|c| c.tag()).collect();
    Some(AntiPatternViolation {
        code: AntiPatternCode::TimeBoundLeakage,
        severity: Severity::Error,
        summary: format!(
            "{} TimeBound capability/ies leaked past TTL: {}",
            leaks.len(),
            tags.join(", "),
        ),
        human_message: "`Capability::TimeBound { until }` carries an explicit expiry contract.  \
                        Using the capability past its declared TTL is the lifetime equivalent of \
                        a use-after-free — the issuer assumed the right would be voided by the \
                        time the body reached the offending site."
            .to_string(),
        auto_fix_suggestion: Some(
            "Either tighten the TTL to cover the actual usage window, OR factor the late call \
             out into a separate cog that re-acquires a fresh time-bound right."
                .into(),
        ),
    })
}

/// ATS-V-AP-021 — PersistenceMismatch.
/// `Capability::Persist` declared on a non-durable operation.
pub fn check_persistence_mismatch(
    shape: &Shape,
    mismatches: &[(Capability, String)],
) -> Option<AntiPatternViolation> {
    let _ = shape;
    if mismatches.is_empty() {
        return None;
    }
    let labels: Vec<String> = mismatches
        .iter()
        .map(|(c, fn_name)| format!("{}::{}", c.tag(), fn_name))
        .collect();
    Some(AntiPatternViolation {
        code: AntiPatternCode::PersistenceMismatch,
        severity: Severity::Warning,
        summary: format!(
            "{} Persist capability/ies on non-durable ops: {}",
            mismatches.len(),
            labels.join(", "),
        ),
        human_message: "`Capability::Persist { medium }` declares the operation writes to a \
                        durable medium.  When the body inspects to a non-durable operation \
                        (in-memory mutation, ephemeral tx, no fsync), the declaration overstates \
                        the durability guarantee and downstream reasoning depends on a falsehood."
            .to_string(),
        auto_fix_suggestion: Some(
            "Either replace `Persist` with the appropriate non-durable capability \
             (Write/Memory), OR add the durability barrier (fsync/commit/flush) to the body."
                .into(),
        ),
    })
}

/// ATS-V-AP-022 — CapabilityLaundering.
/// Multi-hop privilege escalation chain (Escalate → Persist → Network …).
pub fn check_capability_laundering(
    shape: &Shape,
    chain_length: u32,
) -> Option<AntiPatternViolation> {
    let _ = shape;
    if chain_length < 2 {
        return None;
    }
    Some(AntiPatternViolation {
        code: AntiPatternCode::CapabilityLaundering,
        severity: Severity::Error,
        summary: format!(
            "Privilege-escalation chain of length {} detected",
            chain_length,
        ),
        human_message: "A multi-hop chain that walks privilege upward through intermediate \
                        cogs (Escalate → Persist → Network is the canonical example) is the \
                        capability-system equivalent of money laundering.  The privilege \
                        ultimately exercised exceeds anything any single declaration permits.  \
                        Each hop must individually justify its escalation."
            .to_string(),
        auto_fix_suggestion: Some(
            "Refactor the chain so each hop's escalation is explicit and individually \
             reviewable, OR collapse the chain into a single direct-escalation site that names \
             the final target privilege."
                .into(),
        ),
    })
}

/// ATS-V-AP-023 — FoundationForgery.
/// Declared foundation does NOT match the framework-corpus actually cited.
pub fn check_foundation_forgery(
    shape: &Shape,
    forgeries: &[(Foundation, String)],
) -> Option<AntiPatternViolation> {
    let _ = shape;
    if forgeries.is_empty() {
        return None;
    }
    let labels: Vec<String> = forgeries
        .iter()
        .map(|(f, corpus)| format!("declared {}, cited {}", f.tag(), corpus))
        .collect();
    Some(AntiPatternViolation {
        code: AntiPatternCode::FoundationForgery,
        severity: Severity::Error,
        summary: format!("{} foundation forgery/ies: {}", forgeries.len(), labels.join("; ")),
        human_message: "A cog declaring `foundation: Foundation.X` MUST cite axioms / theorems \
                        that actually live in the X corpus.  A cog declaring HoTT but citing a \
                        ZFC-only theorem is silently importing axioms from the wrong universe — \
                        the proof corpus is locally inconsistent."
            .to_string(),
        auto_fix_suggestion: Some(
            "Either change the declared foundation to match the cited corpus, OR replace the \
             citation with a corresponding theorem from the declared foundation, OR insert a \
             foundation-bridge translating the citation."
                .into(),
        ),
    })
}

/// ATS-V-AP-024 — TransitiveLifecycleRegression.
/// Cog cites a chain that ultimately reaches a strictly-lower-rank artefact.
pub fn check_transitive_lifecycle_regression(
    shape: &Shape,
    chains: &[(String, String, Lifecycle)],
) -> Option<AntiPatternViolation> {
    let self_rank = shape.lifecycle.rank();
    let bad: Vec<_> = chains
        .iter()
        .filter(|(_, _, lc)| lc.rank() < self_rank)
        .collect();
    if bad.is_empty() {
        return None;
    }
    let labels: Vec<String> = bad
        .iter()
        .map(|(via, terminal, lc)| format!("{} → {} ({})", via, terminal, lc.tag()))
        .collect();
    Some(AntiPatternViolation {
        code: AntiPatternCode::TransitiveLifecycleRegression,
        severity: Severity::Error,
        summary: format!(
            "{} transitive lifecycle regression(s): {}",
            bad.len(),
            labels.join("; "),
        ),
        human_message: "AP-009 catches direct citation of a lower-rank artefact.  AP-024 \
                        catches the same defect through transitive chains: a Theorem citing a \
                        Conditional that cites an Interpretation is still a Theorem resting on \
                        an Interpretation, however many hops away."
            .to_string(),
        auto_fix_suggestion: Some(
            "Mature one of the intermediate artefacts to a load-bearing rank, OR retract the \
             dependency that reaches into the low-rank tail."
                .into(),
        ),
    })
}

/// ATS-V-AP-025 — DeclarationDrift.
/// Body-inferred Shape diverges from declared Shape.
pub fn check_declaration_drift(
    shape: &Shape,
    delta: Option<&ShapeDelta>,
) -> Option<AntiPatternViolation> {
    let _ = shape;
    let d = delta?;
    if d.missing_in_declared.is_empty() && d.missing_in_body.is_empty() {
        return None;
    }
    let missing_in_decl: Vec<&str> = d.missing_in_declared.iter().map(|c| c.tag()).collect();
    let missing_in_body: Vec<&str> = d.missing_in_body.iter().map(|c| c.tag()).collect();
    Some(AntiPatternViolation {
        code: AntiPatternCode::DeclarationDrift,
        severity: Severity::Warning,
        summary: format!(
            "Declared Shape diverges from inferred Shape: {} (body-only: {}; declared-only: {})",
            d.summary,
            missing_in_decl.join(", "),
            missing_in_body.join(", "),
        ),
        human_message: "The `@arch_module(...)` declaration MUST faithfully describe what the \
                        body actually does.  A capability the body uses but the declaration \
                        omits is a hidden trust-boundary violation; a capability the declaration \
                        claims but the body never exercises lies to downstream reviewers about \
                        the cog's footprint."
            .to_string(),
        auto_fix_suggestion: Some(
            "Update the `@arch_module(...)` declaration to match the inferred Shape, OR adjust \
             the body to match the declaration."
                .into(),
        ),
    })
}

/// ATS-V-AP-026 — FoundationContentMismatch.
/// Body uses a construct from a foreign foundation without a bridge.
///
/// **Predicate**: foreign foundation `f` is admissible under the
/// cog's declared foundation iff `f` is directly subsumed by the
/// cog's foundation (canonical inclusions: Mltt → Cic, Hott →
/// Cubical, plus identity).  A construct from a foreign foundation
/// not subsumed by the cog's foundation is the architectural
/// equivalent of a type-system escape — the construct's truth
/// values do not transfer.
pub fn check_foundation_content_mismatch(
    shape: &Shape,
    foreign: &[(String, Foundation)],
) -> Option<AntiPatternViolation> {
    let bad: Vec<_> = foreign
        .iter()
        .filter(|(_, f)| !f.directly_subsumed_by(&shape.foundation))
        .collect();
    if bad.is_empty() {
        return None;
    }
    let labels: Vec<String> = bad
        .iter()
        .map(|(c, f)| format!("{}@{}", c, f.tag()))
        .collect();
    Some(AntiPatternViolation {
        code: AntiPatternCode::FoundationContentMismatch,
        severity: Severity::Error,
        summary: format!(
            "{} body construct(s) cite a foreign foundation: {}",
            bad.len(),
            labels.join(", "),
        ),
        human_message: "AP-023 catches forgery at the declaration↔citation level.  AP-026 \
                        catches the same defect at the body level: a HoTT-declared cog whose \
                        body uses a CIC-only inductive eliminator without a bridge is locally \
                        inconsistent regardless of what its `@framework(...)` annotations say."
            .to_string(),
        auto_fix_suggestion: Some(
            "Insert a foundation bridge for the construct, OR rewrite the body using a \
             construct native to the cog's declared foundation."
                .into(),
        ),
    })
}

// =============================================================================
// Red-team closure checks — AT-1, AT-2, AT-3, AT-5
// =============================================================================

/// **AT-1 closure** — Capability ontology completeness.
/// Every `Capability::Custom { tag, .. }` in the cog's exposes/requires
/// must have its `tag` registered in the canonical ontology.
///
/// Empty registry means the registry is unavailable; the check
/// returns `None` rather than false-positive against every Custom
/// capability.  When a registry is supplied, unregistered tags raise
/// the violation regardless of `strict` mode.
pub fn check_capability_ontology_v(
    shape: &Shape,
    registry: &[String],
) -> Option<AntiPatternViolation> {
    if registry.is_empty() {
        return None;
    }
    // Performance: build HashSet over registry once (O(R)) then
    // test each Custom-tag in O(1).  Track unregistered via
    // BTreeSet for stable diagnostic ordering + O(log K) membership
    // (K = number of unique unregistered tags, bounded by Custom-cap
    // count in the cog).
    use std::collections::{BTreeSet, HashSet};
    let registered: HashSet<&str> = registry.iter().map(|s| s.as_str()).collect();
    let mut unregistered: BTreeSet<&str> = BTreeSet::new();
    for cap in shape.exposes.iter().chain(shape.requires.iter()) {
        if let Capability::Custom { tag, .. } = cap {
            if !registered.contains(tag.as_str()) {
                unregistered.insert(tag.as_str());
            }
        }
    }
    if unregistered.is_empty() {
        return None;
    }
    let unregistered: Vec<&str> = unregistered.into_iter().collect();
    Some(AntiPatternViolation {
        code: AntiPatternCode::CapabilityEscalation, // AT-1 surfaces under AP-001 family
        severity: Severity::Error,
        summary: format!(
            "{} Custom capability tag(s) not in ontology registry: {}",
            unregistered.len(),
            unregistered.join(", "),
        ),
        human_message: "Every `Capability.Custom { tag, schema }` MUST appear in the canonical \
                        capability ontology before the cog passes the ATS-V phase.  The parser \
                        fills `schema` with conservative defaults when the source omits fields, \
                        so without a registry check, a cog declaring \
                        `Capability.Custom(\"admin\")` could fabricate an arbitrary \
                        high-privilege capability.  The registry guard closes attack-vector AT-1."
            .to_string(),
        auto_fix_suggestion: Some(
            "Either register the tag in `core.architecture.capability_ontology.ATS_V_CANONICAL_CAPABILITIES`, \
             OR replace the Custom variant with one of the canonical Capability arms."
                .into(),
        ),
    })
}

/// **AT-2 closure** — Theorem implies CVE-closure.
/// `Lifecycle.Theorem(...)` requires full CVE+ regardless of `strict` flag.
///
/// Soft-mode `CveIncomplete` is a warning; AT-2 closure raises this
/// to Error severity for Theorem-status cogs because the missing CVE
/// axes invalidate the load-bearing claim implicit in `[T]` status.
pub fn check_theorem_cve_required_v(shape: &Shape) -> Option<AntiPatternViolation> {
    if !matches!(shape.lifecycle, Lifecycle::Theorem { .. }) {
        return None;
    }
    if shape.cve_closure.is_fully_closed() {
        return None;
    }
    let degree = shape.cve_closure.closure_degree();
    Some(AntiPatternViolation {
        code: AntiPatternCode::CveIncomplete,
        severity: Severity::Error,
        summary: format!(
            "Lifecycle.Theorem with incomplete CVE-closure (degree {}/3)",
            degree,
        ),
        human_message: "`Lifecycle.Theorem(...)` declares a load-bearing, fully-proven artefact.  \
                        By definition this requires the full CVE+ triple: a Constructive witness, \
                        a Verifiable strategy from the @verify ladder, and an Executable \
                        artefact.  A Theorem missing any axis is a load-bearing claim resting on \
                        absent foundations.  The check fires regardless of the `strict` flag — \
                        Theorem status is an unconditional CVE+ commitment.  Closes AT-2."
            .to_string(),
        auto_fix_suggestion: Some(
            "Either complete the CVE-closure axes, OR demote the lifecycle to Conditional / \
             Postulate / Plan / Hypothesis as appropriate."
                .into(),
        ),
    })
}

/// **AT-3 closure** — Yoneda canonical-roster completeness.
/// A YonedaVerdict with `equivalent: true` must span the full
/// canonical 5-roster (EndUser / PeerCog / Stakeholder / Auditor /
/// Adversary).
pub fn check_yoneda_canonical_roster_complete_v(
    shape: &Shape,
    verdicts: &[(String, Vec<String>)],
) -> Option<AntiPatternViolation> {
    let _ = shape;
    use std::collections::HashSet;
    // Canonical roster is small (5) but a HashSet keeps the
    // membership test O(1) instead of O(5·O) per verdict, where
    // O = observers.len().  For verdict-heavy bundles this scales
    // linearly in the total observer count.
    let canonical: HashSet<&str> = ["end_user", "peer_cog", "stakeholder", "auditor", "adversary"]
        .iter()
        .copied()
        .collect();
    let mut bad: Vec<&str> = Vec::new();
    for (label, observers) in verdicts {
        let observed: HashSet<&str> = observers.iter().map(|s| s.as_str()).collect();
        if !canonical.is_subset(&observed) {
            bad.push(label.as_str());
        }
    }
    if bad.is_empty() {
        return None;
    }
    Some(AntiPatternViolation {
        code: AntiPatternCode::YonedaInequivalentRefactor, // AT-3 surfaces under AP-032 family
        severity: Severity::Error,
        summary: format!(
            "{} Yoneda verdict(s) missing canonical observer(s): {}",
            bad.len(),
            bad.join(", "),
        ),
        human_message: "A Yoneda equivalence verdict claiming `equivalent: true` is sound only \
                        when every canonical observer (EndUser, PeerCog, Stakeholder, Auditor, \
                        Adversary) has been queried and agrees.  Verdicts based on a curated \
                        subset cannot fabricate equivalence — Auditor agreement is the strongest \
                        but still necessary, not sufficient.  Closes AT-3."
            .to_string(),
        auto_fix_suggestion: Some(
            "Re-run the Yoneda equivalence check against the full canonical 5-roster supplied \
             by `observer_full_canonical_roster()`."
                .into(),
        ),
    })
}

/// **AT-5 closure** — `consumes` field format validation.
/// Each entry must match `<resource>/<positive_int> <unit>` where
/// unit ∈ {bytes, ops, ms, ns}.
pub fn check_consumes_format_v(shape: &Shape) -> Option<AntiPatternViolation> {
    let valid_units = ["bytes", "ops", "ms", "ns"];
    let mut bad: Vec<&str> = Vec::new();
    for entry in &shape.consumes {
        if !consumes_entry_well_formed(entry, &valid_units) {
            bad.push(entry.as_str());
        }
    }
    if bad.is_empty() {
        return None;
    }
    Some(AntiPatternViolation {
        code: AntiPatternCode::DeclarationDrift, // AT-5 surfaces under AP-025 family
        severity: Severity::Error,
        summary: format!(
            "{} `consumes` entry/ies violate canonical format: {}",
            bad.len(),
            bad.join(", "),
        ),
        human_message: "Every `consumes` entry MUST match the canonical pattern \
                        `<resource>/<positive_int> <unit>` where unit ∈ {bytes, ops, ms, ns}.  \
                        Free-form strings would otherwise pass through to gas-accounting, \
                        diagnostics, and downstream analytics — a vector for injection and \
                        format-confusion attacks.  Closes AT-5."
            .to_string(),
        auto_fix_suggestion: Some(
            "Rewrite each entry to the canonical form, e.g. `randomness/16384 bytes` or \
             `compute/1000000 ops`."
                .into(),
        ),
    })
}

/// Pure helper — returns true iff `entry` matches `<resource>/<positive_int> <unit>`
/// where unit ∈ `valid_units`.  No regex dependency — manual scan.
fn consumes_entry_well_formed(entry: &str, valid_units: &[&str]) -> bool {
    // Form: <resource>/<int> <unit>
    //       ^^^^^^^^ ^^^^^ ^^^^^^^^
    let slash = entry.find('/');
    let space = entry.rfind(' ');
    let (slash, space) = match (slash, space) {
        (Some(s), Some(sp)) if s < sp => (s, sp),
        _ => return false,
    };
    let resource = &entry[..slash];
    let qty = &entry[slash + 1..space];
    let unit = &entry[space + 1..];
    if resource.is_empty() {
        return false;
    }
    // qty must be all-digit, non-empty, no leading zero except "0" itself
    if qty.is_empty() || !qty.chars().all(|c| c.is_ascii_digit()) {
        return false;
    }
    if qty.len() > 1 && qty.starts_with('0') {
        return false;
    }
    // qty must be > 0
    if qty.chars().all(|c| c == '0') {
        return false;
    }
    valid_units.contains(&unit)
}

// =============================================================================
// CVE articulation-hygiene band — check_* implementations (AP-033..039)
// =============================================================================
//
// These operationalise the cve-architecture spec primitives. Each
// check is local to a `Shape` and decidable from the surface
// declarations (no kernel reflection required); the kernel-discharge
// axioms in `core/architecture/anti_patterns.vr` admit the kernel
// intrinsics that combine these into a unified ATS-V phase walker.

/// AP-033 RetractedCitationUse — citing a `[✗]` Retracted artefact
/// from any non-retracted lifecycle. The check enumerates
/// `composes_with` edges and rejects when any cited cog is
/// `Lifecycle::Retracted`. Distinct from AP-009 LifecycleRegression:
/// AP-009 fires on rank regression generally; AP-033 fires
/// specifically on `[✗]` regardless of citing rank.
pub fn check_retracted_citation_use(
    shape: &Shape,
    cited_lifecycles: &[(String, Lifecycle)],
) -> Option<AntiPatternViolation> {
    if matches!(shape.lifecycle, Lifecycle::Retracted { .. }) {
        return None; // [✗] cog citing [✗] is not a defect — chronicle linkage.
    }
    for (cited_name, cited_lc) in cited_lifecycles {
        if matches!(cited_lc, Lifecycle::Retracted { .. }) {
            return Some(AntiPatternViolation {
                code: AntiPatternCode::RetractedCitationUse,
                severity: Severity::Error,
                summary: "AP-033 retracted-citation-use".to_string(),
                human_message: format!(
                    "Citing retracted cog `{}` from active lifecycle. \
                     The retraction reason carries the substantive \
                     content; silent citation defeats the negative-example \
                     role of the audit chronicle (cve-architecture spec §3.5).",
                    cited_name
                ),
                auto_fix_suggestion: Some(format!(
                    "Remove the citation of `{}`, or migrate to its \
                     replacement artefact if one is declared.",
                    cited_name
                )),
            });
        }
    }
    None
}

/// AP-034 HypothesisWithoutMaturationPlan — `[H]` Hypothesis without
/// `@plan(...)` attribute. The kernel parser surfaces the absence
/// of the plan attribute via `ctx.has_plan_attribute`; this check
/// just inspects the lifecycle and the absence flag.
pub fn check_hypothesis_without_maturation_plan(
    shape: &Shape,
    has_plan_attribute: bool,
) -> Option<AntiPatternViolation> {
    if matches!(shape.lifecycle, Lifecycle::Hypothesis { .. }) && !has_plan_attribute {
        return Some(AntiPatternViolation {
            code: AntiPatternCode::HypothesisWithoutMaturationPlan,
            severity: if shape.strict {
                Severity::Error
            } else {
                Severity::Warning
            },
            summary: "AP-034 hypothesis-without-maturation-plan".to_string(),
            human_message:
                "`[H]` Hypothesis without a maturation plan is operationally \
                 equivalent to an `[I]` Interpretation — the missing plan \
                 turns the hypothesis into a hidden CVE-violator \
                 (cve-architecture spec §3.5)."
                    .to_string(),
            auto_fix_suggestion: Some(
                "Add `@plan(target: \"...\", milestones: [...])` to the cog, \
                 or downgrade `Lifecycle.Hypothesis(...)` to `Lifecycle.Interpretation(...)` \
                 with an explicit reason."
                    .to_string(),
            ),
        });
    }
    None
}

/// AP-035 InterpretationInMatureCorpus — `[I]` Interpretation in a
/// strict-mode cog or within a mature corpus boundary.
pub fn check_interpretation_in_mature_corpus(
    shape: &Shape,
    in_mature_corpus: bool,
) -> Option<AntiPatternViolation> {
    if matches!(shape.lifecycle, Lifecycle::Interpretation { .. })
        && (shape.strict || in_mature_corpus)
    {
        return Some(AntiPatternViolation {
            code: AntiPatternCode::InterpretationInMatureCorpus,
            severity: Severity::Error,
            summary: "AP-035 interpretation-in-mature-corpus".to_string(),
            human_message:
                "Mature/strict corpora must contain ZERO `[I]` Interpretation \
                 entries (cve-architecture spec §3.4 + §6.7 L6). The `[I]` \
                 status is the canonical CVE-violator — all three axes \
                 absent and no plan to formalise."
                    .to_string(),
            auto_fix_suggestion: Some(
                "Apply one of three transformations: prove → `[T]`/`[C]`, \
                 downgrade → `[H]` with `@plan(...)`, or remove the cog."
                    .to_string(),
            ),
        });
    }
    None
}

/// AP-036 ObserverImpersonation — observer role mismatches the
/// register of the assertion content. The kernel-side observer
/// dispatcher records the (role, register) pair; this check rejects
/// when they disagree under the L6 register-prohibition rules.
pub fn check_observer_impersonation(
    shape: &Shape,
    role_register_mismatches: &[(String, String)],
) -> Option<AntiPatternViolation> {
    let _ = shape;
    if role_register_mismatches.is_empty() {
        return None;
    }
    let (role, register) = &role_register_mismatches[0];
    Some(AntiPatternViolation {
        code: AntiPatternCode::ObserverImpersonation,
        severity: Severity::Error,
        summary: "AP-036 observer-impersonation".to_string(),
        human_message: format!(
            "Observer role `{}` is making an assertion in register `{}` \
             — a register collision per cve-architecture spec §6.7 L6. \
             Distinct from AP-029 MissedAdjoint: AP-036 fires on \
             audit-chronicle prose where the observer register and the \
             assertion content disagree.",
            role, register
        ),
        auto_fix_suggestion: Some(format!(
            "Either narrow the observer role to one matching `{}`, or \
             qualify the assertion to specify the layer it ranges over.",
            register
        )),
    })
}

/// AP-037 BoundlessAudit — strict-mode audit invocation against a
/// `Shape` with no declared `Purpose`. Per spec §14.6 the audit
/// terminates relative to a declared purpose; without one the audit
/// has no halting criterion.
pub fn check_boundless_audit(shape: &Shape) -> Option<AntiPatternViolation> {
    if !shape.strict {
        return None;
    }
    let has_purpose = shape
        .declarations
        .as_ref()
        .map(|d| d.purpose.is_some())
        .unwrap_or(false);
    if has_purpose {
        return None;
    }
    Some(AntiPatternViolation {
        code: AntiPatternCode::BoundlessAudit,
        severity: Severity::Error,
        summary: "AP-037 boundless-audit".to_string(),
        human_message:
            "Strict-mode audit invocation against a cog with no declared \
             `Purpose` — boundless audit per cve-architecture spec §14.6. \
             The audit has no termination criterion and degenerates into \
             infinite polishing."
                .to_string(),
        auto_fix_suggestion: Some(
            "Add to `@arch_module(...)`: \
             `declarations: ShapeDeclarations { purpose: Some(Purpose { \
             role: \"...\", k_min: ..., v_min: ..., e_min: ... }), ... }`."
                .to_string(),
        ),
    })
}

/// AP-038 ImplicitSubstrate — strict-mode `[T]` Theorem cog without
/// a declared `CognitiveSubstrate`. Per spec §1.5, declaring the
/// substrate is part of operational hygiene.
pub fn check_implicit_substrate(shape: &Shape) -> Option<AntiPatternViolation> {
    if !shape.strict {
        return None;
    }
    if !matches!(shape.lifecycle, Lifecycle::Theorem { .. }) {
        return None;
    }
    let has_substrate = shape
        .declarations
        .as_ref()
        .map(|d| d.substrate.is_some())
        .unwrap_or(false);
    if has_substrate {
        return None;
    }
    Some(AntiPatternViolation {
        code: AntiPatternCode::ImplicitSubstrate,
        severity: Severity::Error,
        summary: "AP-038 implicit-substrate".to_string(),
        human_message:
            "Strict-mode `[T]` Theorem cog without declared cognitive \
             substrate. Per cve-architecture spec §1.5, every architectural \
             law-bearing cog must disclose its operational mode; absence \
             is operationally indistinguishable from a vacuous claim of \
             universality."
                .to_string(),
        auto_fix_suggestion: Some(
            "Add to `@arch_module(...)`: \
             `declarations: ShapeDeclarations { substrate: Some(CognitiveSubstrate.AnalyticDecompositional), ... }`."
                .to_string(),
        ),
    })
}

/// AP-039 AnchoringOverextension — `[T]` Theorem under non-CHL
/// foundation without declared `FormalAnchoring`. Per spec §4.5.
pub fn check_anchoring_overextension(shape: &Shape) -> Option<AntiPatternViolation> {
    if !matches!(shape.lifecycle, Lifecycle::Theorem { .. }) {
        return None;
    }
    let in_chl_domain = matches!(
        shape.foundation,
        Foundation::ZfcTwoInacc
            | Foundation::Cic
            | Foundation::Mltt
            | Foundation::Hott
            | Foundation::Cubical
            | Foundation::Eff
    );
    if in_chl_domain {
        return None;
    }
    let has_anchoring = shape
        .declarations
        .as_ref()
        .map(|d| d.anchoring.is_some())
        .unwrap_or(false);
    if has_anchoring {
        return None;
    }
    Some(AntiPatternViolation {
        code: AntiPatternCode::AnchoringOverextension,
        severity: if shape.strict {
            Severity::Error
        } else {
            Severity::Warning
        },
        summary: "AP-039 anchoring-overextension".to_string(),
        human_message:
            "`[T]` Theorem cog under non-CHL foundation without declared \
             `FormalAnchoring`. Per cve-architecture spec §4.5, the CHL \
             anchoring (logic ↔ types ↔ categories) is the eponym; \
             extending the CVE law to other domains requires explicit \
             declaration of the parallel anchoring tradition."
                .to_string(),
        auto_fix_suggestion: Some(
            "Add to `@arch_module(...)`: \
             `declarations: ShapeDeclarations { anchoring: Some(FormalAnchoring.AutomataTheory /* or appropriate */), ... }`."
                .to_string(),
        ),
    })
}

/// AP-040 SelfReferenceWithoutOperator — self-referential `Shape`
/// pattern without declared `SelfReferenceWitness`.  Closes
/// open invariant R4 from cve/architectural-revisions.md §7.
///
/// Detection rule: a self-X pattern is present iff at least one of
/// the following holds, where `self_path` is the cog's fully-
/// qualified module path:
///
/// 1. `self_path ∈ shape.composes_with` — the cog cites itself
///    in its composition graph (the most common self-X variant).
/// 2. Any capability in `shape.exposes` or `shape.requires` whose
///    target tag string contains the substring `self_path` —
///    the cog exposes/requires a capability targeting its own
///    holon, namespace, or registered resource.
/// 3. `self_path` appears textually in any `Capability::Custom { tag }`
///    declared on `shape.exposes` or `shape.requires` — chain-domain
///    self-reference via `synarc:holon/<self>` or similar
///    `CustomResource(...)` patterns.
///
/// When self-X is present, the check passes iff
/// `shape.declarations.self_reference: Some(witness)`.
/// Absence triggers AP-040 with a remediation pointing at the
/// canonical operator+fixed-point declaration.
///
/// In soft mode the violation is `Warning`; in `shape.strict ==
/// true` it is `Error` and blocks deployment.  Skipped entirely
/// when `self_path` is empty (unit-test mode).
pub fn check_self_reference_without_operator(
    shape: &Shape,
    self_path: &str,
) -> Option<AntiPatternViolation> {
    if self_path.is_empty() {
        return None;
    }

    // (1) Self in composes_with — most common self-X variant.
    let self_in_composes = shape.composes_with.iter().any(|p| p == self_path);

    // (2)+(3) Self mentioned in any capability target.  We pattern-
    // match on the canonical capability variants whose target
    // strings can contain a self-referential path.  The check is
    // intentionally string-level; AP-040 catches bare assertions,
    // not nuanced semantic self-reference.
    let cap_mentions_self = |c: &Capability| -> bool {
        match c {
            Capability::Custom { tag, .. } => tag.contains(self_path),
            Capability::Read { resource } | Capability::Write { resource } => {
                resource_tag_text(resource).contains(self_path)
            }
            _ => false,
        }
    };
    let self_in_exposes = shape.exposes.iter().any(cap_mentions_self);
    let self_in_requires = shape.requires.iter().any(cap_mentions_self);

    let has_self_x = self_in_composes || self_in_exposes || self_in_requires;
    if !has_self_x {
        return None;
    }

    // Self-X present.  Check for declared witness.
    let has_witness = shape
        .declarations
        .as_ref()
        .and_then(|d| d.self_reference.as_ref())
        .is_some();
    if has_witness {
        return None;
    }

    let trigger_text = if self_in_composes {
        "self path appears in `composes_with`"
    } else if self_in_exposes {
        "self path appears in an exposed capability target"
    } else {
        "self path appears in a required capability target"
    };

    Some(AntiPatternViolation {
        code: AntiPatternCode::SelfReferenceWithoutOperator,
        severity: if shape.strict {
            Severity::Error
        } else {
            Severity::Warning
        },
        summary: "AP-040 self-reference-without-operator".to_string(),
        human_message: format!(
            "Cog `{}` exhibits a self-referential `Shape` pattern \
             ({}) but does not declare a `SelfReferenceWitness`. Per \
             cve-architecture spec §16 articulation hygiene, every \
             self-X assertion must be re-articulated as `(operator \
             T_X, fixed point Fix(T_X))` with a cited fixpoint-class \
             theorem (Banach / Tarski / Adamek / custom). A bare \
             self-X assertion is operationally indistinguishable \
             from a Russell-paradox construction.",
            self_path, trigger_text
        ),
        auto_fix_suggestion: Some(
            "Add to `@arch_module(...)`: \
             `declarations: ShapeDeclarations { \
             self_reference: Some(SelfReferenceWitness { \
             operator: \"path.to.operator_cog\", \
             fixed_point: \"path.to.fixed_point_cog\", \
             fixpoint_class: fixpoint_class_banach() \
             /* or fixpoint_class_tarski() / _adamek() / _custom_fixpoint(\"citation\") */ \
             }), .. }`. The operator cog must have lifecycle ≥ \
             Conditional and discharge the cited fixpoint-class \
             obligation."
                .to_string(),
        ),
    })
}

// Helper: extract the textual tag from a `ResourceTag` for AP-040
// substring scanning.
fn resource_tag_text(tag: &ResourceTag) -> &str {
    match tag {
        ResourceTag::Database { name } => name,
        ResourceTag::File { path_pattern } => path_pattern,
        ResourceTag::Memory { region } => region,
        ResourceTag::Config { namespace } => namespace,
        ResourceTag::Logger => "logger",
        ResourceTag::Random => "random",
        ResourceTag::Custom(t) => t.as_str(),
    }
}

// =============================================================================
// Proof-honesty & anti-reward-hacking band — check_* implementations (AP-041..046)
// =============================================================================

/// ATS-V-AP-041 — VacuousContract.
/// Flags contracts, theorems, or axioms whose postcondition is a vacuous
/// tautology (`ensures true`, `x == x`, `x - x == 0`, constant-only tautology),
/// echoes its own precondition (`requires == ensures`), or has explicitly
/// unsatisfiable preconditions (`requires false`, `P && !P`).
pub fn check_vacuous_contract(
    shape: &Shape,
    vacuous_contracts: &[String],
) -> Option<AntiPatternViolation> {
    let _ = shape;
    if vacuous_contracts.is_empty() {
        return None;
    }
    Some(AntiPatternViolation {
        code: AntiPatternCode::VacuousContract,
        severity: Severity::Error,
        summary: format!(
            "{} vacuous or tautological contract(s): {}",
            vacuous_contracts.len(),
            vacuous_contracts.join(", "),
        ),
        human_message: "A contract, theorem, or axiom whose postcondition is trivially true, \
                        merely echoes its own preconditions, or assumes an unsatisfiable \
                        precondition discharges without constraining the implementation."
            .to_string(),
        auto_fix_suggestion: Some(
            "Replace vacuous clauses with a substantive specification relating inputs, \
             pre-state, and outputs, and verify precondition satisfiability."
                .to_string(),
        ),
    })
}

/// ATS-V-AP-042 — SilentAdmitLeak.
/// Flags proof obligations discharged via `admit` or `sorry` without recording
/// proof incompleteness in the verification result or audit surface.
pub fn check_silent_admit_leak(
    shape: &Shape,
    silent_admit_leaks: &[String],
) -> Option<AntiPatternViolation> {
    let _ = shape;
    if silent_admit_leaks.is_empty() {
        return None;
    }
    Some(AntiPatternViolation {
        code: AntiPatternCode::SilentAdmitLeak,
        severity: Severity::Error,
        summary: format!(
            "{} silent admit/sorry leak(s): {}",
            silent_admit_leaks.len(),
            silent_admit_leaks.join(", "),
        ),
        human_message: "An `admit` or `sorry` step closed a proof goal without marking the \
                        proof as incomplete. Every unproven hole must fail closed by default \
                        and be tracked explicitly when development-mode admits are opted in."
            .to_string(),
        auto_fix_suggestion: Some(
            "Complete the proof body without `admit`/`sorry`, or ensure the evaluator runs \
             with `allow_admits = false` and records incomplete goals."
                .to_string(),
        ),
    })
}

/// ATS-V-AP-043 — BareBoolWitnessField.
/// Flags proof or categorical witness structs that carry unchecked `bool`
/// flags (e.g. `has_universal_property: bool`, `is_representable: bool`) as if
/// they were kernel-verified proof terms.
pub fn check_bare_bool_witness_field(
    shape: &Shape,
    bare_bool_witness_fields: &[String],
) -> Option<AntiPatternViolation> {
    let _ = shape;
    if bare_bool_witness_fields.is_empty() {
        return None;
    }
    Some(AntiPatternViolation {
        code: AntiPatternCode::BareBoolWitnessField,
        severity: Severity::Error,
        summary: format!(
            "{} bare-bool witness field(s) used in place of proof terms: {}",
            bare_bool_witness_fields.len(),
            bare_bool_witness_fields.join(", "),
        ),
        human_message: "A bare `bool` field carries no derivation or proof-checking evidence \
                        and can be set to `true` by construction. Witness structures claiming \
                        mechanised proof status must carry kernel-checkable terms or be marked \
                        as `SkeletonOnly`."
            .to_string(),
        auto_fix_suggestion: Some(
            "Replace bare boolean witness fields with a typed kernel proof term, or classify \
             the module honestly as `MechanisationStatus::SkeletonOnly`."
                .to_string(),
        ),
    })
}

/// ATS-V-AP-044 — MissingNonVacuityWitness.
/// Flags specifications, preconditions, or verification gates that lack a
/// non-vacuity witness demonstrating that the stated premises are satisfiable.
pub fn check_missing_non_vacuity_witness(
    shape: &Shape,
    missing_non_vacuity_witnesses: &[String],
) -> Option<AntiPatternViolation> {
    let _ = shape;
    if missing_non_vacuity_witnesses.is_empty() {
        return None;
    }
    Some(AntiPatternViolation {
        code: AntiPatternCode::MissingNonVacuityWitness,
        severity: Severity::Error,
        summary: format!(
            "{} specification(s) missing a non-vacuity witness: {}",
            missing_non_vacuity_witnesses.len(),
            missing_non_vacuity_witnesses.join(", "),
        ),
        human_message: "Without a non-vacuity witness showing that preconditions are jointly \
                        satisfiable, an implication `requires P => ensures Q` may pass purely \
                        because `P` is contradictory."
            .to_string(),
        auto_fix_suggestion: Some(
            "Provide a concrete model or satisfiability check demonstrating that the \
             preconditions admit at least one valid inhabitant."
                .to_string(),
        ),
    })
}

/// ATS-V-AP-045 — UncertifiedBuiltinOrAxiom.
/// Flags builtins, kernel intrinsics, or framework axioms claimed as proof
/// authority without statement-bound kernel verification or replay.
pub fn check_uncertified_builtin_or_axiom(
    shape: &Shape,
    uncertified_builtins_or_axioms: &[String],
) -> Option<AntiPatternViolation> {
    let _ = shape;
    if uncertified_builtins_or_axioms.is_empty() {
        return None;
    }
    Some(AntiPatternViolation {
        code: AntiPatternCode::UncertifiedBuiltinOrAxiom,
        severity: Severity::Error,
        summary: format!(
            "{} uncertified builtin(s) or axiom(s) claimed as proof authority: {}",
            uncertified_builtins_or_axioms.len(),
            uncertified_builtins_or_axioms.join(", "),
        ),
        human_message: "A builtin intrinsic or framework axiom without statement-bound proof \
                        replay cannot discharge an arbitrary proposition as `Evidence::Computed`. \
                        Surface unverified citations explicitly instead of rubber-stamping them."
            .to_string(),
        auto_fix_suggestion: Some(
            "Replay the proof term through `verum_kernel::verify_full`, or record the \
             dependency explicitly as an unverified citation."
                .to_string(),
        ),
    })
}

/// ATS-V-AP-046 — MissingNegativeControl.
/// Flags verification claims, anti-pattern checkers, or test suites that lack
/// a semantic negative control proving the checker actually rejects invalid inputs.
pub fn check_missing_negative_control(
    shape: &Shape,
    missing_negative_controls: &[String],
) -> Option<AntiPatternViolation> {
    let _ = shape;
    if missing_negative_controls.is_empty() {
        return None;
    }
    Some(AntiPatternViolation {
        code: AntiPatternCode::MissingNegativeControl,
        severity: Severity::Error,
        summary: format!(
            "{} verification claim(s) missing a semantic negative control: {}",
            missing_negative_controls.len(),
            missing_negative_controls.join(", "),
        ),
        human_message: "A positive-only test or checker cannot distinguish genuine verification \
                        from a silent-accept stub. Every verification gate must pair positive \
                        controls with semantic negative controls that are demonstrably rejected."
            .to_string(),
        auto_fix_suggestion: Some(
            "Add a falsifying counterexample test asserting that the checker rejects an \
             invalid or vacuous input."
                .to_string(),
        ),
    })
}

/// Walk every canonical anti-pattern check; return all violations.
/// Used by ATS-V phase + audit gate.
pub fn check_all_anti_patterns(
    shape: &Shape,
    ctx: &DiagnosticContext,
) -> Vec<AntiPatternViolation> {
    let mut violations = Vec::new();
    if let Some(v) = check_capability_escalation(shape, &ctx.inferred_used_capabilities) {
        violations.push(v);
    }
    if let Some(v) = check_capability_leak(shape, &ctx.leaked_capabilities) {
        violations.push(v);
    }
    if let Some(v) = check_dependency_cycle(shape, &ctx.cog_name, &ctx.composes_graph) {
        violations.push(v);
    }
    if let Some(v) = check_tier_mixing(shape, &ctx.callee_tiers) {
        violations.push(v);
    }
    if let Some(v) = check_foundation_drift(shape, &ctx.composed_foundations) {
        violations.push(v);
    }
    if let Some(v) = check_register_mixing(shape, &ctx.forbidden_citations) {
        violations.push(v);
    }
    if let Some(v) = check_tx_straddling(shape, &ctx.straddling_txs) {
        violations.push(v);
    }
    if let Some(v) = check_resource_straddling(shape, &ctx.straddling_resources) {
        violations.push(v);
    }
    if let Some(v) = check_lifecycle_regression(shape, &ctx.cited_lifecycles) {
        violations.push(v);
    }
    if let Some(v) = check_cve_incomplete(shape) {
        violations.push(v);
    }
    if let Some(v) = check_stratum_admissible(shape) {
        violations.push(v);
    }
 // ----- MTAC checks — AP-027..032 -----
    if let Some(v) = check_temporal_inconsistency(shape, &ctx.temporal_samples) {
        violations.push(v);
    }
    if let Some(v) = check_counterfactual_brittleness(shape, &ctx.counterfactual_pairs) {
        violations.push(v);
    }
    if let Some(v) = check_missed_adjoint(shape, &ctx.refactorings_without_adjoint) {
        violations.push(v);
    }
    if let Some(v) = check_universal_property_violation(
        shape,
        &ctx.claimed_universal_property,
        &ctx.uniqueness_witness,
    ) {
        violations.push(v);
    }
    if let Some(v) = check_phantom_evolution(shape, &ctx.declared_evolutions) {
        violations.push(v);
    }
    if let Some(v) = check_yoneda_inequivalent_refactor(shape, &ctx.yoneda_observer_diff) {
        violations.push(v);
    }
    // ----- Boundary / lifecycle / capability ontology — AP-012..AP-026 -----
    if let Some(v) = check_invariant_violation(shape, &ctx.boundary_invariant_status) {
        violations.push(v);
    }
    if let Some(v) = check_dangling_message_type(shape, &ctx.dangling_message_types) {
        violations.push(v);
    }
    if let Some(v) = check_unauthenticated_crossing(shape, &ctx.network_boundaries_without_auth) {
        violations.push(v);
    }
    if let Some(v) = check_deterministic_violation(shape, &ctx.deterministic_violations) {
        violations.push(v);
    }
    if let Some(v) = check_capability_duplication(shape, &ctx.linear_capability_duplications) {
        violations.push(v);
    }
    if let Some(v) = check_orphan_capability(shape, &ctx.relevant_capability_orphans) {
        violations.push(v);
    }
    if let Some(v) = check_missing_handoff(shape, &ctx.composition_handoff_gaps) {
        violations.push(v);
    }
    if let Some(v) = check_foundation_downgrade(shape, &ctx.foundation_downgrades) {
        violations.push(v);
    }
    if let Some(v) = check_time_bound_leakage(shape, &ctx.time_bound_leaks) {
        violations.push(v);
    }
    if let Some(v) = check_persistence_mismatch(shape, &ctx.persistence_mismatches) {
        violations.push(v);
    }
    if let Some(v) = check_capability_laundering(shape, ctx.capability_laundering_chain_length) {
        violations.push(v);
    }
    if let Some(v) = check_foundation_forgery(shape, &ctx.foundation_forgeries) {
        violations.push(v);
    }
    if let Some(v) = check_transitive_lifecycle_regression(
        shape,
        &ctx.transitive_lifecycle_regressions,
    ) {
        violations.push(v);
    }
    if let Some(v) = check_declaration_drift(shape, ctx.declaration_drift.as_ref()) {
        violations.push(v);
    }
    if let Some(v) = check_foundation_content_mismatch(shape, &ctx.foreign_foundation_constructs) {
        violations.push(v);
    }
    // ----- Red-team closures — AT-1, AT-2, AT-3, AT-5 -----
    if let Some(v) = check_capability_ontology_v(shape, &ctx.capability_ontology_registry) {
        violations.push(v);
    }
    if let Some(v) = check_theorem_cve_required_v(shape) {
        violations.push(v);
    }
    if let Some(v) = check_yoneda_canonical_roster_complete_v(shape, &ctx.yoneda_verdicts_claimed)
    {
        violations.push(v);
    }
    if let Some(v) = check_consumes_format_v(shape) {
        violations.push(v);
    }
    // ----- CVE articulation-hygiene band — AP-033..039 -----
    if let Some(v) = check_retracted_citation_use(shape, &ctx.cited_lifecycles) {
        violations.push(v);
    }
    if let Some(v) = check_hypothesis_without_maturation_plan(shape, ctx.has_plan_attribute) {
        violations.push(v);
    }
    if let Some(v) = check_interpretation_in_mature_corpus(shape, ctx.in_mature_corpus) {
        violations.push(v);
    }
    if let Some(v) = check_observer_impersonation(shape, &ctx.observer_role_register_mismatches) {
        violations.push(v);
    }
    if let Some(v) = check_boundless_audit(shape) {
        violations.push(v);
    }
    if let Some(v) = check_implicit_substrate(shape) {
        violations.push(v);
    }
    if let Some(v) = check_anchoring_overextension(shape) {
        violations.push(v);
    }
    if let Some(v) = check_self_reference_without_operator(shape, &ctx.self_module_path) {
        violations.push(v);
    }
    // ----- Proof-honesty & anti-reward-hacking band — AP-041..046 -----
    if let Some(v) = check_vacuous_contract(shape, &ctx.vacuous_contracts) {
        violations.push(v);
    }
    if let Some(v) = check_silent_admit_leak(shape, &ctx.silent_admit_leaks) {
        violations.push(v);
    }
    if let Some(v) = check_bare_bool_witness_field(shape, &ctx.bare_bool_witness_fields) {
        violations.push(v);
    }
    if let Some(v) =
        check_missing_non_vacuity_witness(shape, &ctx.missing_non_vacuity_witnesses)
    {
        violations.push(v);
    }
    if let Some(v) =
        check_uncertified_builtin_or_axiom(shape, &ctx.uncertified_builtins_or_axioms)
    {
        violations.push(v);
    }
    if let Some(v) = check_missing_negative_control(shape, &ctx.missing_negative_controls) {
        violations.push(v);
    }
    violations
}

// =============================================================================
// Tests
// =============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arch::*;

    #[test]
    fn anti_pattern_codes_are_distinct() {
        let probes = AntiPatternCode::full_list();
        let codes: std::collections::BTreeSet<_> = probes.iter().map(|c| c.code()).collect();
        assert_eq!(codes.len(), probes.len(), "every anti-pattern must have a distinct code");
        let names: std::collections::BTreeSet<_> = probes.iter().map(|c| c.name()).collect();
        assert_eq!(names.len(), probes.len());
    }

    #[test]
    fn anti_pattern_codes_have_stable_format() {
        for code in AntiPatternCode::full_list() {
            let c = code.code();
            assert!(c.starts_with("ATS-V-AP-"), "code must start with ATS-V-AP-: {}", c);
            assert!(c.len() == "ATS-V-AP-NNN".len(), "code length must match: {}", c);
        }
    }

    #[test]
    fn capability_escalation_detects_undeclared() {
        let mut shape = Shape::default_for_unannotated();
        shape.capability_fields.requires = true;
        shape.requires = vec![Capability::Read {
            resource: ResourceTag::Logger,
        }];
        let inferred_used = vec![
            Capability::Read {
                resource: ResourceTag::Logger,
            }, // OK — declared
            Capability::Write {
                resource: ResourceTag::Logger,
            }, // VIOLATION — not declared
        ];
        let v = check_capability_escalation(&shape, &inferred_used);
        assert!(v.is_some());
        let v = v.unwrap();
        assert_eq!(v.code, AntiPatternCode::CapabilityEscalation);
    }

    #[test]
    fn capability_escalation_passes_when_all_declared() {
        let mut shape = Shape::default_for_unannotated();
        shape.capability_fields.requires = true;
        shape.requires = vec![Capability::Read {
            resource: ResourceTag::Logger,
        }];
        let inferred = vec![Capability::Read {
            resource: ResourceTag::Logger,
        }];
        assert!(check_capability_escalation(&shape, &inferred).is_none());
    }

    #[test]
    fn dependency_cycle_detects_self_reference() {
        let shape = Shape::default_for_unannotated();
        let graph = vec![
            ("A".into(), vec!["B".into()]),
            ("B".into(), vec!["A".into()]),
        ];
        let v = check_dependency_cycle(&shape, "A", &graph);
        assert!(v.is_some());
        assert_eq!(v.unwrap().code, AntiPatternCode::DependencyCycle);
    }

    #[test]
    fn dependency_cycle_passes_acyclic() {
        let shape = Shape::default_for_unannotated();
        let graph = vec![
            ("A".into(), vec!["B".into()]),
            ("B".into(), vec!["C".into()]),
            ("C".into(), vec![]),
        ];
        assert!(check_dependency_cycle(&shape, "A", &graph).is_none());
    }

    #[test]
    fn tier_mixing_detects_incompatible() {
        let mut shape = Shape::default_for_unannotated();
        shape.at_tier = Tier::Aot;
        let callees = vec![("gpu_fn".into(), Tier::Gpu)];
        let v = check_tier_mixing(&shape, &callees);
        assert!(v.is_some());
        assert_eq!(v.unwrap().code, AntiPatternCode::TierMixing);
    }

    #[test]
    fn lifecycle_regression_detects_theorem_to_hypothesis() {
        let mut shape = Shape::default_for_unannotated();
        shape.lifecycle = Lifecycle::Theorem {
            since: "v0.1".into(),
        };
        let cited = vec![(
            "speculative_helper".into(),
            Lifecycle::Hypothesis {
                confidence: ConfidenceLevel::Low,
            },
        )];
        let v = check_lifecycle_regression(&shape, &cited);
        assert!(v.is_some());
        assert_eq!(v.unwrap().code, AntiPatternCode::LifecycleRegression);
    }

    #[test]
    fn lifecycle_regression_passes_theorem_cites_theorem() {
        let mut shape = Shape::default_for_unannotated();
        shape.lifecycle = Lifecycle::Theorem {
            since: "v0.1".into(),
        };
        let cited = vec![(
            "stable_helper".into(),
            Lifecycle::Theorem {
                since: "v0.1".into(),
            },
        )];
        assert!(check_lifecycle_regression(&shape, &cited).is_none());
    }

    #[test]
    fn cve_incomplete_only_in_strict_mode() {
        let mut shape = Shape::default_for_unannotated();
 // Soft mode — no error even with empty CVE.
        assert!(check_cve_incomplete(&shape).is_none());
 // Strict mode — empty CVE is error.
        shape.strict = true;
        let v = check_cve_incomplete(&shape);
        assert!(v.is_some());
        assert_eq!(v.unwrap().code, AntiPatternCode::CveIncomplete);
    }

    #[test]
    fn cve_complete_passes_in_strict_mode() {
        let mut shape = Shape::default_for_unannotated();
        shape.strict = true;
        shape.cve_closure = CveClosure {
            constructive: Some("c".into()),
            verifiable_strategy: Some(VerifyStrategy::Certified),
            executable: Some("e".into()),
        };
        assert!(check_cve_incomplete(&shape).is_none());
    }

    #[test]
    fn stratum_admissible_rejects_l_abs_as_ap_011() {
        let mut shape = Shape::default_for_unannotated();
        shape.stratum = MsfsStratum::LAbs;
        let v = check_stratum_admissible(&shape).expect("LAbs must be flagged");
        // The CODE is part of the contract: AP-011 is the catalog
        // entry whose own doc reads "stratum = LAbs (AFN-T α
        // violation)", and the in-language twin
        // (core/architecture/types.vr) promises exactly this code.
        // This pin exists because the check shipped emitting AP-005
        // FoundationDrift "for now" and nothing noticed (T0834).
        assert_eq!(v.code, AntiPatternCode::AbsoluteBoundaryAttempt);
        assert_eq!(v.severity, Severity::Error);
    }

    #[test]
    fn stratum_admissible_passes_for_canonical_strata() {
        for stratum in [MsfsStratum::LFnd, MsfsStratum::LCls, MsfsStratum::LClsTop] {
            let mut shape = Shape::default_for_unannotated();
            shape.stratum = stratum;
            assert!(
                check_stratum_admissible(&shape).is_none(),
                "stratum {:?} must be admissible",
                stratum,
            );
        }
    }

    #[test]
    fn check_all_returns_empty_on_clean_default_shape() {
        let shape = Shape::default_for_unannotated();
        let ctx = DiagnosticContext::default();
        let violations = check_all_anti_patterns(&shape, &ctx);
 // Default-shape is trivially compliant.
        assert!(violations.is_empty(), "default shape must pass all anti-pattern checks");
    }

    #[test]
    fn violation_to_verdict_carries_code_and_docs_url() {
 // Pin: the canonical Verdict carrier preserves the anti-pattern
 // code + docs URL in metadata, so audit JSON can surface them
 // verbatim per spec §32.4.
        let v = AntiPatternViolation {
            code: AntiPatternCode::CapabilityEscalation,
            severity: Severity::Error,
            summary: "test".into(),
            human_message: "test".into(),
            auto_fix_suggestion: None,
        };
        let verdict = v.into_verdict();
        match verdict {
            crate::verdict::VerificationVerdict::Rejected { method, counterexample } => {
                match method {
                    crate::verdict::DischargeMethod::AtsVAntiPatternCheck { pattern_tag } => {
                        assert_eq!(pattern_tag, "CapabilityEscalation");
                    }
                    _ => panic!("expected AtsVAntiPatternCheck"),
                }
                assert_eq!(counterexample.metadata.get("code").map(String::as_str), Some("ATS-V-AP-001"));
                assert!(counterexample.metadata.contains_key("docs_url"));
            }
            _ => panic!("expected Rejected verdict"),
        }
    }

    #[test]
    fn architectural_pin_first_10_codes_reserved() {
 // Pin: the first 10 anti-patterns claim codes ATS-V-AP-001..010.
 // RFC stability — these never get re-used per spec §29.5.
        let codes: Vec<&str> = AntiPatternCode::full_list().iter().map(|c| c.code()).collect();
        assert_eq!(codes[0], "ATS-V-AP-001");
        assert_eq!(codes[9], "ATS-V-AP-010");
    }

    #[test]
    fn architectural_pin_46_total_codes_reserved() {
        // Catalog completion: 46 canonical patterns total.
        // 32 base + MTAC + 8 CVE-articulation-hygiene (AP-033..AP-040)
        // + 6 proof-honesty & anti-reward-hacking (AP-041..AP-046).
        let codes = AntiPatternCode::full_list();
        assert_eq!(codes.len(), 46);
        assert_eq!(codes[0].code(), "ATS-V-AP-001");
        assert_eq!(codes[31].code(), "ATS-V-AP-032");
        assert_eq!(codes[38].code(), "ATS-V-AP-039");
        assert_eq!(codes[39].code(), "ATS-V-AP-040");
        assert_eq!(codes[40].code(), "ATS-V-AP-041");
        assert_eq!(codes[45].code(), "ATS-V-AP-046");
    }

    #[test]
    fn season_attribution_correct() {
        // Pin: AP-001..010 are Season 1; AP-011..032 are Season 2;
        // AP-033..040 are Season 3 (CVE-AH); AP-041..046 are Season 4 (ProofHonesty).
        for (i, code) in AntiPatternCode::full_list().iter().enumerate() {
            let expected = if i < 10 {
                1
            } else if i < 32 {
                2
            } else if i < 40 {
                3
            } else {
                4
            };
            assert_eq!(
                code.season(),
                expected,
                "AP {} should be Season {}, got {}",
                code.code(),
                expected,
                code.season(),
            );
        }
    }

    #[test]
    fn mtac_patterns_recognised() {
 // Pin: 6 MTAC-specific patterns (AP-027..032) flagged
 // via is_mtac(). Used by audit gate JSON output to
 // separate base catalog from MTAC extensions.
        let mtac_count = AntiPatternCode::full_list()
            .iter()
            .filter(|c| c.is_mtac())
            .count();
        assert_eq!(mtac_count, 6);
        assert!(AntiPatternCode::TemporalInconsistency.is_mtac());
        assert!(AntiPatternCode::YonedaInequivalentRefactor.is_mtac());
        assert!(!AntiPatternCode::CapabilityEscalation.is_mtac());
    }

    #[test]
    fn all_codes_have_distinct_docs_urls() {
        // Pin: every code's docs_url() is distinct. 32 base + 8 CVE-AH + 6 ProofHonesty = 46 total.
        let urls: std::collections::BTreeSet<_> = AntiPatternCode::full_list()
            .iter()
            .map(|c| c.docs_url())
            .collect();
        assert_eq!(urls.len(), 46);
        // Spot-check format — one per published page.
        assert_eq!(
            AntiPatternCode::CapabilityEscalation.docs_url(),
            "https://verum.lang/docs/architecture-types/anti-patterns/classical#ap-001"
        );
        assert_eq!(
            AntiPatternCode::AbsoluteBoundaryAttempt.docs_url(),
            "https://verum.lang/docs/architecture-types/anti-patterns/articulation#ap-011"
        );
        assert_eq!(
            AntiPatternCode::VacuousContract.docs_url(),
            "https://verum.lang/docs/architecture-types/anti-patterns/proof-honesty#ap-041"
        );
        assert_eq!(
            AntiPatternCode::MissingNegativeControl.docs_url(),
            "https://verum.lang/docs/architecture-types/anti-patterns/proof-honesty#ap-046"
        );
        assert_eq!(
            AntiPatternCode::YonedaInequivalentRefactor.docs_url(),
            "https://verum.lang/docs/architecture-types/anti-patterns/mtac#ap-032"
        );
    }

 // =========================================================================
 // MTAC checkers — direct unit pins
 // =========================================================================

 /// Helper: a Decision with name + no chosen value — sufficient
 /// for tests that only inspect the wrapper structure.
    fn dummy_decision(name: &str) -> crate::arch_mtac::Decision {
        crate::arch_mtac::Decision {
            name: name.to_string(),
            options: vec![],
            chosen: None,
            depends_on: vec![],
        }
    }

    #[test]
    fn temporal_inconsistency_detects_foundation_drift() {
        use crate::arch_mtac::TimePoint;
        let mut s_now = Shape::default_for_unannotated();
        s_now.foundation = Foundation::ZfcTwoInacc;
        let mut s_future = Shape::default_for_unannotated();
        s_future.foundation = Foundation::Hott;
        let samples = vec![
            (TimePoint::Now, s_now),
            (TimePoint::Future(2_000_000_000), s_future),
        ];
        let v = check_temporal_inconsistency(&Shape::default_for_unannotated(), &samples);
        assert!(v.is_some());
        assert_eq!(v.unwrap().code, AntiPatternCode::TemporalInconsistency);
    }

    #[test]
    fn temporal_inconsistency_passes_stable_foundation() {
        use crate::arch_mtac::TimePoint;
        let s = Shape::default_for_unannotated();
        let samples = vec![
            (TimePoint::Now, s.clone()),
            (TimePoint::Future(2_000_000_000), s),
        ];
        assert!(
            check_temporal_inconsistency(&Shape::default_for_unannotated(), &samples).is_none()
        );
    }

    #[test]
    fn temporal_inconsistency_no_violation_with_single_sample() {
        use crate::arch_mtac::TimePoint;
        let samples = vec![(TimePoint::Now, Shape::default_for_unannotated())];
        assert!(
            check_temporal_inconsistency(&Shape::default_for_unannotated(), &samples).is_none()
        );
    }

    #[test]
    fn counterfactual_brittleness_detects_missing_invariants() {
        use crate::arch_mtac::CounterfactualPair;
        let pairs = vec![CounterfactualPair {
            name: "db_choice".into(),
            base: dummy_decision("use_pgsql"),
            alternative: dummy_decision("use_sqlite"),
            stability_invariants: vec![], // ← empty → brittle
        }];
        let v = check_counterfactual_brittleness(&Shape::default_for_unannotated(), &pairs);
        assert!(v.is_some());
        assert_eq!(v.unwrap().code, AntiPatternCode::CounterfactualBrittleness);
    }

    #[test]
    fn counterfactual_brittleness_passes_with_invariants() {
        use crate::arch_mtac::{ArchProposition, CounterfactualPair};
        let pairs = vec![CounterfactualPair {
            name: "db_choice".into(),
            base: dummy_decision("use_pgsql"),
            alternative: dummy_decision("use_sqlite"),
            stability_invariants: vec![ArchProposition::PublicApiUnchanged],
        }];
        assert!(
            check_counterfactual_brittleness(&Shape::default_for_unannotated(), &pairs).is_none()
        );
    }

    #[test]
    fn missed_adjoint_detects_irreversible_refactor() {
        let refs = vec!["MergeModulesA_B".into()];
        let v = check_missed_adjoint(&Shape::default_for_unannotated(), &refs);
        assert!(v.is_some());
        assert_eq!(v.unwrap().code, AntiPatternCode::MissedAdjoint);
    }

    #[test]
    fn missed_adjoint_passes_when_no_refactorings() {
        assert!(check_missed_adjoint(&Shape::default_for_unannotated(), &[]).is_none());
    }

    #[test]
    fn universal_property_violation_detects_claim_without_witness() {
        let v = check_universal_property_violation(
            &Shape::default_for_unannotated(),
            &Some("FreeMonoidOnX".into()),
            &None,
        );
        assert!(v.is_some());
        assert_eq!(v.unwrap().code, AntiPatternCode::UniversalPropertyViolation);
    }

    #[test]
    fn universal_property_violation_passes_with_witness() {
        let v = check_universal_property_violation(
            &Shape::default_for_unannotated(),
            &Some("FreeMonoidOnX".into()),
            &Some("uniqueness_proof_thm_4_2".into()),
        );
        assert!(v.is_none());
    }

    #[test]
    fn universal_property_violation_passes_no_claim() {
        let v = check_universal_property_violation(
            &Shape::default_for_unannotated(),
            &None,
            &None,
        );
        assert!(v.is_none());
    }

    #[test]
    fn phantom_evolution_detects_unsat_trigger() {
        use crate::arch_mtac::{
            ArchEvolution, ComplexityClass, Reversibility, TimePoint,
        };
        let evos = vec![ArchEvolution {
            trigger: "never".into(),
            expected_time: TimePoint::Future(2_000_000_000),
            cost_class: ComplexityClass::Linear,
            reversibility: Reversibility::Irreversible,
        }];
        let v = check_phantom_evolution(&Shape::default_for_unannotated(), &evos);
        assert!(v.is_some());
        assert_eq!(v.unwrap().code, AntiPatternCode::PhantomEvolution);
    }

    #[test]
    fn phantom_evolution_passes_with_concrete_trigger() {
        use crate::arch_mtac::{
            ArchEvolution, ComplexityClass, Reversibility, TimePoint,
        };
        let evos = vec![ArchEvolution {
            trigger: "schema_v3 deployed".into(),
            expected_time: TimePoint::Future(2_000_000_000),
            cost_class: ComplexityClass::Linear,
            reversibility: Reversibility::AdjointReversible,
        }];
        assert!(check_phantom_evolution(&Shape::default_for_unannotated(), &evos).is_none());
    }

    #[test]
    fn yoneda_inequivalent_detects_observer_mismatch() {
        use crate::arch_mtac::Observer;
        let diff = vec![
            (
                Observer::EndUser {
                    kind: "default".into(),
                },
                true,
            ),
            (
                Observer::Auditor {
                    audit_kind: "compliance".into(),
                },
                false,
            ), // ← differs under refactor
        ];
        let v = check_yoneda_inequivalent_refactor(&Shape::default_for_unannotated(), &diff);
        assert!(v.is_some());
        assert_eq!(v.unwrap().code, AntiPatternCode::YonedaInequivalentRefactor);
    }

    #[test]
    fn yoneda_inequivalent_passes_when_all_observers_agree() {
        use crate::arch_mtac::Observer;
        let diff = vec![
            (
                Observer::EndUser {
                    kind: "default".into(),
                },
                true,
            ),
            (
                Observer::Auditor {
                    audit_kind: "compliance".into(),
                },
                true,
            ),
            (
                Observer::PeerCog {
                    module_path: "core::base".into(),
                },
                true,
            ),
        ];
        assert!(
            check_yoneda_inequivalent_refactor(&Shape::default_for_unannotated(), &diff).is_none()
        );
    }

    #[test]
    fn check_all_routes_through_mtac_checks() {
 // Pin: check_all_anti_patterns wires the 6 MTAC checks
 // — feed each violation context once and expect the
 // corresponding code to appear in the aggregated list.
        use crate::arch_mtac::{
            ArchEvolution, ComplexityClass, CounterfactualPair, Observer, Reversibility,
            TimePoint,
        };
        let shape = Shape::default_for_unannotated();
        let mut alt = Shape::default_for_unannotated();
        alt.foundation = Foundation::Hott;
        let ctx = DiagnosticContext {
            temporal_samples: vec![
                (TimePoint::Now, shape.clone()),
                (TimePoint::Future(2_000_000_000), alt),
            ],
            counterfactual_pairs: vec![CounterfactualPair {
                name: "any".into(),
                base: dummy_decision("a"),
                alternative: dummy_decision("b"),
                stability_invariants: vec![],
            }],
            refactorings_without_adjoint: vec!["one_way_merge".into()],
            claimed_universal_property: Some("FreeMonad".into()),
            uniqueness_witness: None,
            declared_evolutions: vec![ArchEvolution {
                trigger: String::new(),
                expected_time: TimePoint::Future(2_000_000_000),
                cost_class: ComplexityClass::Linear,
                reversibility: Reversibility::Irreversible,
            }],
            yoneda_observer_diff: vec![(
                Observer::Auditor {
                    audit_kind: "compliance".into(),
                },
                false,
            )],
            ..Default::default()
        };
        let violations = check_all_anti_patterns(&shape, &ctx);
        let codes: std::collections::HashSet<_> =
            violations.iter().map(|v| v.code).collect();
 // Each of the 6 MTAC codes must have surfaced.
        assert!(codes.contains(&AntiPatternCode::TemporalInconsistency));
        assert!(codes.contains(&AntiPatternCode::CounterfactualBrittleness));
        assert!(codes.contains(&AntiPatternCode::MissedAdjoint));
        assert!(codes.contains(&AntiPatternCode::UniversalPropertyViolation));
        assert!(codes.contains(&AntiPatternCode::PhantomEvolution));
        assert!(codes.contains(&AntiPatternCode::YonedaInequivalentRefactor));
    }

    // =============================================================================
    // AP-012..AP-026 — boundary / lifecycle / capability ontology
    // =============================================================================

    #[test]
    fn invariant_violation_fires_on_unpreserved() {
        let shape = Shape::default_for_unannotated();
        let statuses = vec![
            ("front".to_string(), BoundaryInvariant::AllOrNothing, true),
            (
                "back".to_string(),
                BoundaryInvariant::AuthenticatedFirst,
                false,
            ),
        ];
        let v = check_invariant_violation(&shape, &statuses).expect("must fire");
        assert_eq!(v.code, AntiPatternCode::InvariantViolation);
        assert_eq!(v.severity, Severity::Error);
        assert!(v.summary.contains("AuthenticatedFirst"));
    }

    #[test]
    fn invariant_violation_silent_when_all_preserved() {
        let shape = Shape::default_for_unannotated();
        let statuses = vec![("front".to_string(), BoundaryInvariant::AllOrNothing, true)];
        assert!(check_invariant_violation(&shape, &statuses).is_none());
    }

    #[test]
    fn dangling_message_type_fires() {
        let shape = Shape::default_for_unannotated();
        let dangling = vec!["UndeclaredMsg".to_string()];
        let v = check_dangling_message_type(&shape, &dangling).expect("must fire");
        assert_eq!(v.code, AntiPatternCode::DanglingMessageType);
    }

    #[test]
    fn unauthenticated_crossing_fires() {
        let shape = Shape::default_for_unannotated();
        let bad = vec!["public_api".to_string()];
        let v = check_unauthenticated_crossing(&shape, &bad).expect("must fire");
        assert_eq!(v.code, AntiPatternCode::UnauthenticatedCrossing);
        assert_eq!(v.severity, Severity::Error);
    }

    #[test]
    fn deterministic_violation_fires() {
        let shape = Shape::default_for_unannotated();
        let bad = vec![("hash_block".to_string(), "SystemTime::now".to_string())];
        let v = check_deterministic_violation(&shape, &bad).expect("must fire");
        assert_eq!(v.code, AntiPatternCode::DeterministicViolation);
    }

    #[test]
    fn capability_duplication_fires_on_linear_double_use() {
        let shape = Shape::default_for_unannotated();
        let dup = vec![Capability::Read {
            resource: ResourceTag::Logger,
        }];
        let v = check_capability_duplication(&shape, &dup).expect("must fire");
        assert_eq!(v.code, AntiPatternCode::CapabilityDuplication);
    }

    #[test]
    fn orphan_capability_fires_warning() {
        let shape = Shape::default_for_unannotated();
        let orphans = vec![Capability::Write {
            resource: ResourceTag::Memory {
                region: "scratch".into(),
            },
        }];
        let v = check_orphan_capability(&shape, &orphans).expect("must fire");
        assert_eq!(v.code, AntiPatternCode::OrphanCapability);
        assert_eq!(v.severity, Severity::Warning);
    }

    #[test]
    fn missing_handoff_fires() {
        let shape = Shape::default_for_unannotated();
        let gaps = vec![(
            "peer_cog".to_string(),
            Capability::Network {
                protocol: NetProtocol::Tcp,
                direction: NetDirection::Inbound,
            },
        )];
        let v = check_missing_handoff(&shape, &gaps).expect("must fire");
        assert_eq!(v.code, AntiPatternCode::MissingHandoff);
    }

    #[test]
    fn foundation_downgrade_fires() {
        let shape = Shape::default_for_unannotated();
        let downgrades = vec![("peer".to_string(), Foundation::Hott, Foundation::Mltt)];
        let v = check_foundation_downgrade(&shape, &downgrades).expect("must fire");
        assert_eq!(v.code, AntiPatternCode::FoundationDowngrade);
    }

    #[test]
    fn time_bound_leakage_fires() {
        let shape = Shape::default_for_unannotated();
        let leaks = vec![Capability::TimeBound {
            until: ExpirationPolicy::AfterDuration { milliseconds: 1000 },
        }];
        let v = check_time_bound_leakage(&shape, &leaks).expect("must fire");
        assert_eq!(v.code, AntiPatternCode::TimeBoundLeakage);
    }

    #[test]
    fn persistence_mismatch_fires() {
        let shape = Shape::default_for_unannotated();
        let mismatches = vec![(
            Capability::Persist {
                medium: PersistenceMedium::Disk { path: "/tmp/x".into() },
            },
            "ephemeral_op".to_string(),
        )];
        let v = check_persistence_mismatch(&shape, &mismatches).expect("must fire");
        assert_eq!(v.code, AntiPatternCode::PersistenceMismatch);
        assert_eq!(v.severity, Severity::Warning);
    }

    #[test]
    fn capability_laundering_fires_at_chain_length_two() {
        let shape = Shape::default_for_unannotated();
        assert!(check_capability_laundering(&shape, 0).is_none());
        assert!(check_capability_laundering(&shape, 1).is_none());
        let v = check_capability_laundering(&shape, 2).expect("must fire");
        assert_eq!(v.code, AntiPatternCode::CapabilityLaundering);
        assert!(check_capability_laundering(&shape, 5).is_some());
    }

    #[test]
    fn foundation_forgery_fires() {
        let shape = Shape::default_for_unannotated();
        let forgeries = vec![(Foundation::Hott, "zfc_corpus".to_string())];
        let v = check_foundation_forgery(&shape, &forgeries).expect("must fire");
        assert_eq!(v.code, AntiPatternCode::FoundationForgery);
    }

    #[test]
    fn transitive_lifecycle_regression_fires() {
        let mut shape = Shape::default_for_unannotated();
        shape.lifecycle = Lifecycle::Theorem {
            since: "v0.1".into(),
        };
        let chains = vec![(
            "intermediate".to_string(),
            "deep_dep".to_string(),
            Lifecycle::Hypothesis {
                confidence: ConfidenceLevel::Low,
            },
        )];
        let v = check_transitive_lifecycle_regression(&shape, &chains).expect("must fire");
        assert_eq!(v.code, AntiPatternCode::TransitiveLifecycleRegression);
    }

    #[test]
    fn transitive_lifecycle_regression_silent_when_ranks_compatible() {
        let mut shape = Shape::default_for_unannotated();
        shape.lifecycle = Lifecycle::Hypothesis {
            confidence: ConfidenceLevel::Medium,
        };
        let chains = vec![(
            "intermediate".to_string(),
            "deep_dep".to_string(),
            Lifecycle::Theorem {
                since: "v0.1".into(),
            },
        )];
        // Hypothesis citing Theorem is fine — hypothesis < theorem.
        assert!(check_transitive_lifecycle_regression(&shape, &chains).is_none());
    }

    #[test]
    fn declaration_drift_fires() {
        let shape = Shape::default_for_unannotated();
        let delta = ShapeDelta {
            missing_in_declared: vec![Capability::Read {
                resource: ResourceTag::Logger,
            }],
            missing_in_body: vec![],
            summary: "body uses logger".into(),
        };
        let v = check_declaration_drift(&shape, Some(&delta)).expect("must fire");
        assert_eq!(v.code, AntiPatternCode::DeclarationDrift);
        assert_eq!(v.severity, Severity::Warning);
    }

    #[test]
    fn declaration_drift_silent_when_no_diff() {
        let shape = Shape::default_for_unannotated();
        let delta = ShapeDelta {
            missing_in_declared: vec![],
            missing_in_body: vec![],
            summary: "agreed".into(),
        };
        assert!(check_declaration_drift(&shape, Some(&delta)).is_none());
        assert!(check_declaration_drift(&shape, None).is_none());
    }

    #[test]
    fn foundation_content_mismatch_fires_on_foreign_construct() {
        let mut shape = Shape::default_for_unannotated();
        shape.foundation = Foundation::ZfcTwoInacc;
        // Body uses a HoTT construct — different foundation, no canonical inclusion.
        let foreign = vec![("identity_path_eliminator".to_string(), Foundation::Hott)];
        let v = check_foundation_content_mismatch(&shape, &foreign).expect("must fire");
        assert_eq!(v.code, AntiPatternCode::FoundationContentMismatch);
    }

    #[test]
    fn foundation_content_mismatch_silent_when_subsumed() {
        let mut shape = Shape::default_for_unannotated();
        shape.foundation = Foundation::Cic;
        // Body uses MLTT construct — CIC subsumes MLTT, no defect.
        let foreign = vec![("inductive_family".to_string(), Foundation::Mltt)];
        assert!(check_foundation_content_mismatch(&shape, &foreign).is_none());
    }

    // =============================================================================
    // Red-team closure checks — AT-1, AT-2, AT-3, AT-5
    // =============================================================================

    #[test]
    fn capability_ontology_fires_on_unregistered_custom() {
        let mut shape = Shape::default_for_unannotated();
        shape.exposes.push(Capability::Custom {
            tag: "admin_god_mode".into(),
            schema: CapabilitySchema {
                description: "fake".into(),
                transfers_privilege: true,
                subsumed_by: vec![],
            },
        });
        let registry = vec!["logger".to_string(), "metrics".to_string()];
        let v = check_capability_ontology_v(&shape, &registry).expect("AT-1 must fire");
        assert!(v.summary.contains("admin_god_mode"));
        assert_eq!(v.severity, Severity::Error);
    }

    #[test]
    fn capability_ontology_silent_when_registered() {
        let mut shape = Shape::default_for_unannotated();
        shape.exposes.push(Capability::Custom {
            tag: "logger".into(),
            schema: CapabilitySchema {
                description: "ok".into(),
                transfers_privilege: false,
                subsumed_by: vec![],
            },
        });
        let registry = vec!["logger".to_string()];
        assert!(check_capability_ontology_v(&shape, &registry).is_none());
    }

    #[test]
    fn capability_ontology_silent_when_registry_unavailable() {
        // Empty registry → check skipped (no false-positive against
        // every Custom).
        let mut shape = Shape::default_for_unannotated();
        shape.exposes.push(Capability::Custom {
            tag: "anything".into(),
            schema: CapabilitySchema {
                description: "x".into(),
                transfers_privilege: false,
                subsumed_by: vec![],
            },
        });
        assert!(check_capability_ontology_v(&shape, &[]).is_none());
    }

    #[test]
    fn theorem_cve_required_fires_in_soft_mode() {
        let mut shape = Shape::default_for_unannotated();
        shape.lifecycle = Lifecycle::Theorem {
            since: "v1.0".into(),
        };
        // strict = false; CVE-closure empty.  AT-2 says: still fire as Error.
        shape.strict = false;
        let v = check_theorem_cve_required_v(&shape).expect("AT-2 must fire");
        assert_eq!(v.code, AntiPatternCode::CveIncomplete);
        assert_eq!(v.severity, Severity::Error);
    }

    #[test]
    fn theorem_cve_required_silent_when_fully_closed() {
        let mut shape = Shape::default_for_unannotated();
        shape.lifecycle = Lifecycle::Theorem {
            since: "v1.0".into(),
        };
        shape.cve_closure = CveClosure {
            constructive: Some("c".into()),
            verifiable_strategy: Some(VerifyStrategy::Certified),
            executable: Some("e".into()),
        };
        assert!(check_theorem_cve_required_v(&shape).is_none());
    }

    #[test]
    fn theorem_cve_required_silent_for_non_theorem_lifecycle() {
        let mut shape = Shape::default_for_unannotated();
        shape.lifecycle = Lifecycle::Hypothesis {
            confidence: ConfidenceLevel::Low,
        };
        // Even with empty CVE, non-Theorem lifecycle does not fire AT-2.
        assert!(check_theorem_cve_required_v(&shape).is_none());
    }

    #[test]
    fn yoneda_canonical_roster_fires_on_partial_agreement() {
        let shape = Shape::default_for_unannotated();
        let verdicts = vec![(
            "refactor_v1".to_string(),
            // Auditor only — missing the other 4.
            vec!["auditor".to_string()],
        )];
        let v = check_yoneda_canonical_roster_complete_v(&shape, &verdicts)
            .expect("AT-3 must fire");
        assert_eq!(v.code, AntiPatternCode::YonedaInequivalentRefactor);
        assert_eq!(v.severity, Severity::Error);
    }

    #[test]
    fn yoneda_canonical_roster_silent_on_full_5_roster() {
        let shape = Shape::default_for_unannotated();
        let verdicts = vec![(
            "refactor_v1".to_string(),
            vec![
                "end_user".to_string(),
                "peer_cog".to_string(),
                "stakeholder".to_string(),
                "auditor".to_string(),
                "adversary".to_string(),
            ],
        )];
        assert!(check_yoneda_canonical_roster_complete_v(&shape, &verdicts).is_none());
    }

    #[test]
    fn consumes_format_fires_on_malformed() {
        let mut shape = Shape::default_for_unannotated();
        shape.consumes = vec![
            "randomness/16384 bytes".to_string(),
            "'; DROP TABLE--".to_string(),
            "memory/0 bytes".to_string(),
        ];
        let v = check_consumes_format_v(&shape).expect("AT-5 must fire");
        assert_eq!(v.code, AntiPatternCode::DeclarationDrift);
        assert!(v.summary.contains("DROP TABLE"));
    }

    #[test]
    fn consumes_format_silent_on_well_formed() {
        let mut shape = Shape::default_for_unannotated();
        shape.consumes = vec![
            "randomness/16384 bytes".to_string(),
            "compute/1000000 ops".to_string(),
            "latency/500 ms".to_string(),
            "precision/1 ns".to_string(),
        ];
        assert!(check_consumes_format_v(&shape).is_none());
    }

    #[test]
    fn consumes_format_unit_validation() {
        let units = ["bytes", "ops", "ms", "ns"];
        // Unknown unit raises violation
        assert!(!consumes_entry_well_formed("randomness/16384 kilobytes", &units));
        // Missing slash
        assert!(!consumes_entry_well_formed("16384 bytes", &units));
        // Missing space
        assert!(!consumes_entry_well_formed("randomness/16384bytes", &units));
        // Empty resource
        assert!(!consumes_entry_well_formed("/16384 bytes", &units));
        // Leading zero
        assert!(!consumes_entry_well_formed("randomness/0123 bytes", &units));
        // Zero quantity
        assert!(!consumes_entry_well_formed("memory/0 bytes", &units));
        // Well-formed
        assert!(consumes_entry_well_formed("randomness/16384 bytes", &units));
        assert!(consumes_entry_well_formed("compute/1 ops", &units));
    }

    #[test]
    fn check_all_routes_through_red_team_closures() {
        // Compose a Shape that triggers every red-team closure simultaneously.
        let shape = Shape {
            capability_fields: CapabilityFieldPresence::default(),
            exposes: vec![Capability::Custom {
                tag: "unregistered_cap".into(),
                schema: CapabilitySchema {
                    description: "x".into(),
                    transfers_privilege: true,
                    subsumed_by: vec![],
                },
            }],
            requires: vec![],
            preserves: vec![],
            consumes: vec!["bad_format_no_slash".to_string()],
            at_tier: Tier::Aot,
            foundation: Foundation::ZfcTwoInacc,
            stratum: MsfsStratum::LFnd,
            cve_closure: CveClosure {
                constructive: None,
                verifiable_strategy: None,
                executable: None,
            },
            lifecycle: Lifecycle::Theorem {
                since: "v1.0".into(),
            },
            composes_with: vec![],
            strict: false,
            declarations: None,
        };
        let ctx = DiagnosticContext {
            cog_name: "evil".into(),
            capability_ontology_registry: vec!["logger".to_string()],
            yoneda_verdicts_claimed: vec![("partial".to_string(), vec!["auditor".to_string()])],
            ..Default::default()
        };
        let violations = check_all_anti_patterns(&shape, &ctx);
        let codes: std::collections::HashSet<_> = violations.iter().map(|v| v.code).collect();
        // AT-1 (capability ontology) → CapabilityEscalation
        assert!(
            codes.contains(&AntiPatternCode::CapabilityEscalation),
            "AT-1 closure must fire on unregistered Custom tag"
        );
        // AT-2 (theorem requires CVE) → CveIncomplete
        assert!(
            codes.contains(&AntiPatternCode::CveIncomplete),
            "AT-2 closure must fire on Theorem without CVE"
        );
        // AT-3 (yoneda roster) → YonedaInequivalentRefactor
        assert!(
            codes.contains(&AntiPatternCode::YonedaInequivalentRefactor),
            "AT-3 closure must fire on partial Yoneda agreement"
        );
        // AT-5 (consumes format) → DeclarationDrift
        assert!(
            codes.contains(&AntiPatternCode::DeclarationDrift),
            "AT-5 closure must fire on malformed consumes entry"
        );
    }

    // =============================================================
    // Structural pin tests for the AntiPatternCodeMeta consolidation
    // =============================================================

    #[test]
    fn meta_code_format_matches_ordinal_for_every_pattern() {
        // Pin: every pattern's `code` field is exactly
        // `format!("ATS-V-AP-{:03}", ordinal)`. Was previously
        // possible to drift (the `code()` arms and `docs_url()`'s
        // ordinal map were independently hand-maintained).
        for pattern in AntiPatternCode::full_list() {
            let m = pattern.meta();
            let expected = format!("ATS-V-AP-{:03}", m.ordinal);
            assert_eq!(
                m.code, expected,
                "AntiPatternCode::{:?}: meta.code={} but ordinal {} would format as {}",
                pattern, m.code, m.ordinal, expected,
            );
        }
    }

    #[test]
    fn meta_name_matches_variant_identifier_for_every_pattern() {
        // Pin: every pattern's `name` is the variant identifier
        // verbatim (the kernel-side stable name MUST match the
        // Debug-printed enum constructor for grep-ability).
        for pattern in AntiPatternCode::full_list() {
            let m = pattern.meta();
            // Debug for unit variants prints "AntiPatternCode::Variant".
            let dbg = format!("{:?}", pattern);
            assert!(
                dbg.ends_with(m.name),
                "AntiPatternCode::{:?}: meta.name={} doesn't match variant identifier",
                pattern, m.name,
            );
        }
    }

    #[test]
    fn meta_ordinals_partition_1_through_46_uniquely() {
        // Pin: the 46 ordinals are exactly 1..=46, no gaps, no
        // duplicates. Catches both off-by-one mistakes and
        // forgotten-band increments when adding a new pattern.
        let mut seen: Vec<u8> = AntiPatternCode::full_list()
            .iter()
            .map(|p| p.meta().ordinal)
            .collect();
        seen.sort_unstable();
        let expected: Vec<u8> = (1..=46).collect();
        assert_eq!(
            seen, expected,
            "AntiPatternCode ordinals don't form a contiguous 1..=46 partition"
        );
    }

    #[test]
    fn meta_band_ordinal_ranges_match_cohort_definitions() {
        // Pin: every pattern's ordinal lies in the canonical range
        // for its declared band. Adding a new pattern in the wrong
        // band (e.g. assigning ordinal 28 to a CveAh entry) trips
        // here.
        for pattern in AntiPatternCode::full_list() {
            let m = pattern.meta();
            let in_range = match m.band {
                AntiPatternBand::Core => (1..=10).contains(&m.ordinal),
                AntiPatternBand::Base => (11..=26).contains(&m.ordinal),
                AntiPatternBand::Mtac => (27..=32).contains(&m.ordinal),
                AntiPatternBand::CveAh => (33..=40).contains(&m.ordinal),
                AntiPatternBand::ProofHonesty => (41..=46).contains(&m.ordinal),
            };
            assert!(
                in_range,
                "AntiPatternCode::{:?}: ordinal {} doesn't lie in the {:?} band's range",
                pattern, m.ordinal, m.band,
            );
        }
    }

    #[test]
    fn band_predicates_agree_with_meta_band() {
        for pattern in AntiPatternCode::full_list() {
            let band = pattern.meta().band;
            assert_eq!(
                pattern.is_mtac(),
                band == AntiPatternBand::Mtac,
                "is_mtac() drift on {:?}",
                pattern,
            );
            assert_eq!(
                pattern.is_cve_ah(),
                band == AntiPatternBand::CveAh,
                "is_cve_ah() drift on {:?}",
                pattern,
            );
            assert_eq!(
                pattern.is_proof_honesty(),
                band == AntiPatternBand::ProofHonesty,
                "is_proof_honesty() drift on {:?}",
                pattern,
            );
        }
    }

    #[test]
    fn band_seasons_match_canonical_partition() {
        // Pin: Core=>1, Base/Mtac=>2, CveAh=>3, ProofHonesty=>4.
        for pattern in AntiPatternCode::full_list() {
            let band = pattern.meta().band;
            let expected_season = match band {
                AntiPatternBand::Core => 1,
                AntiPatternBand::Base | AntiPatternBand::Mtac => 2,
                AntiPatternBand::CveAh => 3,
                AntiPatternBand::ProofHonesty => 4,
            };
            assert_eq!(
                pattern.season(),
                expected_season,
                "season() drift on {:?} (band {:?})",
                pattern,
                band,
            );
        }
    }

    #[test]
    fn full_list_uniqueness_and_count() {
        // Pin: full_list() has 46 distinct entries. Adding a
        // variant + appending to the array is required; missing
        // either step is caught here.
        let list = AntiPatternCode::full_list();
        assert_eq!(list.len(), 46);
        let unique: std::collections::BTreeSet<_> =
            list.iter().map(|p| p.meta().code).collect();
        assert_eq!(
            unique.len(),
            46,
            "AntiPatternCode::full_list() has duplicate entries"
        );
    }

    #[test]
    fn docs_url_names_the_published_page_for_the_band() {
        for pattern in AntiPatternCode::full_list() {
            let m = pattern.meta();
            let page = match m.band {
                AntiPatternBand::Core => "classical",
                AntiPatternBand::Base | AntiPatternBand::CveAh => "articulation",
                AntiPatternBand::Mtac => "mtac",
                AntiPatternBand::ProofHonesty => "proof-honesty",
            };
            assert_eq!(
                pattern.docs_url(),
                format!(
                    "https://verum.lang/docs/architecture-types/anti-patterns/{page}#ap-{:03}",
                    m.ordinal
                ),
                "docs_url() drift on {:?}",
                pattern,
            );
        }
    }

    #[test]
    fn proof_honesty_band_ap_041_to_046_lookup_descriptions_and_checks() {
        let expected = [
            ("ATS-V-AP-041", AntiPatternCode::VacuousContract),
            ("ATS-V-AP-042", AntiPatternCode::SilentAdmitLeak),
            ("ATS-V-AP-043", AntiPatternCode::BareBoolWitnessField),
            ("ATS-V-AP-044", AntiPatternCode::MissingNonVacuityWitness),
            ("ATS-V-AP-045", AntiPatternCode::UncertifiedBuiltinOrAxiom),
            ("ATS-V-AP-046", AntiPatternCode::MissingNegativeControl),
        ];
        for (code_str, variant) in expected {
            assert_eq!(AntiPatternCode::from_code(code_str), Some(variant));
            assert_eq!(variant.code(), code_str);
            assert!(variant.is_proof_honesty());
            assert_eq!(variant.season(), 4);
            assert!(!variant.description().trim().is_empty());
        }
        assert_eq!(AntiPatternCode::from_code("ATS-V-AP-999"), None);

        // Positive/negative check verification through check_all_anti_patterns.
        let shape = Shape::default_for_unannotated();
        assert!(check_all_anti_patterns(&shape, &DiagnosticContext::default()).is_empty());

        let ctx = DiagnosticContext {
            vacuous_contracts: vec!["thm_true: ensures true".into()],
            silent_admit_leaks: vec!["proof_search::Admit".into()],
            bare_bool_witness_fields: vec!["Truncation::has_universal_property".into()],
            missing_non_vacuity_witnesses: vec!["spec_unsat".into()],
            uncertified_builtins_or_axioms: vec!["kernel_prop_coherence".into()],
            missing_negative_controls: vec!["positive_only_suite".into()],
            ..Default::default()
        };
        let violations = check_all_anti_patterns(&shape, &ctx);
        let codes: std::collections::HashSet<_> = violations.iter().map(|v| v.code).collect();
        for (_, variant) in expected {
            assert!(
                codes.contains(&variant),
                "expected {:?} to fire through check_all_anti_patterns",
                variant
            );
        }
    }
}
