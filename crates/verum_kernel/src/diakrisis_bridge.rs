//! Diakrisis bridge admits — explicit, named axioms that surface
//! the type-theoretic results currently outside the Verum kernel's
//! decidable fragment.
//!
//! This module is the **trusted boundary** for K-Round-Trip's
//! universal canonicalize and quotient / `~_gauge` selection. Each
//! admit names a specific Diakrisis result (paragraph + theorem
//! number) and respects the exact decidability trichotomy of
//! Diakrisis §16 (`16.5`, `16.6`, `16.7`, `16.10`):
//!
//!  * **Decidable strictly on `D_conv` (Definition 16.3a, Theorems
//!    16.5 & 16.10 [C])** — finite presentations equipped with ground
//!    equations (congruence closure) or a pre-supplied finite
//!    confluent and Noetherian TRS, a finite syntactic skeleton
//!    `Syn_fin(α)` (bounded Karoubi envelope), and a finite
//!    enumerable gauge orbit `Orb_D(α)`.
//!  * **Semi-decidable (`Σ₁`) in general (Theorem 16.6 [T·L3])** —
//!    for recursively axiomatized R-S presentations outside `D_conv`,
//!    `~_gauge` equivalence can only be certified by verifying an
//!    explicit finite equivalence witness.
//!  * **Undecidable in general (Theorem 16.7 [T·L3])** — general
//!    `~_gauge` equivalence (isomorphism / Morita-equivalence) is
//!    algorithmically **undecidable** already for finitely
//!    axiomatized theories (reduction from Novikov–Boone 1955 /
//!    Adian–Rabin 1955/1958 for finitely presented groups). There is
//!    NO decidable canonical-representative selector for arbitrary
//!    `Quotient(base, equiv)` presentations.
//!
//! # Why bridge admits, not silent assumptions
//!
//! Pre-V2 the round-trip rule had a single error variant
//! (`KernelError::RoundTripFailed`) that fired whenever the
//! decidable fragment couldn't admit a pair. Calls into the universal
//! algorithm were either rejected or had to be discharged by an ad-hoc
//! `@framework(...)` axiom citation in user code. V2 closes this gap
//! by making the dependency explicit at the kernel surface:
//!
//!  * `BridgeId::ConfluenceOfModalRewrite` — Diakrisis Theorem 16.10
//!    (with Theorem 16.5) confluence and canonicalization of the
//!    `(Box / Diamond / Shape / Flat / Sharp)` modal rewrite system
//!    on the convergent fragment `D_conv`.
//!
//!  * `BridgeId::QuotientCanonicalRepresentative` — Diakrisis
//!    Theorem 16.5 / Theorem 16.10 decidable canonical-representative
//!    selector for `Quotient(base, equiv)`, **strictly gated to the
//!    convergent fragment `D_conv`** (Definition 16.3a). Rejects
//!    general finitely axiomatized or R-S quotients because Theorem
//!    16.7 proves general `~_gauge` is undecidable.
//!
//!  * `BridgeId::GeneralGaugeEquivalenceWitness` — Diakrisis
//!    Theorem 16.7 (undecidability lower bound for general `~_gauge`)
//!    paired with Theorem 16.6 (`Σ₁` verification of an explicit
//!    equivalence witness). Outside `D_conv`, callers must supply a
//!    validated [`GaugeEquivalenceWitness`].
//!
//!  * `BridgeId::CohesiveAdjunctionUnitCounit` — Diakrisis Theorem
//!    14.3 unit/counit naturality for the `(∫ ⊣ ♭ ⊣ ♯)` cohesive
//!    adjunction triple. Required for `Flat(Sharp(x))` collapse
//!    under the right adjoint side.
//!
//!  * `BridgeId::EpsMuTauWitness` — Diakrisis Proposition 5.1 [C] /
//!    MSFS `(O-AC2)` / Axiom A-3 `σ_α / π_α` `τ`-witness construction
//!    for non-identity `K-Eps-Mu` squares.
//!
//! Each admit records a [`BridgeAdmit`] in a returned [`BridgeAudit`]
//! trail so downstream audit reporters (`verum audit --proof-honesty`)
//! enumerate every bridge-admit usage.

use thiserror::Error;
use verum_common::{Heap, List, Text};

use crate::CoreTerm;
use crate::support::definitional_eq;

/// Algorithmic decidability regime of a Diakrisis bridge obligation
/// (Diakrisis §16 trichotomy: Theorems 16.5/16.10 vs 16.6/16.7).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DecidabilityRegime {
    /// Decidable strictly inside the convergent fragment `D_conv`
    /// (Diakrisis Definition 16.3a, Theorems 16.5 & 16.10 [C]).
    DecidableOnDConv,
    /// Algorithmically undecidable in general (Diakrisis Theorem 16.7 [T·L3],
    /// Novikov–Boone / Adian–Rabin); at most `Σ₁` semi-decidable via
    /// verification of an explicit equivalence witness (Theorem 16.6 [T·L3]).
    UndecidableRequiresWitness,
    /// Conditional / preprint-blocked structural axiom outside the
    /// §16 gauge-decidability trichotomy.
    ConditionalAxiom,
}

/// Identifies a specific Diakrisis result that the kernel admits
/// rather than re-derives. Each variant names the exact theorem
/// citation and decidability regime so external auditors can
/// cross-reference without conflating undecidable general `~_gauge`
/// (`16.7`) with `D_conv`-restricted decidability (`16.5` / `16.10`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BridgeId {
    /// Diakrisis Theorem 16.10 (with Theorem 16.5) — confluence and
    /// round-trip canonicalization of the `(Box / Diamond / Shape /
    /// Flat / Sharp)` modal rewrite system **restricted to the
    /// convergent fragment `D_conv`** (Definition 16.3a).
    ConfluenceOfModalRewrite,

    /// Diakrisis Theorem 16.5 / Theorem 16.10 — decidable
    /// canonical-representative selector for `Quotient(base, equiv)`
    /// **strictly gated to the convergent fragment `D_conv`**
    /// (Definition 16.3a).
    ///
    /// Note: this MUST NOT cite Theorem 16.7, which proves the
    /// opposite — that general `~_gauge` equivalence is undecidable
    /// even for finitely axiomatized theories. Outside `D_conv`, use
    /// [`Self::GeneralGaugeEquivalenceWitness`] with an explicit
    /// witness.
    QuotientCanonicalRepresentative,

    /// Diakrisis Theorem 16.7 (undecidability of general `~_gauge`
    /// equivalence via Novikov–Boone / Adian–Rabin) + Theorem 16.6
    /// (`Σ₁` semi-decidable verification of finite equivalence
    /// certificates). Used outside `D_conv` ONLY when an explicit
    /// [`GaugeEquivalenceWitness`] is supplied and validated.
    GeneralGaugeEquivalenceWitness,

    /// Diakrisis Theorem 14.3 — unit/counit naturality for the
    /// `(∫ ⊣ ♭ ⊣ ♯)` cohesive adjunction triple. Required for
    /// `Flat(Sharp(x))` and `Sharp(Flat(x))` collapse on the
    /// appropriate adjunction side.
    CohesiveAdjunctionUnitCounit,

    /// Diakrisis Proposition 5.1 [C] / MSFS `(O-AC2)` / Axiom A-3 —
    /// `σ_α / π_α` `τ`-witness for non-identity `K-Eps-Mu` naturality
    /// squares.
    EpsMuTauWitness,

    /// Diakrisis Lemma 131.L4 — extended Drake reflection beyond
    /// the Theorem 134.T tight `κ_2` bound. K-Universe-Ascent invokes
    /// this admit for `κ_n → κ_n` stabilisation at `n ≥ 3` (arbitrary
    /// inaccessible tier) and for multi-step ascents (`κ_s → κ_t` with
    /// `t > s+1`).
    DrakeReflectionExtended,
}

impl BridgeId {
    /// Stable string identifier used for audit-report serialization.
    pub fn as_audit_str(self) -> &'static str {
        match self {
            Self::ConfluenceOfModalRewrite => "diakrisis-16.10",
            Self::QuotientCanonicalRepresentative => "diakrisis-16.10-dconv",
            Self::GeneralGaugeEquivalenceWitness => "diakrisis-16.7-witness",
            Self::CohesiveAdjunctionUnitCounit => "diakrisis-14.3",
            Self::EpsMuTauWitness => "diakrisis-A-3",
            Self::DrakeReflectionExtended => "diakrisis-131.L4",
        }
    }

    /// Algorithmic decidability regime of this bridge obligation.
    pub fn decidability_regime(self) -> DecidabilityRegime {
        match self {
            Self::ConfluenceOfModalRewrite | Self::QuotientCanonicalRepresentative => {
                DecidabilityRegime::DecidableOnDConv
            }
            Self::GeneralGaugeEquivalenceWitness => DecidabilityRegime::UndecidableRequiresWitness,
            Self::CohesiveAdjunctionUnitCounit
            | Self::EpsMuTauWitness
            | Self::DrakeReflectionExtended => DecidabilityRegime::ConditionalAxiom,
        }
    }

    /// Human-readable description of what the bridge admits.
    pub fn description(self) -> &'static str {
        match self {
            Self::ConfluenceOfModalRewrite => {
                "round-trip canonicalization and modal rewrite confluence on D_conv (Diakrisis Thm 16.5 / 16.10)"
            }
            Self::QuotientCanonicalRepresentative => {
                "decidable canonical-representative selector for Quotient(base, equiv) restricted to D_conv (Diakrisis Thm 16.5 / 16.10)"
            }
            Self::GeneralGaugeEquivalenceWitness => {
                "explicit-witness ~_gauge equivalence outside D_conv (undecidable per Diakrisis Thm 16.7; Σ₁ witness per Thm 16.6)"
            }
            Self::CohesiveAdjunctionUnitCounit => {
                "unit/counit naturality for the cohesive triple adjunction (∫ ⊣ ♭ ⊣ ♯)"
            }
            Self::EpsMuTauWitness => {
                "σ_α / π_α τ-witness for K-Eps-Mu naturality (Diakrisis Prop 5.1 [C] / A-3)"
            }
            Self::DrakeReflectionExtended => "extended Drake reflection beyond κ_2 (Lemma 131.L4)",
        }
    }
}

/// Equational / rewriting presentation class of a quotient relation,
/// separating the decidable convergent fragment `D_conv` (Diakrisis
/// Definition 16.3a, Theorems 16.5 & 16.10) from general finitely
/// axiomatized / R-S presentations where `~_gauge` is undecidable
/// (Diakrisis Theorem 16.7).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EquationalPresentation {
    /// Finite set of ground identities (decidable via congruence
    /// closure, Nieuwenhuis–Oliveras 2007). Admissible in `D_conv`.
    GroundCongruenceClosure {
        /// Finite list of non-empty ground equation identifiers.
        ground_equations: List<Text>,
    },
    /// Pre-supplied finite confluent and Noetherian (terminating)
    /// term-rewriting system (TRS). Admissible in `D_conv` only when
    /// oriented rules, a confluence certificate, and a well-founded
    /// termination measure are all explicitly supplied.
    ConvergentTrs {
        /// Non-empty finite list of oriented rewrite rule names.
        rule_names: List<Text>,
        /// Non-empty confluence certificate (e.g. Newman's lemma +
        /// critical-pair joinability witness).
        confluence_certificate: Text,
        /// Non-empty well-founded termination order / measure
        /// (e.g. `"KBO"` / `"RPO"` / explicit weight bound).
        termination_measure: Text,
    },
    /// Arbitrary finitely axiomatized theory or R-S extension (for
    /// example, a finitely presented group `⟨X | R⟩`). **Outside
    /// `D_conv`**: general `~_gauge` equivalence is algorithmically
    /// undecidable (Diakrisis Theorem 16.7, Novikov–Boone /
    /// Adian–Rabin).
    GeneralFinitelyAxiomatized {
        /// Human-readable name of the finite presentation.
        presentation_name: Text,
    },
    /// Arbitrary recursively enumerable R-S axiomatization. **Outside
    /// `D_conv`**: undecidable (Theorem 16.7), at most `Σ₁`
    /// semi-decidable via explicit witnesses (Theorem 16.6).
    RecursivelyEnumerable,
}

/// Membership certificate for the convergent decidable fragment
/// `D_conv` (Diakrisis Definition 16.3a).
///
/// Decidable canonical-representative selection and round-trip
/// verification (Diakrisis Theorems 16.5 & 16.10) are permitted
/// **only** when all three Definition 16.3a preconditions hold:
///
/// 1. `presentation` is `GroundCongruenceClosure` or a certified
///    `ConvergentTrs` (never `GeneralFinitelyAxiomatized` or
///    `RecursivelyEnumerable`, which are undecidable by Theorem 16.7).
/// 2. `finite_skeleton_objects` is a non-empty finite object skeleton
///    for `Syn_fin(α)` (yielding a constructively finite Karoubi
///    envelope).
/// 3. `gauge_orbit_bound` is a positive finite upper bound on the
///    enumerable admissible gauge orbit `|Orb_D(α)|`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConvergentFragmentCert {
    /// Equational / rewriting presentation of the quotient relation.
    pub presentation: EquationalPresentation,
    /// Non-empty finite syntactic skeleton object names for `Syn_fin(α)`.
    pub finite_skeleton_objects: List<Text>,
    /// Positive finite upper bound on the enumerable gauge orbit
    /// `|Orb_D(α)|` (`0` indicates an uncertified / unbounded orbit).
    pub gauge_orbit_bound: usize,
}

impl ConvergentFragmentCert {
    /// Validate all three Definition 16.3a `D_conv` preconditions.
    /// Rejects general finitely axiomatized and R-S presentations
    /// with [`QuotientSelectionError::UndecidableOutsideDConv`]
    /// citing Diakrisis Theorem 16.7.
    pub fn validate(&self) -> Result<(), QuotientSelectionError> {
        match &self.presentation {
            EquationalPresentation::GroundCongruenceClosure { ground_equations } => {
                if ground_equations.iter().any(|eq| eq.trim().is_empty()) {
                    return Err(QuotientSelectionError::InvalidDConvCertificate {
                        reason: Text::from("ground_equations contains an empty equation label"),
                    });
                }
            }
            EquationalPresentation::ConvergentTrs {
                rule_names,
                confluence_certificate,
                termination_measure,
            } => {
                if rule_names.is_empty() || rule_names.iter().any(|r| r.trim().is_empty()) {
                    return Err(QuotientSelectionError::InvalidDConvCertificate {
                        reason: Text::from(
                            "ConvergentTrs requires a non-empty list of named rewrite rules",
                        ),
                    });
                }
                if confluence_certificate.trim().is_empty() {
                    return Err(QuotientSelectionError::InvalidDConvCertificate {
                        reason: Text::from(
                            "ConvergentTrs requires a non-empty confluence certificate",
                        ),
                    });
                }
                if termination_measure.trim().is_empty() {
                    return Err(QuotientSelectionError::InvalidDConvCertificate {
                        reason: Text::from(
                            "ConvergentTrs requires a non-empty well-founded termination measure",
                        ),
                    });
                }
            }
            EquationalPresentation::GeneralFinitelyAxiomatized { presentation_name } => {
                let label = if presentation_name.trim().is_empty() {
                    Text::from("general finitely axiomatized presentation")
                } else {
                    presentation_name.clone()
                };
                return Err(QuotientSelectionError::UndecidableOutsideDConv {
                    presentation: label,
                });
            }
            EquationalPresentation::RecursivelyEnumerable => {
                return Err(QuotientSelectionError::UndecidableOutsideDConv {
                    presentation: Text::from("recursively enumerable R-S presentation"),
                });
            }
        }

        if self.finite_skeleton_objects.is_empty()
            || self
                .finite_skeleton_objects
                .iter()
                .any(|obj| obj.trim().is_empty())
        {
            return Err(QuotientSelectionError::InvalidDConvCertificate {
                reason: Text::from(
                    "Definition 16.3a requires a non-empty finite syntactic skeleton Syn_fin(α)",
                ),
            });
        }

        if self.gauge_orbit_bound == 0 {
            return Err(QuotientSelectionError::InvalidDConvCertificate {
                reason: Text::from(
                    "Definition 16.3a requires a positive finite gauge orbit bound |Orb_D(α)| > 0",
                ),
            });
        }

        Ok(())
    }
}

/// Explicit finite equivalence witness certifying `lhs ~_gauge rhs`
/// outside the decidable fragment `D_conv` (Diakrisis Theorem 16.6
/// `Σ₁` certificate verification, respecting the Theorem 16.7
/// undecidability lower bound).
///
/// Because general `~_gauge` is algorithmically undecidable even for
/// finitely axiomatized theories (Theorem 16.7), the kernel refuses
/// decidable canonical selection outside `D_conv` and requires an
/// explicit mutual-equivalence witness pinned to `(lhs, rhs)`.
#[derive(Debug, Clone, PartialEq)]
pub struct GaugeEquivalenceWitness {
    /// Source representative / presentation `α₁`.
    pub lhs: CoreTerm,
    /// Target representative / presentation `α₂`.
    pub rhs: CoreTerm,
    /// Concrete forward equivalence / mutual-interpretation morphism.
    pub forward_morphism: CoreTerm,
    /// Concrete inverse equivalence / mutual-interpretation morphism.
    pub inverse_morphism: CoreTerm,
    /// Invertible 2-cell witness for `inverse ∘ forward ≃ id_lhs`.
    pub left_round_trip_cell: CoreTerm,
    /// Invertible 2-cell witness for `forward ∘ inverse ≃ id_rhs`.
    pub right_round_trip_cell: CoreTerm,
}

fn is_blank_var(term: &CoreTerm) -> bool {
    matches!(term, CoreTerm::Var(name) if name.trim().is_empty())
}

impl GaugeEquivalenceWitness {
    /// Validate that this explicit `~_gauge` witness genuinely targets
    /// `(lhs, rhs)` and carries non-degenerate morphism and 2-cell
    /// witness terms.
    pub fn validate_for(
        &self,
        lhs: &CoreTerm,
        rhs: &CoreTerm,
    ) -> Result<(), QuotientSelectionError> {
        let lhs_matches = &self.lhs == lhs || definitional_eq(&self.lhs, lhs);
        let rhs_matches = &self.rhs == rhs || definitional_eq(&self.rhs, rhs);
        if !lhs_matches || !rhs_matches {
            return Err(QuotientSelectionError::InvalidGaugeWitness {
                reason: Text::from(
                    "witness endpoints (lhs, rhs) do not match the queried quotient pair",
                ),
            });
        }

        if is_blank_var(&self.forward_morphism) || is_blank_var(&self.inverse_morphism) {
            return Err(QuotientSelectionError::InvalidGaugeWitness {
                reason: Text::from("forward_morphism and inverse_morphism must be non-empty terms"),
            });
        }

        if is_blank_var(&self.left_round_trip_cell) || is_blank_var(&self.right_round_trip_cell) {
            return Err(QuotientSelectionError::InvalidGaugeWitness {
                reason: Text::from(
                    "left_round_trip_cell and right_round_trip_cell must be non-empty witness terms",
                ),
            });
        }

        // A PathTy is a type formation, not an inhabitant / 2-cell witness.
        if matches!(self.left_round_trip_cell, CoreTerm::PathTy { .. })
            || matches!(self.right_round_trip_cell, CoreTerm::PathTy { .. })
        {
            return Err(QuotientSelectionError::InvalidGaugeWitness {
                reason: Text::from(
                    "round-trip 2-cell witness cannot be an unproved PathTy type formation",
                ),
            });
        }

        // If a reflexivity witness is supplied for a round-trip 2-cell,
        // verify it actually witnesses the corresponding endpoint (or
        // the round-trip composite applied to that endpoint).
        if let CoreTerm::Refl(inner) = &self.left_round_trip_cell {
            let round_trip_lhs = CoreTerm::App(
                Heap::new(self.inverse_morphism.clone()),
                Heap::new(CoreTerm::App(
                    Heap::new(self.forward_morphism.clone()),
                    Heap::new(lhs.clone()),
                )),
            );
            let valid = inner.as_ref() == lhs
                || definitional_eq(inner.as_ref(), lhs)
                || definitional_eq(inner.as_ref(), &round_trip_lhs);
            if !valid {
                return Err(QuotientSelectionError::InvalidGaugeWitness {
                    reason: Text::from(
                        "left_round_trip_cell Refl(_) does not witness lhs or inverse(forward(lhs))",
                    ),
                });
            }
        }

        if let CoreTerm::Refl(inner) = &self.right_round_trip_cell {
            let round_trip_rhs = CoreTerm::App(
                Heap::new(self.forward_morphism.clone()),
                Heap::new(CoreTerm::App(
                    Heap::new(self.inverse_morphism.clone()),
                    Heap::new(rhs.clone()),
                )),
            );
            let valid = inner.as_ref() == rhs
                || definitional_eq(inner.as_ref(), rhs)
                || definitional_eq(inner.as_ref(), &round_trip_rhs);
            if !valid {
                return Err(QuotientSelectionError::InvalidGaugeWitness {
                    reason: Text::from(
                        "right_round_trip_cell Refl(_) does not witness rhs or forward(inverse(rhs))",
                    ),
                });
            }
        }

        Ok(())
    }
}

/// Gated selection policy for quotient / `~_gauge` equivalence
/// (Diakrisis Theorems 16.5, 16.6, 16.7, 16.10).
#[derive(Debug, Clone, PartialEq)]
pub enum QuotientSelectionGate {
    /// Decidable canonical-representative selection **strictly gated
    /// to the convergent fragment `D_conv`** (Diakrisis Definition
    /// 16.3a, Theorems 16.5 & 16.10).
    ConvergentDConv(ConvergentFragmentCert),
    /// General `~_gauge` equivalence outside `D_conv` (undecidable
    /// per Diakrisis Theorem 16.7): requires an explicit finite
    /// equivalence witness verified under Theorem 16.6 (`Σ₁`).
    ExplicitGaugeWitness(GaugeEquivalenceWitness),
}

/// Rejection reasons for gated quotient / `~_gauge` selection.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum QuotientSelectionError {
    /// General `~_gauge` equivalence outside `D_conv` is
    /// algorithmically undecidable (Diakrisis Theorem 16.7,
    /// Novikov–Boone / Adian–Rabin) and cannot use decidable
    /// canonical-representative selection.
    #[error(
        "diakrisis-16.7: general ~_gauge quotient selection for '{presentation}' is \
         algorithmically undecidable outside D_conv; supply a ConvergentFragmentCert \
         (Thm 16.5/16.10) or an explicit GaugeEquivalenceWitness (Thm 16.6)"
    )]
    UndecidableOutsideDConv {
        /// Description of the rejected non-`D_conv` presentation.
        presentation: Text,
    },
    /// Claimed `D_conv` certificate failed one of Definition 16.3a's
    /// three algorithmic preconditions.
    #[error("diakrisis-16.10: invalid D_conv membership certificate: {reason}")]
    InvalidDConvCertificate {
        /// Which Definition 16.3a precondition failed.
        reason: Text,
    },
    /// Supplied explicit `~_gauge` equivalence witness is malformed
    /// or does not match the queried `(lhs, rhs)` pair.
    #[error("diakrisis-16.6/16.7: invalid explicit ~_gauge equivalence witness: {reason}")]
    InvalidGaugeWitness {
        /// Concrete witness validation failure.
        reason: Text,
    },
}

/// Verify membership in the convergent decidable fragment `D_conv`
/// (Diakrisis Definition 16.3a, Theorems 16.5 & 16.10).
pub fn check_d_conv_membership(
    cert: &ConvergentFragmentCert,
) -> Result<(), QuotientSelectionError> {
    cert.validate()
}

/// One bridge-admit invocation. Captured by the canonicalize
/// algorithm so audit walkers can enumerate every reliance on a
/// preprint-blocked result.
#[derive(Debug, Clone, PartialEq)]
pub struct BridgeAdmit {
    /// Which result was admitted.
    pub bridge: BridgeId,
    /// Human-readable callsite context.
    pub context: Text,
}

/// Audit trail for a canonicalize / round-trip run. Empty trail means
/// the algorithm completed entirely within the decidable
/// fragment; non-empty trail means the universal path admitted
/// at least one preprint-blocked claim.
#[derive(Debug, Clone, Default)]
pub struct BridgeAudit {
    admits: Vec<BridgeAdmit>,
}

impl BridgeAudit {
    /// Construct an empty `BridgeAudit` — no recorded admits.
    pub fn new() -> Self {
        Self { admits: Vec::new() }
    }

    /// Record a bridge admit. Idempotent on (bridge, context) pairs
    /// — the same bridge invoked from the same callsite logs once.
    pub fn record(&mut self, bridge: BridgeId, context: impl Into<Text>) {
        let ctx = context.into();
        if !self
            .admits
            .iter()
            .any(|a| a.bridge == bridge && a.context == ctx)
        {
            self.admits.push(BridgeAdmit {
                bridge,
                context: ctx,
            });
        }
    }

    /// All admits in insertion order.
    pub fn admits(&self) -> &[BridgeAdmit] {
        &self.admits
    }

    /// True iff the audit trail is empty — the algorithm completed
    /// without invoking any bridge admit.
    pub fn is_decidable(&self) -> bool {
        self.admits.is_empty()
    }

    /// Stable, sorted, deduplicated list of bridge IDs invoked.
    /// Used by audit reports.
    pub fn bridges(&self) -> List<&'static str> {
        let mut names: Vec<&'static str> = self
            .admits
            .iter()
            .map(|a| a.bridge.as_audit_str())
            .collect();
        names.sort();
        names.dedup();
        let mut out = List::new();
        for n in names {
            out.push(n);
        }
        out
    }
}

/// Bridge invocation: confluence of modal rewrites. Admits without
/// re-deriving — V3 will replace this with a structural algorithm.
///
/// Returns the LHS unchanged (the bridge does not perform any
/// reduction; it is purely an audit-recording hook). Callers that
/// need the modal subterm normalized should still apply the
/// rewrites before invoking the bridge.
pub fn admit_confluence_of_modal_rewrite(
    audit: &mut BridgeAudit,
    context: impl Into<Text>,
    term: &CoreTerm,
) -> CoreTerm {
    audit.record(BridgeId::ConfluenceOfModalRewrite, context);
    term.clone()
}

/// Bridge invocation: decidable quotient canonical-representative
/// selection **strictly gated to the convergent fragment `D_conv`**
/// (Diakrisis Definition 16.3a, Theorems 16.5 & 16.10).
///
/// Rejects general finitely axiomatized or R-S presentations with
/// [`QuotientSelectionError::UndecidableOutsideDConv`] (Theorem 16.7:
/// general `~_gauge` is undecidable via Novikov–Boone / Adian–Rabin)
/// without mutating `audit`.
pub fn admit_quotient_canonical_representative(
    audit: &mut BridgeAudit,
    context: impl Into<Text>,
    term: &CoreTerm,
    d_conv: &ConvergentFragmentCert,
) -> Result<CoreTerm, QuotientSelectionError> {
    d_conv.validate()?;
    audit.record(BridgeId::QuotientCanonicalRepresentative, context);
    Ok(term.clone())
}

/// Bridge invocation: general `~_gauge` quotient equivalence outside
/// `D_conv` (undecidable per Diakrisis Theorem 16.7), gated on an
/// explicit finite equivalence witness verified under Theorem 16.6
/// (`Σ₁`).
///
/// Rejects malformed or endpoint-mismatched witnesses without
/// mutating `audit`.
pub fn admit_general_gauge_equivalence_with_witness(
    audit: &mut BridgeAudit,
    context: impl Into<Text>,
    lhs: &CoreTerm,
    rhs: &CoreTerm,
    witness: &GaugeEquivalenceWitness,
) -> Result<CoreTerm, QuotientSelectionError> {
    witness.validate_for(lhs, rhs)?;
    audit.record(BridgeId::GeneralGaugeEquivalenceWitness, context);
    Ok(lhs.clone())
}

/// Unified gated quotient / `~_gauge` selection entry point enforcing
/// the Diakrisis §16 decidability boundary:
///
/// * [`QuotientSelectionGate::ConvergentDConv`] — validates all three
///   Definition 16.3a `D_conv` preconditions and records
///   [`BridgeId::QuotientCanonicalRepresentative`] (Theorems 16.5 / 16.10).
/// * [`QuotientSelectionGate::ExplicitGaugeWitness`] — validates the
///   explicit finite witness for `(lhs, rhs)` and records
///   [`BridgeId::GeneralGaugeEquivalenceWitness`] (Theorem 16.6 witness
///   respecting the Theorem 16.7 undecidability lower bound).
///
/// On rejection, `audit` is left untouched.
pub fn select_quotient_representative(
    audit: &mut BridgeAudit,
    context: impl Into<Text>,
    lhs: &CoreTerm,
    rhs: &CoreTerm,
    gate: &QuotientSelectionGate,
) -> Result<CoreTerm, QuotientSelectionError> {
    match gate {
        QuotientSelectionGate::ConvergentDConv(cert) => {
            admit_quotient_canonical_representative(audit, context, lhs, cert)
        }
        QuotientSelectionGate::ExplicitGaugeWitness(witness) => {
            admit_general_gauge_equivalence_with_witness(audit, context, lhs, rhs, witness)
        }
    }
}

/// Bridge invocation: cohesive adjunction unit/counit naturality.
pub fn admit_cohesive_adjunction_unit_counit(
    audit: &mut BridgeAudit,
    context: impl Into<Text>,
    term: &CoreTerm,
) -> CoreTerm {
    audit.record(BridgeId::CohesiveAdjunctionUnitCounit, context);
    term.clone()
}

/// Bridge invocation: K-Eps-Mu σ_α / π_α τ-witness construction.
/// Used by the audit-recording `check_eps_mu_coherence_v3_final`
/// facade when necessary gates pass without an in-kernel proof,
/// explicitly surfacing the Diakrisis Prop 5.1 [C] / MSFS `(O-AC2)` /
/// A-3 axiom dependency.
pub fn admit_eps_mu_tau_witness(
    audit: &mut BridgeAudit,
    context: impl Into<Text>,
    term: &CoreTerm,
) -> CoreTerm {
    audit.record(BridgeId::EpsMuTauWitness, context);
    term.clone()
}

/// Bridge invocation: extended Drake reflection beyond the κ_2
/// tight-bound terminus (Diakrisis Lemma 131.L4).
///
/// K-Universe-Ascent invokes this when verifying ascents that
/// reach an inaccessible κ_n with n ≥ 3, or that span more than
/// one tier in a single step (κ_s → κ_t with t > s+1).
pub fn admit_drake_reflection_extended(audit: &mut BridgeAudit, context: impl Into<Text>) {
    audit.record(BridgeId::DrakeReflectionExtended, context);
}

#[cfg(test)]
mod tests {
    use super::*;

    fn var(name: &str) -> CoreTerm {
        CoreTerm::Var(Text::from(name))
    }

    fn valid_ground_d_conv() -> ConvergentFragmentCert {
        let mut eqs = List::new();
        eqs.push(Text::from("eq_ab"));
        let mut skel = List::new();
        skel.push(Text::from("Ob0"));
        ConvergentFragmentCert {
            presentation: EquationalPresentation::GroundCongruenceClosure {
                ground_equations: eqs,
            },
            finite_skeleton_objects: skel,
            gauge_orbit_bound: 4,
        }
    }

    fn valid_trs_d_conv() -> ConvergentFragmentCert {
        let mut rules = List::new();
        rules.push(Text::from("box_idem"));
        let mut skel = List::new();
        skel.push(Text::from("ModalObj"));
        ConvergentFragmentCert {
            presentation: EquationalPresentation::ConvergentTrs {
                rule_names: rules,
                confluence_certificate: Text::from("Newman-critical-pairs-joinable"),
                termination_measure: Text::from("KBO-strict-subterm"),
            },
            finite_skeleton_objects: skel,
            gauge_orbit_bound: 2,
        }
    }

    fn valid_gauge_witness(lhs: &CoreTerm, rhs: &CoreTerm) -> GaugeEquivalenceWitness {
        GaugeEquivalenceWitness {
            lhs: lhs.clone(),
            rhs: rhs.clone(),
            forward_morphism: var("phi_fwd"),
            inverse_morphism: var("phi_inv"),
            left_round_trip_cell: var("eta_iso"),
            right_round_trip_cell: var("eps_iso"),
        }
    }

    #[test]
    fn audit_starts_decidable() {
        let a = BridgeAudit::new();
        assert!(a.is_decidable());
        assert!(a.admits().is_empty());
    }

    #[test]
    fn record_appends_bridge_admit() {
        let mut a = BridgeAudit::new();
        a.record(BridgeId::ConfluenceOfModalRewrite, "callsite-A");
        assert!(!a.is_decidable());
        assert_eq!(a.admits().len(), 1);
        assert_eq!(a.admits()[0].bridge, BridgeId::ConfluenceOfModalRewrite);
        assert_eq!(a.admits()[0].context.as_str(), "callsite-A");
    }

    #[test]
    fn record_dedups_same_bridge_same_context() {
        let mut a = BridgeAudit::new();
        a.record(BridgeId::ConfluenceOfModalRewrite, "callsite-A");
        a.record(BridgeId::ConfluenceOfModalRewrite, "callsite-A");
        assert_eq!(a.admits().len(), 1, "duplicates must collapse");
    }

    #[test]
    fn record_keeps_distinct_contexts() {
        let mut a = BridgeAudit::new();
        a.record(BridgeId::ConfluenceOfModalRewrite, "callsite-A");
        a.record(BridgeId::ConfluenceOfModalRewrite, "callsite-B");
        assert_eq!(a.admits().len(), 2, "different contexts must both record");
    }

    #[test]
    fn record_keeps_distinct_bridges() {
        let mut a = BridgeAudit::new();
        a.record(BridgeId::ConfluenceOfModalRewrite, "x");
        a.record(BridgeId::QuotientCanonicalRepresentative, "x");
        a.record(BridgeId::GeneralGaugeEquivalenceWitness, "x");
        a.record(BridgeId::CohesiveAdjunctionUnitCounit, "x");
        assert_eq!(a.admits().len(), 4);
    }

    #[test]
    fn bridges_returns_sorted_dedup() {
        let mut a = BridgeAudit::new();
        a.record(BridgeId::QuotientCanonicalRepresentative, "x");
        a.record(BridgeId::ConfluenceOfModalRewrite, "y");
        a.record(BridgeId::ConfluenceOfModalRewrite, "z");
        let bridges = a.bridges();
        let names: List<&str> = bridges.iter().copied().collect();
        assert_eq!(names.len(), 2, "two distinct bridges expected");
        assert!(names.contains(&"diakrisis-16.10"));
        assert!(names.contains(&"diakrisis-16.10-dconv"));
    }

    #[test]
    fn admit_helpers_record_and_return_term_unchanged() {
        let mut a = BridgeAudit::new();
        let term = var("foo");
        let out = admit_confluence_of_modal_rewrite(&mut a, "ctx", &term);
        assert_eq!(out, term, "bridge admits must not mutate term");
        assert_eq!(a.admits().len(), 1);

        let d_conv = valid_ground_d_conv();
        let out2 = admit_quotient_canonical_representative(&mut a, "ctx", &term, &d_conv)
            .expect("valid D_conv certificate must admit quotient canonical selector");
        assert_eq!(out2, term);
        assert_eq!(a.admits().len(), 2);

        let out3 = admit_cohesive_adjunction_unit_counit(&mut a, "ctx", &term);
        assert_eq!(out3, term);
        assert_eq!(a.admits().len(), 3);
    }

    #[test]
    fn bridge_id_audit_str_separates_16_10_dconv_from_16_7_undecidability() {
        // Theorem 16.10 / 16.5 covers decidable D_conv canonicalization and
        // quotient selection; Theorem 16.7 proves general ~_gauge is
        // undecidable (witness required per Theorem 16.6).
        assert_eq!(
            BridgeId::ConfluenceOfModalRewrite.as_audit_str(),
            "diakrisis-16.10"
        );
        assert_eq!(
            BridgeId::QuotientCanonicalRepresentative.as_audit_str(),
            "diakrisis-16.10-dconv"
        );
        assert_eq!(
            BridgeId::GeneralGaugeEquivalenceWitness.as_audit_str(),
            "diakrisis-16.7-witness"
        );
        assert_eq!(
            BridgeId::CohesiveAdjunctionUnitCounit.as_audit_str(),
            "diakrisis-14.3"
        );
        assert_eq!(BridgeId::EpsMuTauWitness.as_audit_str(), "diakrisis-A-3");
        assert_eq!(
            BridgeId::DrakeReflectionExtended.as_audit_str(),
            "diakrisis-131.L4"
        );
    }

    #[test]
    fn bridge_id_decidability_regimes_respect_diakrisis_section_16() {
        assert_eq!(
            BridgeId::ConfluenceOfModalRewrite.decidability_regime(),
            DecidabilityRegime::DecidableOnDConv
        );
        assert_eq!(
            BridgeId::QuotientCanonicalRepresentative.decidability_regime(),
            DecidabilityRegime::DecidableOnDConv
        );
        assert_eq!(
            BridgeId::GeneralGaugeEquivalenceWitness.decidability_regime(),
            DecidabilityRegime::UndecidableRequiresWitness
        );
        assert_eq!(
            BridgeId::CohesiveAdjunctionUnitCounit.decidability_regime(),
            DecidabilityRegime::ConditionalAxiom
        );
        assert_eq!(
            BridgeId::EpsMuTauWitness.decidability_regime(),
            DecidabilityRegime::ConditionalAxiom
        );
        assert_eq!(
            BridgeId::DrakeReflectionExtended.decidability_regime(),
            DecidabilityRegime::ConditionalAxiom
        );
    }

    #[test]
    fn bridge_id_descriptions_mention_diakrisis_terms() {
        assert!(
            BridgeId::ConfluenceOfModalRewrite
                .description()
                .contains("D_conv")
        );
        assert!(
            BridgeId::ConfluenceOfModalRewrite
                .description()
                .contains("modal")
        );
        assert!(
            BridgeId::QuotientCanonicalRepresentative
                .description()
                .contains("Quotient")
        );
        assert!(
            BridgeId::QuotientCanonicalRepresentative
                .description()
                .contains("D_conv")
        );
        assert!(
            BridgeId::GeneralGaugeEquivalenceWitness
                .description()
                .contains("16.7")
        );
        assert!(
            BridgeId::GeneralGaugeEquivalenceWitness
                .description()
                .contains("undecidable")
        );
        assert!(
            BridgeId::CohesiveAdjunctionUnitCounit
                .description()
                .contains("cohesive")
        );
        assert!(
            BridgeId::EpsMuTauWitness
                .description()
                .contains("τ-witness")
        );
        assert!(
            BridgeId::DrakeReflectionExtended
                .description()
                .contains("Drake")
        );
    }

    // -------------------------------------------------------------------------
    // Positive + negative control tests: Theorem 16.7 vs Theorem 16.10 (D_conv)
    // -------------------------------------------------------------------------

    #[test]
    fn quotient_selection_accepts_ground_congruence_closure_in_d_conv() {
        let mut audit = BridgeAudit::new();
        let lhs = var("rep1");
        let rhs = var("rep2");
        let gate = QuotientSelectionGate::ConvergentDConv(valid_ground_d_conv());
        let selected = select_quotient_representative(&mut audit, "dconv-ground", &lhs, &rhs, &gate)
            .expect("ground congruence closure in D_conv must be admitted under Thm 16.5/16.10");
        assert_eq!(selected, lhs);
        assert_eq!(audit.admits().len(), 1);
        assert_eq!(
            audit.admits()[0].bridge,
            BridgeId::QuotientCanonicalRepresentative
        );
    }

    #[test]
    fn quotient_selection_accepts_certified_convergent_trs_in_d_conv() {
        let mut audit = BridgeAudit::new();
        let lhs = var("t1");
        let rhs = var("t2");
        let gate = QuotientSelectionGate::ConvergentDConv(valid_trs_d_conv());
        let selected = select_quotient_representative(&mut audit, "dconv-trs", &lhs, &rhs, &gate)
            .expect("certified confluent Noetherian TRS in D_conv must be admitted");
        assert_eq!(selected, lhs);
        assert_eq!(audit.admits().len(), 1);
        assert_eq!(
            audit.admits()[0].bridge,
            BridgeId::QuotientCanonicalRepresentative
        );
    }

    #[test]
    fn negative_control_general_finitely_axiomatized_group_rejected_under_thm_16_7() {
        // Diakrisis Theorem 16.7 (Novikov–Boone / Adian–Rabin): general
        // finitely axiomatized theories (e.g. a finitely presented group
        // <X | R>) have UNDECIDABLE ~_gauge equivalence and MUST be
        // rejected from decidable D_conv selection!
        let mut audit = BridgeAudit::new();
        let mut skel = List::new();
        skel.push(Text::from("G"));
        let bad_cert = ConvergentFragmentCert {
            presentation: EquationalPresentation::GeneralFinitelyAxiomatized {
                presentation_name: Text::from("Novikov-Boone finitely presented group <X|R>"),
            },
            finite_skeleton_objects: skel,
            gauge_orbit_bound: 1,
        };
        let gate = QuotientSelectionGate::ConvergentDConv(bad_cert);
        let err = select_quotient_representative(
            &mut audit,
            "novikov-boone",
            &var("w1"),
            &var("w2"),
            &gate,
        )
        .expect_err("general finitely axiomatized presentation must be rejected per Thm 16.7");
        assert!(
            matches!(err, QuotientSelectionError::UndecidableOutsideDConv { .. }),
            "expected UndecidableOutsideDConv, got {:?}",
            err
        );
        assert!(
            err.to_string().contains("16.7"),
            "diagnostic must cite Diakrisis Theorem 16.7: {}",
            err
        );
        assert!(
            audit.is_decidable(),
            "rejected selection must not record a bridge admit"
        );
    }

    #[test]
    fn negative_control_recursively_enumerable_rs_rejected_from_d_conv() {
        let mut audit = BridgeAudit::new();
        let mut skel = List::new();
        skel.push(Text::from("RS"));
        let bad_cert = ConvergentFragmentCert {
            presentation: EquationalPresentation::RecursivelyEnumerable,
            finite_skeleton_objects: skel,
            gauge_orbit_bound: 2,
        };
        let err =
            admit_quotient_canonical_representative(&mut audit, "rs-general", &var("a"), &bad_cert)
                .expect_err("recursively enumerable R-S presentation is outside D_conv");
        assert!(matches!(
            err,
            QuotientSelectionError::UndecidableOutsideDConv { .. }
        ));
        assert!(audit.is_decidable());
    }

    #[test]
    fn negative_control_d_conv_rejects_missing_confluence_or_termination_or_orbit() {
        let mut rules = List::new();
        rules.push(Text::from("r1"));
        let mut skel = List::new();
        skel.push(Text::from("Ob"));

        // Missing confluence certificate
        let no_conf = ConvergentFragmentCert {
            presentation: EquationalPresentation::ConvergentTrs {
                rule_names: rules.clone(),
                confluence_certificate: Text::from("   "),
                termination_measure: Text::from("KBO"),
            },
            finite_skeleton_objects: skel.clone(),
            gauge_orbit_bound: 2,
        };
        assert!(matches!(
            check_d_conv_membership(&no_conf),
            Err(QuotientSelectionError::InvalidDConvCertificate { .. })
        ));

        // Missing termination measure
        let no_term = ConvergentFragmentCert {
            presentation: EquationalPresentation::ConvergentTrs {
                rule_names: rules,
                confluence_certificate: Text::from("Newman"),
                termination_measure: Text::from(""),
            },
            finite_skeleton_objects: skel.clone(),
            gauge_orbit_bound: 2,
        };
        assert!(matches!(
            check_d_conv_membership(&no_term),
            Err(QuotientSelectionError::InvalidDConvCertificate { .. })
        ));

        // Zero / unbounded gauge orbit
        let zero_orbit = ConvergentFragmentCert {
            presentation: EquationalPresentation::GroundCongruenceClosure {
                ground_equations: List::new(),
            },
            finite_skeleton_objects: skel,
            gauge_orbit_bound: 0,
        };
        assert!(matches!(
            check_d_conv_membership(&zero_orbit),
            Err(QuotientSelectionError::InvalidDConvCertificate { .. })
        ));

        // Empty finite skeleton
        let empty_skel = ConvergentFragmentCert {
            presentation: EquationalPresentation::GroundCongruenceClosure {
                ground_equations: List::new(),
            },
            finite_skeleton_objects: List::new(),
            gauge_orbit_bound: 1,
        };
        assert!(matches!(
            check_d_conv_membership(&empty_skel),
            Err(QuotientSelectionError::InvalidDConvCertificate { .. })
        ));
    }

    #[test]
    fn general_gauge_equivalence_accepted_only_with_valid_explicit_witness() {
        // Outside D_conv (undecidable per Theorem 16.7), equivalence is
        // certified ONLY when an explicit finite equivalence witness is
        // supplied (Theorem 16.6 Σ₁ witness verification).
        let mut audit = BridgeAudit::new();
        let lhs = var("G1");
        let rhs = var("G2");
        let witness = valid_gauge_witness(&lhs, &rhs);
        let gate = QuotientSelectionGate::ExplicitGaugeWitness(witness);
        let out = select_quotient_representative(&mut audit, "general-witness", &lhs, &rhs, &gate)
            .expect("valid explicit ~_gauge witness must be accepted under Thm 16.6/16.7");
        assert_eq!(out, lhs);
        assert_eq!(audit.admits().len(), 1);
        assert_eq!(
            audit.admits()[0].bridge,
            BridgeId::GeneralGaugeEquivalenceWitness
        );
    }

    #[test]
    fn negative_control_general_gauge_rejects_mismatched_or_forged_witness() {
        let mut audit = BridgeAudit::new();
        let lhs = var("G1");
        let rhs = var("G2");

        // Witness built for DIFFERENT endpoints (G1, G3) must not apply to (G1, G2).
        let wrong_endpoints = valid_gauge_witness(&lhs, &var("G3"));
        let err = admit_general_gauge_equivalence_with_witness(
            &mut audit,
            "mismatch",
            &lhs,
            &rhs,
            &wrong_endpoints,
        )
        .expect_err("witness for mismatched endpoints must be rejected");
        assert!(matches!(
            err,
            QuotientSelectionError::InvalidGaugeWitness { .. }
        ));
        assert!(audit.is_decidable());

        // Blank morphism variable must be rejected.
        let mut blank_morph = valid_gauge_witness(&lhs, &rhs);
        blank_morph.forward_morphism = var("   ");
        assert!(matches!(
            admit_general_gauge_equivalence_with_witness(
                &mut audit,
                "blank-morph",
                &lhs,
                &rhs,
                &blank_morph,
            ),
            Err(QuotientSelectionError::InvalidGaugeWitness { .. })
        ));

        // PathTy (type formation, not proof term) as round-trip cell must be rejected.
        let mut path_ty_cell = valid_gauge_witness(&lhs, &rhs);
        path_ty_cell.left_round_trip_cell = CoreTerm::PathTy {
            carrier: Heap::new(var("A")),
            lhs: Heap::new(lhs.clone()),
            rhs: Heap::new(lhs.clone()),
        };
        assert!(matches!(
            admit_general_gauge_equivalence_with_witness(
                &mut audit,
                "pathty-as-witness",
                &lhs,
                &rhs,
                &path_ty_cell,
            ),
            Err(QuotientSelectionError::InvalidGaugeWitness { .. })
        ));

        // Forged Refl(unrelated) cell must be rejected.
        let mut forged_refl = valid_gauge_witness(&lhs, &rhs);
        forged_refl.left_round_trip_cell = CoreTerm::Refl(Heap::new(var("unrelated")));
        assert!(matches!(
            admit_general_gauge_equivalence_with_witness(
                &mut audit,
                "forged-refl",
                &lhs,
                &rhs,
                &forged_refl,
            ),
            Err(QuotientSelectionError::InvalidGaugeWitness { .. })
        ));
        assert!(audit.is_decidable());
    }

    #[test]
    fn admit_drake_reflection_extended_records() {
        let mut a = BridgeAudit::new();
        admit_drake_reflection_extended(&mut a, "K-Universe-Ascent V2 callsite");
        assert_eq!(a.admits().len(), 1);
        assert_eq!(a.admits()[0].bridge, BridgeId::DrakeReflectionExtended);
    }

    #[test]
    fn admit_eps_mu_tau_witness_records_and_returns_unchanged() {
        let mut a = BridgeAudit::new();
        let term = var("F");
        let out = admit_eps_mu_tau_witness(&mut a, "K-Eps-Mu callsite", &term);
        assert_eq!(out, term);
        assert_eq!(a.admits().len(), 1);
        assert_eq!(a.admits()[0].bridge, BridgeId::EpsMuTauWitness);
    }
}
