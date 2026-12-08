//! `K-Round-Trip` kernel rule — OC/DC translation round-trip
//! admission (Theorem 108.T / Diakrisis Theorem 16.10 on `D_conv`).
//!
//! Pre-this-module the rule existed only as a `KernelRule::KRoundTrip`
//! taxonomy entry (`proof_tree.rs:771`) at current stage with no actual
//! rule logic. This module ships the admission gate for the
//! identity-functor and definitional-equality cases that are the
//! load-bearing instances for the AC/OC duality (MSFS §10 / Theorem
//! `thm:ac-oc-duality`) flagship reasoning.
//!
//! ## Pre-localization asymmetry (MSFS §10 Stage 1 / `ReifActAdjunction.lean`)
//!
//! Before localization at reflection morphisms `R_E`, the adjunction
//! `ε ⊣ α` between theories and pointed reflective enactments is
//! **strictly asymmetric**:
//!
//!  * **K-Adj-Unit (`α ∘ ε = id`, unconditional)** —
//!    `AlphaOf(EpsilonOf(F)) → F` holds strictly for every `F`.
//!  * **K-Adj-Counit (`ε ∘ α ≢ id` pre-localization)** —
//!    `EpsilonOf(AlphaOf(E))` does **not** reduce to `E` for an
//!    arbitrary enactment `E`, because the enactment fiber `α⁻¹(F)`
//!    retains non-syntactic operational state and resource budgets
//!    (`ReifActAdjunction.budgetedEnv_neither_unit_nor_counit_iso`).
//!    Collapsing `EpsilonOf(AlphaOf(x)) → x` is sound **only** when:
//!    1. `x` is structurally (up to β-/ι-/δ-normalization) a syntactic
//!       self-enactment `EpsilonOf(F)` (where `ε(α(ε(F))) = ε(F)`
//!       follows from `K-Adj-Unit`), or
//!    2. an explicit Stage-2 [`LocalizationWitness`] certifies that `x`
//!       is evaluated in the localized stack `E[R_E⁻¹]` (MSFS §10
//!       Theorem `thm:ac-oc-duality` under `(O-AC1)–(O-AC4)` /
//!       `ReifActAdjunction.localizationFactorIso`).
//!
//! ## Universal canonicalize (`D_conv` — Diakrisis Theorem 16.5 / 16.10)
//!
//! Ships [`canonical_form`] (and witness-aware [`canonical_form_localized`]),
//! a normalize-to-fixed-point algorithm that walks every `CoreTerm`
//! constructor applying:
//!
//!  * **K-Adj-Unit** — `AlphaOf(EpsilonOf(x)) → x` (unconditional).
//!  * **K-Adj-Counit (gated)** — `EpsilonOf(AlphaOf(x)) → x` **only**
//!    when [`is_syntactic_self_enactment`] holds or a supplied
//!    [`LocalizationWitness`] authorizes `x`.
//!  * **K-Refine fold** — `Refine(Refine(B, p₁), p₂) → Refine(B,
//!    p₁ ∧ p₂)` for nested refinements with identical or α-renamed binders.
//!  * **K-Modal-Idem** — `ModalBox(ModalBox(x)) → ModalBox(x)`,
//!    `ModalDiamond(ModalDiamond(x)) → ModalDiamond(x)` (S5).
//!  * **K-Cohesive-Idem** — `Shape(Shape(x)) → Shape(x)`,
//!    `Flat(Flat(x)) → Flat(x)`, `Sharp(Sharp(x)) → Sharp(x)`.
//!  * **K-β/η/ι/δ** — delegated to [`crate::support::normalize`].
//!
//! Decidable canonicalization holds strictly on the convergent
//! fragment `D_conv` (Diakrisis Theorems 16.5 & 16.10; general
//! `~_gauge` is undecidable per Theorem 16.7). Exhausting the
//! iteration budget records an explicit
//! [`crate::diakrisis_bridge::BridgeId::ConfluenceOfModalRewrite`]
//! admit in [`BridgeAudit`].

use verum_common::{Heap, Text};

use crate::CoreTerm;
use crate::KernelError;
use crate::diakrisis_bridge::{BridgeAudit, admit_confluence_of_modal_rewrite};
use crate::support::{definitional_eq, normalize};

/// Returns `true` iff `term` is (directly or after β-/ι-/δ-normalization)
/// a syntactic self-enactment `EpsilonOf(F)` in the image of `ε`.
///
/// For any syntactic self-enactment `x = ε(F)`, `ε(α(x)) = ε(α(ε(F))) = ε(F) = x`
/// holds strictly even before localization via `K-Adj-Unit` (`α ∘ ε = id`).
/// Arbitrary enactments `E` (e.g. `Var("budgetedEnv")` with nontrivial
/// operational fiber `K_act(E)`) return `false`.
pub fn is_syntactic_self_enactment(term: &CoreTerm) -> bool {
    if matches!(term, CoreTerm::EpsilonOf(_)) {
        return true;
    }
    matches!(normalize(term), CoreTerm::EpsilonOf(_))
}

/// Explicit Stage-2 localization or syntactic-self justification
/// permitting the `K-Adj-Counit` reduction `EpsilonOf(AlphaOf(x)) → x`
/// for a specific enactment `x`.
///
/// Pre-localization (MSFS §10 Stage 1; `ReifActAdjunction.lean`),
/// `ε ⊣ α` is strictly asymmetric: `α(ε(F)) = F` holds unconditionally,
/// whereas `ε(α(E))` does **not** collapse to `E` unless `E` is either
/// a syntactic self-enactment or explicitly localized in `E[R_E⁻¹]`.
#[derive(Debug, Clone, PartialEq)]
pub enum LocalizationWitness {
    /// `x` is (up to β-/ι-/δ-normalization) a syntactic self-enactment
    /// `EpsilonOf(F)`. Checked structurally by [`is_syntactic_self_enactment`].
    SyntacticSelf,
    /// Explicit Stage-2 localization certificate (MSFS §10 Theorem
    /// `thm:ac-oc-duality` under `(O-AC1)–(O-AC4)`, Pronk fractions
    /// BF1–BF5, or `ReifActAdjunction.InvertsReifEquiv`) authorizing
    /// counit inversion specifically for `target` (or a term
    /// definitionally equal to `target`).
    LocalizedEnactment {
        /// Exact enactment term whose reflection counit is inverted.
        target: CoreTerm,
        /// Non-empty citation of the localization regime / theorem basis
        /// (e.g. `"Pronk-BF1-BF5"` or `"MSFS-10.4-(O-AC1..4)"`).
        localization_basis: Text,
        /// Non-degenerate witness term exhibiting the counit inverse /
        /// retraction in `E[R_E⁻¹]` (cannot be an empty variable or bare
        /// unproved `PathTy` type formation).
        counit_inverse_witness: CoreTerm,
    },
}

impl LocalizationWitness {
    /// Returns `true` iff this witness genuinely authorizes collapsing
    /// `EpsilonOf(AlphaOf(candidate)) → candidate`.
    pub fn authorizes(&self, candidate: &CoreTerm) -> bool {
        match self {
            LocalizationWitness::SyntacticSelf => is_syntactic_self_enactment(candidate),
            LocalizationWitness::LocalizedEnactment {
                target,
                localization_basis,
                counit_inverse_witness,
            } => {
                if localization_basis.trim().is_empty() {
                    return false;
                }
                if matches!(counit_inverse_witness, CoreTerm::Var(name) if name.trim().is_empty())
                    || matches!(counit_inverse_witness, CoreTerm::PathTy { .. })
                {
                    return false;
                }
                candidate == target || definitional_eq(candidate, target)
            }
        }
    }
}

fn counit_authorized(payload: &CoreTerm, witness: Option<&LocalizationWitness>) -> bool {
    is_syntactic_self_enactment(payload) || witness.is_some_and(|w| w.authorizes(payload))
}

fn matches_adj_unit(candidate: &CoreTerm, other: &CoreTerm) -> bool {
    if let CoreTerm::AlphaOf(inner) = candidate
        && let CoreTerm::EpsilonOf(payload) = inner.as_ref()
    {
        return payload.as_ref() == other || definitional_eq(payload.as_ref(), other);
    }
    false
}

fn matches_adj_counit(
    candidate: &CoreTerm,
    other: &CoreTerm,
    witness: Option<&LocalizationWitness>,
) -> bool {
    if let CoreTerm::EpsilonOf(inner) = candidate
        && let CoreTerm::AlphaOf(payload) = inner.as_ref()
    {
        if counit_authorized(payload.as_ref(), witness) {
            return payload.as_ref() == other || definitional_eq(payload.as_ref(), other);
        }
    }
    false
}

fn is_unlocalized_counit_pair(candidate: &CoreTerm, other: &CoreTerm) -> bool {
    if let CoreTerm::EpsilonOf(inner) = candidate
        && let CoreTerm::AlphaOf(payload) = inner.as_ref()
    {
        return payload.as_ref() == other || definitional_eq(payload.as_ref(), other);
    }
    false
}

/// `K-Round-Trip` admission rule (pre-localization Stage-1 safe).
///
/// Accepts:
///
///  * **Structural identity.** `lhs == rhs`.
///  * **K-Adj-Unit (`α ∘ ε = id`, unconditional).**
///    `AlphaOf(EpsilonOf(F)) ↔ F` (up to β-/ι-/δ-definitional equality).
///  * **K-Adj-Counit on syntactic self-enactments only.**
///    `EpsilonOf(AlphaOf(x)) ↔ x` **only** when `x` satisfies
///    [`is_syntactic_self_enactment`] (i.e. `x ≡ ε(F)`). Arbitrary
///    enactments `E` are **rejected** in accordance with MSFS §10
///    Stage 1 / `ReifActAdjunction.lean`; use
///    [`check_round_trip_localized`] with an explicit
///    [`LocalizationWitness`] for Stage-2 localized stacks.
///  * **Definitional equality.** `definitional_eq(lhs, rhs)`.
///
/// Rejects everything else with [`KernelError::RoundTripFailed`]
/// tagged with `context`.
pub fn check_round_trip(lhs: &CoreTerm, rhs: &CoreTerm, context: &str) -> Result<(), KernelError> {
    check_round_trip_localized(lhs, rhs, None, context)
}

/// Witness-aware `K-Round-Trip` admission rule supporting Stage-2
/// localized enactments via an optional [`LocalizationWitness`].
///
/// When `witness` is `None`, enforces pre-localization Stage-1
/// asymmetry (`α ∘ ε = id` unconditionally; `ε ∘ α` collapses only on
/// syntactic self-enactments). When `witness` is `Some(w)`, also
/// permits `EpsilonOf(AlphaOf(x)) ↔ x` for targets authorized by `w`.
pub fn check_round_trip_localized(
    lhs: &CoreTerm,
    rhs: &CoreTerm,
    witness: Option<&LocalizationWitness>,
    context: &str,
) -> Result<(), KernelError> {
    // V0 — structural equality fast-path.
    if lhs == rhs {
        return Ok(());
    }

    // V0 — K-Adj-Unit: AlphaOf(EpsilonOf(x)) ≡ x unconditionally
    // (MSFS §10 Stage 1: α ∘ ε = id strictly). Checked symmetrically
    // so both (AlphaOf(EpsilonOf(x)), x) and (x, AlphaOf(EpsilonOf(x)))
    // work even when `x` itself starts with `AlphaOf`.
    if matches_adj_unit(lhs, rhs) || matches_adj_unit(rhs, lhs) {
        return Ok(());
    }

    // V0 — K-Adj-Counit: EpsilonOf(AlphaOf(x)) ≡ x ONLY when `x` is
    // a syntactic self-enactment (`is_syntactic_self_enactment(x)`)
    // or explicitly authorized by a Stage-2 `LocalizationWitness`.
    if matches_adj_counit(lhs, rhs, witness) || matches_adj_counit(rhs, lhs, witness) {
        return Ok(());
    }

    // V1 — definitional-equality round-trip (β-/ι-/δ-normal forms).
    if definitional_eq(lhs, rhs) {
        return Ok(());
    }

    // Give a specific diagnostic when rejecting an unlocalized
    // pre-localization `ε(α(x)) ↔ x` collapse attempt.
    if is_unlocalized_counit_pair(lhs, rhs) || is_unlocalized_counit_pair(rhs, lhs) {
        return Err(KernelError::RoundTripFailed {
            context: Text::from(format!(
                "{context}: pre-localization K-Adj-Counit ε(α(x)) does not reduce to \
                 arbitrary enactment x (MSFS §10 Stage 1 / ReifActAdjunction); \
                 supply a syntactic self-enactment ε(F) or an explicit LocalizationWitness"
            )),
        });
    }

    Err(KernelError::RoundTripFailed {
        context: Text::from(context),
    })
}

// =============================================================================
// V2: Universal canonicalize + audit-trail-aware round-trip.
// =============================================================================

/// Bound on the canonicalize-to-fixed-point iteration count. Picked
/// so that under typical kernel input the loop terminates in 4–6
/// rounds; pathological adversarial input that bumps against this
/// limit causes [`check_round_trip_v2`] to invoke the
/// [`crate::diakrisis_bridge::BridgeId::ConfluenceOfModalRewrite`]
/// admit and surface a non-decidable audit trail.
const CANONICALIZE_ITERATION_BUDGET: u32 = 64;

/// Universal canonicalize (pre-localization Stage-1 safe): walk every
/// `CoreTerm` constructor applying the sound K-rule rewrites, then
/// β-/η-/ι-/δ-normalize via [`crate::support::normalize`], iterating
/// until a fixed point or the iteration budget is exhausted.
///
/// Respects pre-localization Stage-1 asymmetry: `AlphaOf(EpsilonOf(x))`
/// collapses to `x` unconditionally (`K-Adj-Unit`), while
/// `EpsilonOf(AlphaOf(x))` collapses ONLY when `x` is a syntactic
/// self-enactment (`is_syntactic_self_enactment(x)`). Use
/// [`canonical_form_localized`] to supply a Stage-2
/// [`LocalizationWitness`].
pub fn canonical_form(term: &CoreTerm, audit: &mut BridgeAudit, context: &str) -> CoreTerm {
    canonical_form_localized(term, None, audit, context)
}

/// Witness-aware universal canonicalize supporting Stage-2 localized
/// enactments via an optional [`LocalizationWitness`].
pub fn canonical_form_localized(
    term: &CoreTerm,
    witness: Option<&LocalizationWitness>,
    audit: &mut BridgeAudit,
    context: &str,
) -> CoreTerm {
    let mut current = term.clone();
    for _ in 0..CANONICALIZE_ITERATION_BUDGET {
        let rewritten = rewrite_one_pass(&current, witness, audit, context);
        let normalized = crate::support::normalize(&rewritten);
        if normalized == current {
            return normalized;
        }
        current = normalized;
    }
    // Budget exhausted — admit the D_conv confluence bridge (Diakrisis
    // Theorem 16.10): record the admit and return the reached form.
    admit_confluence_of_modal_rewrite(audit, context, &current)
}

/// Single rewrite pass over the entire term: applies every K-rule
/// rewrite once at every position, returning the new term.
fn rewrite_one_pass(
    term: &CoreTerm,
    witness: Option<&LocalizationWitness>,
    audit: &mut BridgeAudit,
    context: &str,
) -> CoreTerm {
    match term {
        // K-Adj-Unit (unconditional): AlphaOf(EpsilonOf(x)) → x.
        CoreTerm::AlphaOf(inner) => {
            let inner_rw = rewrite_one_pass(inner.as_ref(), witness, audit, context);
            if let CoreTerm::EpsilonOf(payload) = &inner_rw {
                return rewrite_one_pass(payload.as_ref(), witness, audit, context);
            }
            CoreTerm::AlphaOf(Heap::new(inner_rw))
        }

        // K-Adj-Counit (gated on syntactic self-enactment or explicit
        // Stage-2 LocalizationWitness): EpsilonOf(AlphaOf(x)) → x ONLY
        // when authorized. Arbitrary pre-localization enactments `E`
        // retain their non-syntactic fiber and MUST NOT collapse.
        CoreTerm::EpsilonOf(inner) => {
            let inner_rw = rewrite_one_pass(inner.as_ref(), witness, audit, context);
            if let CoreTerm::AlphaOf(payload) = &inner_rw
                && counit_authorized(payload.as_ref(), witness)
            {
                return rewrite_one_pass(payload.as_ref(), witness, audit, context);
            }
            CoreTerm::EpsilonOf(Heap::new(inner_rw))
        }

        // K-Refine Refine fold:
        //   Refine(Refine(B, x: p₁), y: p₂) → Refine(B, y: p₁[x↦y] ∧ p₂)
        CoreTerm::Refine {
            base,
            binder,
            predicate,
        } => {
            let base_rw = rewrite_one_pass(base.as_ref(), witness, audit, context);
            let pred_rw = rewrite_one_pass(predicate.as_ref(), witness, audit, context);
            let candidate = CoreTerm::Refine {
                base: Heap::new(base_rw),
                binder: binder.clone(),
                predicate: Heap::new(pred_rw),
            };
            crate::support::fold_refine_of_refine(&candidate).unwrap_or(candidate)
        }

        // K-Modal-Idem (S5): ModalBox(ModalBox(x)) → ModalBox(x),
        // ModalDiamond(ModalDiamond(x)) → ModalDiamond(x).
        CoreTerm::ModalBox(inner) => {
            let inner_rw = rewrite_one_pass(inner.as_ref(), witness, audit, context);
            if matches!(inner_rw, CoreTerm::ModalBox(_)) {
                return inner_rw;
            }
            CoreTerm::ModalBox(Heap::new(inner_rw))
        }
        CoreTerm::ModalDiamond(inner) => {
            let inner_rw = rewrite_one_pass(inner.as_ref(), witness, audit, context);
            if matches!(inner_rw, CoreTerm::ModalDiamond(_)) {
                return inner_rw;
            }
            CoreTerm::ModalDiamond(Heap::new(inner_rw))
        }

        // K-Cohesive-Idem: ∫∫ ≡ ∫, ♭♭ ≡ ♭, ♯♯ ≡ ♯ — Schreiber DCCT §3.1.
        CoreTerm::Shape(inner) => {
            let inner_rw = rewrite_one_pass(inner.as_ref(), witness, audit, context);
            if matches!(inner_rw, CoreTerm::Shape(_)) {
                return inner_rw;
            }
            CoreTerm::Shape(Heap::new(inner_rw))
        }
        CoreTerm::Flat(inner) => {
            let inner_rw = rewrite_one_pass(inner.as_ref(), witness, audit, context);
            if matches!(inner_rw, CoreTerm::Flat(_)) {
                return inner_rw;
            }
            CoreTerm::Flat(Heap::new(inner_rw))
        }
        CoreTerm::Sharp(inner) => {
            let inner_rw = rewrite_one_pass(inner.as_ref(), witness, audit, context);
            if matches!(inner_rw, CoreTerm::Sharp(_)) {
                return inner_rw;
            }
            CoreTerm::Sharp(Heap::new(inner_rw))
        }

        // Recurse through compound constructors that don't have a
        // surface rewrite of their own.
        CoreTerm::App(f, a) => CoreTerm::App(
            Heap::new(rewrite_one_pass(f.as_ref(), witness, audit, context)),
            Heap::new(rewrite_one_pass(a.as_ref(), witness, audit, context)),
        ),
        CoreTerm::Pi {
            binder,
            domain,
            codomain,
        } => CoreTerm::Pi {
            binder: binder.clone(),
            domain: Heap::new(rewrite_one_pass(domain.as_ref(), witness, audit, context)),
            codomain: Heap::new(rewrite_one_pass(codomain.as_ref(), witness, audit, context)),
        },
        CoreTerm::Lam {
            binder,
            domain,
            body,
        } => CoreTerm::Lam {
            binder: binder.clone(),
            domain: Heap::new(rewrite_one_pass(domain.as_ref(), witness, audit, context)),
            body: Heap::new(rewrite_one_pass(body.as_ref(), witness, audit, context)),
        },
        CoreTerm::Sigma {
            binder,
            fst_ty,
            snd_ty,
        } => CoreTerm::Sigma {
            binder: binder.clone(),
            fst_ty: Heap::new(rewrite_one_pass(fst_ty.as_ref(), witness, audit, context)),
            snd_ty: Heap::new(rewrite_one_pass(snd_ty.as_ref(), witness, audit, context)),
        },
        CoreTerm::Pair(a, b) => CoreTerm::Pair(
            Heap::new(rewrite_one_pass(a.as_ref(), witness, audit, context)),
            Heap::new(rewrite_one_pass(b.as_ref(), witness, audit, context)),
        ),
        CoreTerm::Fst(p) => CoreTerm::Fst(Heap::new(rewrite_one_pass(
            p.as_ref(),
            witness,
            audit,
            context,
        ))),
        CoreTerm::Snd(p) => CoreTerm::Snd(Heap::new(rewrite_one_pass(
            p.as_ref(),
            witness,
            audit,
            context,
        ))),
        CoreTerm::Refl(t) => CoreTerm::Refl(Heap::new(rewrite_one_pass(
            t.as_ref(),
            witness,
            audit,
            context,
        ))),
        CoreTerm::PathTy { carrier, lhs, rhs } => CoreTerm::PathTy {
            carrier: Heap::new(rewrite_one_pass(carrier.as_ref(), witness, audit, context)),
            lhs: Heap::new(rewrite_one_pass(lhs.as_ref(), witness, audit, context)),
            rhs: Heap::new(rewrite_one_pass(rhs.as_ref(), witness, audit, context)),
        },

        // Atomic constructors and unsupported variants pass through.
        _ => term.clone(),
    }
}

/// V2 round-trip (pre-localization Stage-1 safe):
/// `canonical_form(lhs) ≡ canonical_form(rhs)` modulo the audit trail.
/// Returns `Ok(audit)` on admission with the trail populated by every
/// bridge admit invoked; `Err(...)` when even the universal algorithm
/// cannot admit the pair.
pub fn check_round_trip_v2(
    lhs: &CoreTerm,
    rhs: &CoreTerm,
    context: &str,
) -> Result<BridgeAudit, KernelError> {
    check_round_trip_v2_localized(lhs, rhs, None, context)
}

/// Witness-aware V2 round-trip supporting Stage-2 localized enactments
/// via an optional [`LocalizationWitness`].
pub fn check_round_trip_v2_localized(
    lhs: &CoreTerm,
    rhs: &CoreTerm,
    witness: Option<&LocalizationWitness>,
    context: &str,
) -> Result<BridgeAudit, KernelError> {
    // Fast path: try structural / V1 rules first; if they admit, the
    // audit trail stays empty (decidable run).
    let fast_err = match check_round_trip_localized(lhs, rhs, witness, context) {
        Ok(()) => return Ok(BridgeAudit::new()),
        Err(err) => err,
    };

    // Universal canonicalize on both sides with shared audit trail.
    let mut audit = BridgeAudit::new();
    let lhs_canon = canonical_form_localized(lhs, witness, &mut audit, context);
    let rhs_canon = canonical_form_localized(rhs, witness, &mut audit, context);

    if lhs_canon == rhs_canon || definitional_eq(&lhs_canon, &rhs_canon) {
        return Ok(audit);
    }

    Err(fast_err)
}

/// Diagnostic: enumerate all bridge admits that would be invoked
/// for a given term. Used by `verum audit --proof-honesty` to
/// surface every reliance on the preprint-blocked confluence claim.
pub fn enumerate_bridge_admits(term: &CoreTerm, context: &str) -> BridgeAudit {
    let mut audit = BridgeAudit::new();
    let _ = canonical_form(term, &mut audit, context);
    audit
}

#[cfg(test)]
mod tests {
    use super::*;
    use verum_common::Heap;

    fn var(name: &str) -> CoreTerm {
        CoreTerm::Var(Text::from(name))
    }

    #[test]
    fn round_trip_accepts_structural_identity() {
        let alpha = var("F");
        assert!(check_round_trip(&alpha, &alpha, "test").is_ok());
    }

    #[test]
    fn round_trip_accepts_alpha_of_epsilon_of_x_vs_x() {
        // AlphaOf(EpsilonOf(F)) ≡ F unconditionally via K-Adj-Unit (α ∘ ε = id).
        let f = var("F");
        let aef = CoreTerm::AlphaOf(Heap::new(CoreTerm::EpsilonOf(Heap::new(f.clone()))));
        assert!(check_round_trip(&aef, &f, "K-Adj-Unit").is_ok());
        // Symmetric: x on one side, AlphaOf(EpsilonOf(x)) on the other.
        assert!(check_round_trip(&f, &aef, "K-Adj-Unit symmetric").is_ok());
        // Also symmetric when x itself starts with AlphaOf.
        let ax = CoreTerm::AlphaOf(Heap::new(var("E")));
        let aeax = CoreTerm::AlphaOf(Heap::new(CoreTerm::EpsilonOf(Heap::new(ax.clone()))));
        assert!(check_round_trip(&ax, &aeax, "K-Adj-Unit nested AlphaOf").is_ok());
    }

    #[test]
    fn round_trip_accepts_epsilon_of_alpha_of_syntactic_self_enactment() {
        // EpsilonOf(AlphaOf(EpsilonOf(F))) ≡ EpsilonOf(F) holds strictly
        // even pre-localization because x = EpsilonOf(F) is a syntactic
        // self-enactment (α ∘ ε = id ⇒ ε(α(ε(F))) = ε(F)).
        let syn_self = CoreTerm::EpsilonOf(Heap::new(var("F")));
        let ea_syn = CoreTerm::EpsilonOf(Heap::new(CoreTerm::AlphaOf(Heap::new(
            syn_self.clone(),
        ))));
        assert!(is_syntactic_self_enactment(&syn_self));
        assert!(check_round_trip(&ea_syn, &syn_self, "K-Adj-Counit syn-self").is_ok());
        assert!(check_round_trip(&syn_self, &ea_syn, "K-Adj-Counit syn-self sym").is_ok());

        // β-reducible syntactic self-enactment: (λy. ε(y)) F ≡_β ε(F).
        let beta_syn_self = CoreTerm::App(
            Heap::new(CoreTerm::Lam {
                binder: Text::from("y"),
                domain: Heap::new(CoreTerm::Universe(crate::UniverseLevel::Concrete(0))),
                body: Heap::new(CoreTerm::EpsilonOf(Heap::new(var("y")))),
            }),
            Heap::new(var("F")),
        );
        assert!(is_syntactic_self_enactment(&beta_syn_self));
        let ea_beta_syn = CoreTerm::EpsilonOf(Heap::new(CoreTerm::AlphaOf(Heap::new(
            beta_syn_self.clone(),
        ))));
        assert!(check_round_trip(&ea_beta_syn, &beta_syn_self, "β-syn-self").is_ok());
        assert!(check_round_trip(&ea_beta_syn, &syn_self, "β-syn-self norm").is_ok());
    }

    #[test]
    fn negative_control_round_trip_rejects_unlocalized_epsilon_of_alpha_of_arbitrary_enactment() {
        // MSFS §10 Stage 1 / ReifActAdjunction.lean: pre-localization ε ⊣ α is
        // strictly asymmetric. For an arbitrary enactment E (e.g. budgetedEnv
        // carrying nontrivial operational fiber K_act(E)), ε(α(E)) MUST NOT
        // collapse to E without an explicit Stage-2 LocalizationWitness!
        let env = var("budgetedEnv");
        assert!(!is_syntactic_self_enactment(&env));
        let ea_env = CoreTerm::EpsilonOf(Heap::new(CoreTerm::AlphaOf(Heap::new(env.clone()))));

        let err = check_round_trip(&ea_env, &env, "pre-loc-asymmetry")
            .expect_err("unlocalized ε(α(E)) must NOT collapse to arbitrary E");
        match err {
            KernelError::RoundTripFailed { context } => {
                assert!(
                    context.as_str().contains("pre-localization"),
                    "diagnostic must explain pre-localization asymmetry: {}",
                    context
                );
            }
            other => panic!("expected RoundTripFailed, got {:?}", other),
        }

        // Symmetric direction must ALSO reject.
        assert!(
            check_round_trip(&env, &ea_env, "pre-loc-asymmetry-sym").is_err(),
            "symmetric unlocalized E vs ε(α(E)) must also reject"
        );

        // V2 universal canonicalize must ALSO reject unlocalized ε(α(E)) vs E.
        assert!(
            check_round_trip_v2(&ea_env, &env, "v2-pre-loc-asymmetry").is_err(),
            "check_round_trip_v2 must NOT collapse unlocalized ε(α(E)) to E"
        );

        // Nested under App must ALSO reject.
        let app_ea = CoreTerm::App(Heap::new(ea_env), Heap::new(var("x")));
        let app_e = CoreTerm::App(Heap::new(env), Heap::new(var("x")));
        assert!(
            check_round_trip_v2(&app_ea, &app_e, "v2-nested-pre-loc").is_err(),
            "nested unlocalized ε(α(E)) must NOT collapse inside App"
        );
    }

    #[test]
    fn round_trip_localized_accepts_valid_stage2_witness_and_rejects_invalid_ones() {
        let env = var("budgetedEnv");
        let ea_env = CoreTerm::EpsilonOf(Heap::new(CoreTerm::AlphaOf(Heap::new(env.clone()))));

        // Valid Stage-2 LocalizationWitness for `budgetedEnv`.
        let valid_witness = LocalizationWitness::LocalizedEnactment {
            target: env.clone(),
            localization_basis: Text::from("Pronk-BF1-BF5 / MSFS-10.4-(O-AC1..4)"),
            counit_inverse_witness: var("retraction_r_budgetedEnv"),
        };
        assert!(
            check_round_trip_localized(&ea_env, &env, Some(&valid_witness), "stage2-ok").is_ok()
        );
        assert!(
            check_round_trip_localized(&env, &ea_env, Some(&valid_witness), "stage2-sym-ok")
                .is_ok()
        );
        let audit =
            check_round_trip_v2_localized(&ea_env, &env, Some(&valid_witness), "stage2-v2-ok")
                .expect("valid Stage-2 witness must admit V2 localized round-trip");
        assert!(audit.is_decidable());

        // Negative control 1: SyntacticSelf witness does NOT authorize arbitrary E.
        assert!(
            check_round_trip_localized(
                &ea_env,
                &env,
                Some(&LocalizationWitness::SyntacticSelf),
                "syn-self-witness-on-arbitrary"
            )
            .is_err()
        );

        // Negative control 2: LocalizationWitness for OTHER enactment E2 must NOT authorize E.
        let wrong_target = LocalizationWitness::LocalizedEnactment {
            target: var("otherEnv"),
            localization_basis: Text::from("Pronk-BF1-BF5"),
            counit_inverse_witness: var("retraction_r_other"),
        };
        assert!(
            check_round_trip_localized(&ea_env, &env, Some(&wrong_target), "wrong-target").is_err()
        );

        // Negative control 3: Empty localization_basis must be rejected.
        let empty_basis = LocalizationWitness::LocalizedEnactment {
            target: env.clone(),
            localization_basis: Text::from("   "),
            counit_inverse_witness: var("retraction_r"),
        };
        assert!(
            check_round_trip_localized(&ea_env, &env, Some(&empty_basis), "empty-basis").is_err()
        );

        // Negative control 4: Blank witness term or bare PathTy must be rejected.
        let blank_witness = LocalizationWitness::LocalizedEnactment {
            target: env.clone(),
            localization_basis: Text::from("Pronk-BF1-BF5"),
            counit_inverse_witness: var(""),
        };
        assert!(
            check_round_trip_localized(&ea_env, &env, Some(&blank_witness), "blank-witness")
                .is_err()
        );

        let pathty_witness = LocalizationWitness::LocalizedEnactment {
            target: env.clone(),
            localization_basis: Text::from("Pronk-BF1-BF5"),
            counit_inverse_witness: CoreTerm::PathTy {
                carrier: Heap::new(var("ActEnv")),
                lhs: Heap::new(ea_env.clone()),
                rhs: Heap::new(env.clone()),
            },
        };
        assert!(
            check_round_trip_localized(&ea_env, &env, Some(&pathty_witness), "pathty-witness")
                .is_err()
        );
    }

    #[test]
    fn round_trip_accepts_definitionally_equal_pair() {
        // (λx. x) F ≡_β F. Round-trip across β-redex must be admitted.
        let f = var("F");
        let beta_redex = CoreTerm::App(
            Heap::new(CoreTerm::Lam {
                binder: Text::from("x"),
                domain: Heap::new(CoreTerm::Universe(crate::UniverseLevel::Concrete(0))),
                body: Heap::new(CoreTerm::Var(Text::from("x"))),
            }),
            Heap::new(f.clone()),
        );
        assert!(check_round_trip(&beta_redex, &f, "β-equal").is_ok());
    }

    #[test]
    fn round_trip_rejects_distinct_atoms() {
        let alpha = var("alpha");
        let beta = var("beta");
        let err = check_round_trip(&alpha, &beta, "distinct").unwrap_err();
        assert!(matches!(err, KernelError::RoundTripFailed { .. }));
    }

    #[test]
    fn round_trip_rejects_alpha_of_distinct() {
        // AlphaOf(EpsilonOf(F)) vs G — F != G structurally.
        let aef = CoreTerm::AlphaOf(Heap::new(CoreTerm::EpsilonOf(Heap::new(var("F")))));
        let g = var("G");
        let err = check_round_trip(&aef, &g, "AlphaOf-mismatch").unwrap_err();
        assert!(matches!(err, KernelError::RoundTripFailed { .. }));
    }

    // -------------------------------------------------------------------------
    // universal canonicalize tests
    // -------------------------------------------------------------------------

    #[test]
    fn canonical_form_collapses_alpha_epsilon_pair() {
        // canonical_form(AlphaOf(EpsilonOf(F))) → F (K-Adj-Unit).
        let f = var("F");
        let aef = CoreTerm::AlphaOf(Heap::new(CoreTerm::EpsilonOf(Heap::new(f.clone()))));
        let mut audit = BridgeAudit::new();
        let canon = canonical_form(&aef, &mut audit, "test");
        assert_eq!(canon, f);
        assert!(
            audit.is_decidable(),
            "K-Adj-Unit collapse must be decidable; got {} admits",
            audit.admits().len()
        );
    }

    #[test]
    fn canonical_form_preserves_unlocalized_epsilon_alpha_and_collapses_syntactic_self() {
        // Negative control: for arbitrary E, canonical_form(EpsilonOf(AlphaOf(E)))
        // MUST remain EpsilonOf(AlphaOf(E)) (pre-localization Stage-1 asymmetry).
        let env = var("budgetedEnv");
        let ea_env = CoreTerm::EpsilonOf(Heap::new(CoreTerm::AlphaOf(Heap::new(env.clone()))));
        let mut audit = BridgeAudit::new();
        let canon = canonical_form(&ea_env, &mut audit, "pre-loc-canonical");
        assert_eq!(
            canon, ea_env,
            "canonical_form must NOT collapse unlocalized ε(α(E)) to E"
        );
        assert!(audit.is_decidable());

        // Positive control 1: syntactic self-enactment ε(F) collapses
        // ε(α(ε(F))) → ε(F) strictly via α ∘ ε = id.
        let syn_self = CoreTerm::EpsilonOf(Heap::new(var("F")));
        let ea_syn = CoreTerm::EpsilonOf(Heap::new(CoreTerm::AlphaOf(Heap::new(
            syn_self.clone(),
        ))));
        let mut audit2 = BridgeAudit::new();
        let canon_syn = canonical_form(&ea_syn, &mut audit2, "syn-self-canonical");
        assert_eq!(canon_syn, syn_self);
        assert!(audit2.is_decidable());

        // Positive control 2: comonad idempotence ε(α(ε(α(E)))) → ε(α(E)) ≠ E.
        let eaea = CoreTerm::EpsilonOf(Heap::new(CoreTerm::AlphaOf(Heap::new(ea_env.clone()))));
        let mut audit3 = BridgeAudit::new();
        let canon_comonad = canonical_form(&eaea, &mut audit3, "comonad-idempotence");
        assert_eq!(
            canon_comonad, ea_env,
            "ε(α(ε(α(E)))) must simplify to ε(α(E)) via inner α∘ε = id without collapsing to E"
        );
        assert!(audit3.is_decidable());

        // Positive control 3: explicit Stage-2 LocalizationWitness unlocks ε(α(E)) → E.
        let witness = LocalizationWitness::LocalizedEnactment {
            target: env.clone(),
            localization_basis: Text::from("Pronk-BF1-BF5"),
            counit_inverse_witness: var("retraction_r_E"),
        };
        let mut audit4 = BridgeAudit::new();
        let canon_loc = canonical_form_localized(&ea_env, Some(&witness), &mut audit4, "loc-canon");
        assert_eq!(canon_loc, env);
        assert!(audit4.is_decidable());
    }

    #[test]
    fn canonical_form_collapses_modal_box_idempotent() {
        // ModalBox(ModalBox(F)) → ModalBox(F) (S5 idempotency).
        let f = var("F");
        let bbf = CoreTerm::ModalBox(Heap::new(CoreTerm::ModalBox(Heap::new(f.clone()))));
        let bf = CoreTerm::ModalBox(Heap::new(f.clone()));
        let mut audit = BridgeAudit::new();
        let canon = canonical_form(&bbf, &mut audit, "test");
        assert_eq!(canon, bf);
        assert!(audit.is_decidable());
    }

    #[test]
    fn canonical_form_collapses_modal_diamond_idempotent() {
        let f = var("F");
        let ddf = CoreTerm::ModalDiamond(Heap::new(CoreTerm::ModalDiamond(Heap::new(f.clone()))));
        let df = CoreTerm::ModalDiamond(Heap::new(f.clone()));
        let mut audit = BridgeAudit::new();
        let canon = canonical_form(&ddf, &mut audit, "test");
        assert_eq!(canon, df);
        assert!(audit.is_decidable());
    }

    #[test]
    fn canonical_form_collapses_cohesive_shape_idempotent() {
        let f = var("F");
        let ssf = CoreTerm::Shape(Heap::new(CoreTerm::Shape(Heap::new(f.clone()))));
        let sf = CoreTerm::Shape(Heap::new(f.clone()));
        let mut audit = BridgeAudit::new();
        let canon = canonical_form(&ssf, &mut audit, "test");
        assert_eq!(canon, sf);
        assert!(audit.is_decidable());
    }

    #[test]
    fn canonical_form_collapses_flat_idempotent() {
        let f = var("F");
        let ffx = CoreTerm::Flat(Heap::new(CoreTerm::Flat(Heap::new(f.clone()))));
        let fx = CoreTerm::Flat(Heap::new(f.clone()));
        let mut audit = BridgeAudit::new();
        let canon = canonical_form(&ffx, &mut audit, "test");
        assert_eq!(canon, fx);
        assert!(audit.is_decidable());
    }

    #[test]
    fn canonical_form_collapses_sharp_idempotent() {
        let f = var("F");
        let shsh = CoreTerm::Sharp(Heap::new(CoreTerm::Sharp(Heap::new(f.clone()))));
        let sh = CoreTerm::Sharp(Heap::new(f.clone()));
        let mut audit = BridgeAudit::new();
        let canon = canonical_form(&shsh, &mut audit, "test");
        assert_eq!(canon, sh);
        assert!(audit.is_decidable());
    }

    #[test]
    fn canonical_form_recurses_into_app() {
        // App(AlphaOf(EpsilonOf(F)), x) → App(F, x)
        let f = var("F");
        let x = var("x");
        let aef = CoreTerm::AlphaOf(Heap::new(CoreTerm::EpsilonOf(Heap::new(f.clone()))));
        let app = CoreTerm::App(Heap::new(aef), Heap::new(x.clone()));
        let expected = CoreTerm::App(Heap::new(f.clone()), Heap::new(x.clone()));
        let mut audit = BridgeAudit::new();
        let canon = canonical_form(&app, &mut audit, "test");
        assert_eq!(canon, expected);
    }

    #[test]
    fn canonical_form_recurses_into_pi() {
        // Pi binder traversal — the rewrite reaches both domain and codomain.
        let f = var("F");
        let aef = CoreTerm::AlphaOf(Heap::new(CoreTerm::EpsilonOf(Heap::new(f.clone()))));
        let pi = CoreTerm::Pi {
            binder: Text::from("x"),
            domain: Heap::new(aef.clone()),
            codomain: Heap::new(aef),
        };
        let mut audit = BridgeAudit::new();
        let canon = canonical_form(&pi, &mut audit, "test");
        match canon {
            CoreTerm::Pi {
                domain, codomain, ..
            } => {
                assert_eq!(domain.as_ref(), &f);
                assert_eq!(codomain.as_ref(), &f);
            }
            other => panic!("expected Pi, got {:?}", other),
        }
    }

    #[test]
    fn check_round_trip_v2_admits_v0_pairs_with_empty_audit() {
        // Every pair the algorithm admits must also be admitted
        // by V2 with an EMPTY audit trail (decidable invariant).
        let f = var("F");
        let aef = CoreTerm::AlphaOf(Heap::new(CoreTerm::EpsilonOf(Heap::new(f.clone()))));
        let audit = check_round_trip_v2(&aef, &f, "K-Adj-Unit").unwrap();
        assert!(
            audit.is_decidable(),
            "V0/V1-decidable pair must produce empty V2 audit"
        );
    }

    #[test]
    fn check_round_trip_v2_admits_modal_idempotent_pairs() {
        // ModalBox(ModalBox(F)) ≡ ModalBox(F) under canonicalize.
        //  reject this (no Modal-Idem rule); admits decidably
        // because the rewrite is structural, not bridge-blocked.
        let f = var("F");
        let bbf = CoreTerm::ModalBox(Heap::new(CoreTerm::ModalBox(Heap::new(f.clone()))));
        let bf = CoreTerm::ModalBox(Heap::new(f.clone()));
        let audit = check_round_trip_v2(&bbf, &bf, "K-Modal-Idem").unwrap();
        assert!(audit.is_decidable());
    }

    #[test]
    fn check_round_trip_v2_rejects_distinct_atoms() {
        // Even V2 can't admit truly distinct atoms.
        let err = check_round_trip_v2(&var("alpha"), &var("beta"), "distinct").unwrap_err();
        assert!(matches!(err, KernelError::RoundTripFailed { .. }));
    }

    #[test]
    fn enumerate_bridge_admits_returns_empty_for_decidable_terms() {
        // A term that V2 canonicalizes without invoking a bridge
        // produces an empty audit.
        let f = var("F");
        let aef = CoreTerm::AlphaOf(Heap::new(CoreTerm::EpsilonOf(Heap::new(f))));
        let audit = enumerate_bridge_admits(&aef, "test");
        assert!(
            audit.is_decidable(),
            "K-Adj-Unit reduction must not invoke a bridge"
        );
    }

    #[test]
    fn canonical_form_idempotent_under_repeated_application() {
        // canonical_form(canonical_form(t)) == canonical_form(t).
        let f = var("F");
        let aef = CoreTerm::AlphaOf(Heap::new(CoreTerm::EpsilonOf(Heap::new(f.clone()))));
        let mut audit1 = BridgeAudit::new();
        let canon1 = canonical_form(&aef, &mut audit1, "test");
        let mut audit2 = BridgeAudit::new();
        let canon2 = canonical_form(&canon1, &mut audit2, "test");
        assert_eq!(canon1, canon2, "canonicalize must be idempotent");
    }

    // -------------------------------------------------------------------------
    // K-Refine Refine fold tests — refine-of-refine collapse via canonical_form.
    // -------------------------------------------------------------------------

    #[test]
    fn canonical_form_folds_refine_of_refine_same_binder() {
        // Refine(Refine(B, x: p), x: q) → Refine(B, x: p ∧ q)
        let b = var("Int");
        let p = var("p");
        let q = var("q");
        let inner = CoreTerm::Refine {
            base: Heap::new(b.clone()),
            binder: Text::from("x"),
            predicate: Heap::new(p.clone()),
        };
        let outer = CoreTerm::Refine {
            base: Heap::new(inner),
            binder: Text::from("x"),
            predicate: Heap::new(q.clone()),
        };
        let mut audit = BridgeAudit::new();
        let canon = canonical_form(&outer, &mut audit, "K-Refine V3 same-binder");
        match canon {
            CoreTerm::Refine {
                base,
                binder,
                predicate,
            } => {
                assert_eq!(base.as_ref(), &b, "base must be the original Int");
                assert_eq!(binder.as_str(), "x");
                let (p_back, q_back) = crate::support::is_conjunction(predicate.as_ref())
                    .expect("predicate must be a conjunction");
                assert_eq!(p_back, &p);
                assert_eq!(q_back, &q);
            }
            other => panic!("expected single Refine, got {:?}", other),
        }
        assert!(
            audit.is_decidable(),
            "K-Refine V3 fold must be fully decidable (no bridge admit)"
        );
    }

    #[test]
    fn canonical_form_folds_three_level_refine_chain() {
        // Refine(Refine(Refine(B, x: p), x: q), x: r)
        //  canonical iter 1: Refine(Refine(B, x: p), x: q ∧ r)
        //  canonical iter 2: Refine(B, x: p ∧ (q ∧ r))
        let b = var("Int");
        let l1 = CoreTerm::Refine {
            base: Heap::new(b.clone()),
            binder: Text::from("x"),
            predicate: Heap::new(var("p")),
        };
        let l2 = CoreTerm::Refine {
            base: Heap::new(l1),
            binder: Text::from("x"),
            predicate: Heap::new(var("q")),
        };
        let l3 = CoreTerm::Refine {
            base: Heap::new(l2),
            binder: Text::from("x"),
            predicate: Heap::new(var("r")),
        };
        let mut audit = BridgeAudit::new();
        let canon = canonical_form(&l3, &mut audit, "K-Refine V3 three-level");
        match &canon {
            CoreTerm::Refine {
                base, predicate, ..
            } => {
                assert_eq!(
                    base.as_ref(),
                    &b,
                    "three-level fold must collapse fully to a single Refine over the underlying base"
                );
                // Predicate is some conjunction of p, q, r — check the
                // structural shape contains all three names.
                let pred_str = format!("{:?}", predicate.as_ref());
                assert!(pred_str.contains('p'));
                assert!(pred_str.contains('q'));
                assert!(pred_str.contains('r'));
            }
            other => panic!(
                "three-level fold must produce single Refine, got {:?}",
                other
            ),
        }
        assert!(audit.is_decidable());
    }

    #[test]
    fn canonical_form_folds_refine_with_alpha_rename() {
        // Refine(Refine(B, y: p(y)), x: q(x))
        //  → Refine(B, x: p(x) ∧ q(x)) (inner-binder y renamed to x)
        let b = var("Int");
        let inner = CoreTerm::Refine {
            base: Heap::new(b.clone()),
            binder: Text::from("y"),
            predicate: Heap::new(CoreTerm::App(Heap::new(var("p")), Heap::new(var("y")))),
        };
        let outer = CoreTerm::Refine {
            base: Heap::new(inner),
            binder: Text::from("x"),
            predicate: Heap::new(CoreTerm::App(Heap::new(var("q")), Heap::new(var("x")))),
        };
        let mut audit = BridgeAudit::new();
        let canon = canonical_form(&outer, &mut audit, "K-Refine V3 alpha-rename");
        match canon {
            CoreTerm::Refine {
                base,
                binder,
                predicate,
            } => {
                assert_eq!(base.as_ref(), &b);
                assert_eq!(binder.as_str(), "x");
                // Verify y was renamed to x by checking the conjunction
                // contains p(x), not p(y).
                let pred_str = format!("{:?}", predicate.as_ref());
                assert!(
                    !pred_str.contains("\"y\""),
                    "inner binder y must have been alpha-renamed away: {pred_str}"
                );
            }
            other => panic!("expected Refine, got {:?}", other),
        }
        assert!(audit.is_decidable());
    }

    #[test]
    fn canonical_form_preserves_single_refine() {
        // Single-level Refine is already canonical.
        let r = CoreTerm::Refine {
            base: Heap::new(var("Int")),
            binder: Text::from("x"),
            predicate: Heap::new(var("p")),
        };
        let mut audit = BridgeAudit::new();
        let canon = canonical_form(&r, &mut audit, "K-Refine V3 single");
        assert_eq!(canon, r, "single Refine must be a fixed point");
        assert!(audit.is_decidable());
    }

    #[test]
    fn check_round_trip_v2_admits_refine_fold_pair() {
        // Refine(Refine(B, x: p), x: q) is round-trip-equivalent to
        // Refine(B, x: p ∧ q) — admits via the structural fold,
        //  reject (not structurally identical).
        let b = var("Int");
        let inner = CoreTerm::Refine {
            base: Heap::new(b.clone()),
            binder: Text::from("x"),
            predicate: Heap::new(var("p")),
        };
        let nested = CoreTerm::Refine {
            base: Heap::new(inner),
            binder: Text::from("x"),
            predicate: Heap::new(var("q")),
        };
        let folded = CoreTerm::Refine {
            base: Heap::new(b),
            binder: Text::from("x"),
            predicate: Heap::new(crate::support::make_conjunction(&var("p"), &var("q"))),
        };
        let audit = check_round_trip_v2(&nested, &folded, "Refine fold").unwrap();
        assert!(
            audit.is_decidable(),
            "K-Refine V3 fold must be fully decidable — no Diakrisis bridge"
        );
    }
}
