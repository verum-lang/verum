//! K-Eps-Mu kernel rule — split per #198.
//!
//! Verifies the canonical 2-natural equivalence
//!
//! ```text
//!  τ : ε ∘ M ≃ A ∘ ε
//! ```
//!
//! from Diakrisis Proposition 5.1 [C] / Corollary 5.10 [C] and MSFS
//! Proposition `prop:perf-noncyclic-bc` (`(O-AC2)`). The kernel uses
//! this rule as a structural witness that articulation depth and
//! enactment depth are connected by the canonical intertwining.
//!
//! ## Fail-closed soundness contract
//!
//! * [`check_eps_mu_coherence`] is **strictly fail-closed** (zero
//!   silent admits): it returns `Ok(())` **only** when the coherence
//!   square is genuinely proved in the kernel (reflexive identity
//!   `lhs ≡_{βιδ} rhs`, or canonical identity-functor square
//!   `(EpsilonOf(M_α), AlphaOf(EpsilonOf(α)))` with `M_α ≡_{βιδ} α`).
//!   Passing necessary-only invariants (modal-depth preservation and
//!   free-variable preservation) is **never** sufficient to return
//!   `Ok(())`; unproven non-identity obligations are rejected with
//!   [`KernelError::EpsMuNaturalityFailed`].
//! * [`check_eps_mu_coherence_with_witness`] accepts non-identity `M`
//!   **only** when the caller supplies a concrete
//!   [`EpsMuCoherenceWitness`] whose path/intertwining proof terms
//!   are re-checked by the LCF typing kernel ([`crate::verify_full`])
//!   in addition to passing all necessary structural invariants.
//! * [`check_eps_mu_coherence_v3_final`] is the audit-recording
//!   bridge-admit facade (`Result<BridgeAudit, KernelError>`): proved
//!   identity squares return an empty (decidable) [`BridgeAudit`],
//!   while non-identity pairs clearing all necessary gates explicitly
//!   record [`crate::diakrisis_bridge::BridgeId::EpsMuTauWitness`] so
//!   downstream proof-honesty auditors observe the conditional
//!   Diakrisis Prop 5.1 [C] / `(O-AC2)` / Axiom A-3 dependency.

use verum_common::{Heap, List, Text};

use crate::depth::{OrdinalDepth, m_depth_omega};
use crate::diakrisis_bridge::{BridgeAudit, admit_eps_mu_tau_witness};
use crate::support::{definitional_eq, definitional_eq_with_axioms, free_vars};
use crate::{AxiomRegistry, Context, CoreTerm, KernelError};

/// Outcome of the structural + necessary-condition gates for `K-Eps-Mu`.
enum EpsMuGateOutcome {
    /// Proved directly inside the kernel without external witnesses
    /// (reflexive square `lhs ≡_{βιδ} rhs` or canonical identity-functor
    /// square with `M_α ≡_{βιδ} α`).
    ProvedIdentity,
    /// Canonical shape `(EpsilonOf(M_α), AlphaOf(EpsilonOf(α)))` passed
    /// both necessary invariants (`md^ω` and `free_vars` match), but
    /// `M_α` and `α` are NOT definitionally equal — requires either a
    /// kernel-verified [`EpsMuCoherenceWitness`] or an explicit bridge
    /// admit in [`BridgeAudit`].
    NeedsWitness {
        /// Shared ordinal modal depth `md^ω(M_α) = md^ω(α)`.
        rank: OrdinalDepth,
    },
}

/// Evaluate the structural shape and necessary-condition gates shared by
/// [`check_eps_mu_coherence`], [`check_eps_mu_coherence_with_witness`],
/// and [`check_eps_mu_coherence_v3_final`].
fn check_eps_mu_necessary_gates(
    lhs: &CoreTerm,
    rhs: &CoreTerm,
    context: &str,
) -> Result<EpsMuGateOutcome, KernelError> {
    // Degenerate reflexive naturality square: structural or β-/ι-/δ-equality.
    if lhs == rhs || definitional_eq(lhs, rhs) {
        return Ok(EpsMuGateOutcome::ProvedIdentity);
    }

    match (lhs, rhs) {
        // Canonical naturality-square shape:
        //   (EpsilonOf(M_α), AlphaOf(EpsilonOf(α))).
        (CoreTerm::EpsilonOf(m_alpha), CoreTerm::AlphaOf(inner_rhs)) => {
            match inner_rhs.as_ref() {
                CoreTerm::EpsilonOf(alpha_rhs) => {
                    // Identity-functor case (`M = id`, structural or up to
                    // β-/ι-/δ-definitional equality).
                    if m_alpha.as_ref() == alpha_rhs.as_ref()
                        || definitional_eq(m_alpha.as_ref(), alpha_rhs.as_ref())
                    {
                        return Ok(EpsMuGateOutcome::ProvedIdentity);
                    }

                    // Necessary gate (a): modal-depth preservation.
                    // The natural equivalence τ : ε ∘ M ≃ A ∘ ε is depth-
                    // preserving; depth mismatch ⇒ no witness ⇒ reject.
                    let lhs_rank = m_depth_omega(m_alpha.as_ref());
                    let rhs_rank = m_depth_omega(alpha_rhs.as_ref());
                    if lhs_rank != rhs_rank {
                        return Err(KernelError::EpsMuNaturalityFailed {
                            context: Text::from(format!(
                                "{}: depth mismatch md^ω(M_α)={} vs md^ω(α)={}",
                                context,
                                lhs_rank.render(),
                                rhs_rank.render(),
                            )),
                        });
                    }

                    // Necessary gate (b): free-variable preservation.
                    // Every admissible 2-functor M preserves variable scope;
                    // introducing or dropping free variables violates naturality.
                    let lhs_fvs = free_vars(m_alpha.as_ref());
                    let rhs_fvs = free_vars(alpha_rhs.as_ref());
                    if lhs_fvs != rhs_fvs {
                        let mut extra_lhs: List<&str> = List::new();
                        for t in lhs_fvs.difference(&rhs_fvs) {
                            extra_lhs.push(t.as_str());
                        }
                        let mut extra_rhs: List<&str> = List::new();
                        for t in rhs_fvs.difference(&lhs_fvs) {
                            extra_rhs.push(t.as_str());
                        }
                        return Err(KernelError::EpsMuNaturalityFailed {
                            context: Text::from(format!(
                                "{}: free-var mismatch — \
                                 in M_α only [{}], in α only [{}]",
                                context,
                                extra_lhs.join(", "),
                                extra_rhs.join(", "),
                            )),
                        });
                    }

                    // Necessary conditions hold, but coherence is NOT proved.
                    Ok(EpsMuGateOutcome::NeedsWitness { rank: lhs_rank })
                }
                _ => Err(KernelError::EpsMuNaturalityFailed {
                    context: Text::from(context),
                }),
            }
        }
        _ => Err(KernelError::EpsMuNaturalityFailed {
            context: Text::from(context),
        }),
    }
}

/// Fail-closed `K-Eps-Mu` kernel coherence checker (zero-admit surface).
///
/// Accepts **only** pairs whose naturality square is structurally or
/// definitionally proved in the kernel:
///
///  * Reflexive square: `lhs == rhs` or `definitional_eq(lhs, rhs)`.
///  * Canonical identity-functor square:
///    `(EpsilonOf(M_α), AlphaOf(EpsilonOf(α)))` where `M_α == α` or
///    `definitional_eq(M_α, α)`.
///
/// Rejects everything else with [`KernelError::EpsMuNaturalityFailed`]:
///
///  * Malformed square shapes (e.g. `(EpsilonOf(_), AlphaOf(Var(_)))`).
///  * Modal-depth mismatches (`md^ω(M_α) ≠ md^ω(α)`).
///  * Free-variable mismatches (`free_vars(M_α) ≠ free_vars(α)`).
///  * Unproven non-identity pairs that clear necessary-only checks
///    (depth + free vars) without a verified `τ`-witness. To certify a
///    non-identity `M` in the kernel, supply a checked
///    [`EpsMuCoherenceWitness`] to [`check_eps_mu_coherence_with_witness`].
pub fn check_eps_mu_coherence(
    lhs: &CoreTerm,
    rhs: &CoreTerm,
    context: &str,
) -> Result<(), KernelError> {
    match check_eps_mu_necessary_gates(lhs, rhs, context)? {
        EpsMuGateOutcome::ProvedIdentity => Ok(()),
        EpsMuGateOutcome::NeedsWitness { rank } => Err(KernelError::EpsMuNaturalityFailed {
            context: Text::from(format!(
                "{context}: unproven K-Eps-Mu naturality obligation — necessary checks \
                 (md^ω={}, free_vars match) passed, but M_α and α are not definitionally \
                 equal and no verified τ-witness (σ_α, π_α) was supplied \
                 (Diakrisis Prop 5.1 [C] / MSFS O-AC2)",
                rank.render(),
            )),
        }),
    }
}

/// Explicit, kernel-verifiable witness for a `K-Eps-Mu` naturality
/// square `τ_α : ε(M(α)) ≃ A(ε(α))` (Diakrisis Proposition 5.1 [C] /
/// MSFS Proposition `prop:perf-noncyclic-bc` `(O-AC2)`).
///
/// Every proof term carried in this witness is re-checked by the LCF
/// typing kernel ([`crate::verify_full`]) against the concrete path
/// endpoints derived from `(lhs, rhs)` — no bare-boolean flags are
/// trusted.
#[derive(Debug, Clone, PartialEq)]
pub enum EpsMuCoherenceWitness {
    /// Direct LCF-checked path proof `proof_term : Path<carrier>(lhs, rhs)`.
    CheckedPath {
        /// Carrier type of the naturality path.
        carrier: CoreTerm,
        /// Proof term verified by [`crate::verify_full`] against
        /// `PathTy { carrier, lhs, rhs }`.
        proof_term: CoreTerm,
    },
    /// Non-cyclic `(O-AC2)` / Proposition 5.1 intertwining decomposition
    /// `(M, σ_α, π_α)` for a canonical square
    /// `(EpsilonOf(M_α), AlphaOf(EpsilonOf(α)))`:
    ///
    /// 1. `App(m_functor, α) ≡_{βιδ} M_α` (checked via
    ///    [`definitional_eq_with_axioms`]),
    /// 2. `sigma_alpha : Path<carrier>(EpsilonOf(App(m_functor, α)), perf_of_eps_alpha)`
    ///    (checked via [`crate::verify_full`]),
    /// 3. `pi_alpha : Path<carrier>(perf_of_eps_alpha, AlphaOf(EpsilonOf(α)))`
    ///    (checked via [`crate::verify_full`]).
    IntertwiningPair {
        /// Carrier type shared by `σ_α` and `π_α`.
        carrier: CoreTerm,
        /// Explicit 2-functor term `M` satisfying `M(α) ≡_{βιδ} M_α`.
        m_functor: CoreTerm,
        /// Intermediate performance term `A_Perf(ε(α))`.
        perf_of_eps_alpha: CoreTerm,
        /// Checked proof term for `σ_α : Path<carrier>(ε(M(α)), A_Perf(ε(α)))`.
        sigma_alpha: CoreTerm,
        /// Checked proof term for `π_α : Path<carrier>(A_Perf(ε(α)), α(ε(α)))`.
        pi_alpha: CoreTerm,
    },
}

/// Verify a `K-Eps-Mu` coherence obligation using an explicit,
/// LCF-checked [`EpsMuCoherenceWitness`].
///
/// Always enforces all necessary structural invariants first (canonical
/// shape, modal-depth preservation, free-variable preservation), and
/// then re-checks the supplied witness terms via [`crate::verify_full`]
/// against `ctx` and `axioms`. Never accepts forged, ill-typed, or
/// endpoint-mismatched witnesses.
pub fn check_eps_mu_coherence_with_witness(
    lhs: &CoreTerm,
    rhs: &CoreTerm,
    witness: &EpsMuCoherenceWitness,
    ctx: &Context,
    axioms: &AxiomRegistry,
    context: &str,
) -> Result<(), KernelError> {
    // Necessary structural invariants must hold unconditionally, even
    // when an external witness is presented.
    let _ = check_eps_mu_necessary_gates(lhs, rhs, context)?;

    match witness {
        EpsMuCoherenceWitness::CheckedPath {
            carrier,
            proof_term,
        } => {
            let expected = CoreTerm::PathTy {
                carrier: Heap::new(carrier.clone()),
                lhs: Heap::new(lhs.clone()),
                rhs: Heap::new(rhs.clone()),
            };
            crate::verify_full(ctx, proof_term, &expected, axioms).map_err(|err| {
                KernelError::EpsMuNaturalityFailed {
                    context: Text::from(format!(
                        "{context}: CheckedPath τ-witness failed kernel verification: {err}"
                    )),
                }
            })
        }
        EpsMuCoherenceWitness::IntertwiningPair {
            carrier,
            m_functor,
            perf_of_eps_alpha,
            sigma_alpha,
            pi_alpha,
        } => {
            let (m_alpha, alpha_rhs) = match (lhs, rhs) {
                (CoreTerm::EpsilonOf(m_alpha), CoreTerm::AlphaOf(inner_rhs)) => {
                    match inner_rhs.as_ref() {
                        CoreTerm::EpsilonOf(alpha_rhs) => (m_alpha.as_ref(), alpha_rhs.as_ref()),
                        _ => {
                            return Err(KernelError::EpsMuNaturalityFailed {
                                context: Text::from(format!(
                                    "{context}: IntertwiningPair requires canonical \
                                     (EpsilonOf(M_α), AlphaOf(EpsilonOf(α))) shape"
                                )),
                            });
                        }
                    }
                }
                _ => {
                    return Err(KernelError::EpsMuNaturalityFailed {
                        context: Text::from(format!(
                            "{context}: IntertwiningPair requires canonical \
                             (EpsilonOf(M_α), AlphaOf(EpsilonOf(α))) shape"
                        )),
                    });
                }
            };

            let applied = CoreTerm::App(Heap::new(m_functor.clone()), Heap::new(alpha_rhs.clone()));
            if !definitional_eq_with_axioms(&applied, m_alpha, axioms) {
                return Err(KernelError::EpsMuNaturalityFailed {
                    context: Text::from(format!(
                        "{context}: IntertwiningPair m_functor applied to α does not \
                         definitionally equal M_α"
                    )),
                });
            }

            let sigma_expected = CoreTerm::PathTy {
                carrier: Heap::new(carrier.clone()),
                lhs: Heap::new(CoreTerm::EpsilonOf(Heap::new(applied))),
                rhs: Heap::new(perf_of_eps_alpha.clone()),
            };
            crate::verify_full(ctx, sigma_alpha, &sigma_expected, axioms).map_err(|err| {
                KernelError::EpsMuNaturalityFailed {
                    context: Text::from(format!(
                        "{context}: IntertwiningPair σ_α witness failed kernel verification: {err}"
                    )),
                }
            })?;

            let pi_expected = CoreTerm::PathTy {
                carrier: Heap::new(carrier.clone()),
                lhs: Heap::new(perf_of_eps_alpha.clone()),
                rhs: Heap::new(CoreTerm::AlphaOf(Heap::new(CoreTerm::EpsilonOf(Heap::new(
                    alpha_rhs.clone(),
                ))))),
            };
            crate::verify_full(ctx, pi_alpha, &pi_expected, axioms).map_err(|err| {
                KernelError::EpsMuNaturalityFailed {
                    context: Text::from(format!(
                        "{context}: IntertwiningPair π_α witness failed kernel verification: {err}"
                    )),
                }
            })?;

            Ok(())
        }
    }
}

// =============================================================================
// V3-final: audit-recording facade surfacing explicit Diakrisis A-3 admits.
// =============================================================================

/// Audit-trail-aware `K-Eps-Mu` bridge facade.
///
/// Whereas [`check_eps_mu_coherence`] is strictly fail-closed (rejecting
/// unproven non-identity pairs with `Err`), `check_eps_mu_coherence_v3_final`
/// returns a [`BridgeAudit`]:
///
///  * Pairs proved inside the kernel (identity / `M = id` / β-equiv)
///    return `Ok(audit)` with `audit.is_decidable() == true` (zero admits).
///  * Non-identity canonical squares that clear all necessary gates
///    (modal depth + free vars) without an in-kernel proof explicitly
///    record [`crate::diakrisis_bridge::BridgeId::EpsMuTauWitness`]
///    (`audit.is_decidable() == false`), surfacing reliance on
///    Diakrisis Prop 5.1 [C] / `(O-AC2)` / Axiom A-3.
///  * Any pair failing shape, depth, or free-variable gates is rejected
///    with [`KernelError::EpsMuNaturalityFailed`].
pub fn check_eps_mu_coherence_v3_final(
    lhs: &CoreTerm,
    rhs: &CoreTerm,
    context: &str,
) -> Result<BridgeAudit, KernelError> {
    match check_eps_mu_necessary_gates(lhs, rhs, context)? {
        EpsMuGateOutcome::ProvedIdentity => Ok(BridgeAudit::new()),
        EpsMuGateOutcome::NeedsWitness { .. } => {
            let mut audit = BridgeAudit::new();
            admit_eps_mu_tau_witness(&mut audit, context, lhs);
            Ok(audit)
        }
    }
}

#[cfg(test)]
mod v3_final_tests {
    use super::*;
    use crate::diakrisis_bridge::BridgeId;
    use verum_common::Heap;

    fn var(n: &str) -> CoreTerm {
        CoreTerm::Var(Text::from(n))
    }

    fn eps(t: CoreTerm) -> CoreTerm {
        CoreTerm::EpsilonOf(Heap::new(t))
    }

    fn alpha(t: CoreTerm) -> CoreTerm {
        CoreTerm::AlphaOf(Heap::new(t))
    }

    #[test]
    fn v3_final_admits_structural_identity_with_empty_audit() {
        let f = var("F");
        let audit = check_eps_mu_coherence_v3_final(&f, &f, "structural id").unwrap();
        assert!(
            audit.is_decidable(),
            "structural identity must be decidable in V3-final"
        );
    }

    #[test]
    fn v3_final_admits_canonical_naturality_identity_with_empty_audit() {
        // (EpsilonOf(F), AlphaOf(EpsilonOf(F))) — identity sub-case.
        let f = var("F");
        let lhs = eps(f.clone());
        let rhs = alpha(eps(f.clone()));
        let audit = check_eps_mu_coherence_v3_final(&lhs, &rhs, "K-Eps-Mu identity").unwrap();
        assert!(
            audit.is_decidable(),
            "canonical identity sub-case must be decidable"
        );
    }

    #[test]
    fn v3_final_records_a_3_for_non_identity_canonical_pair() {
        // Non-identity canonical naturality square that clears V3-
        // incremental gates: M_α and α have different structure but
        // matching depth + free-vars + non-β-equal. Since variables
        // are atomic with depth 0 and no free-vars beyond the var
        // name itself, we craft (EpsilonOf(F), AlphaOf(EpsilonOf(G)))
        // where F != G but same structural shape.
        //

        // Both F and G are atomic Var with depth 0 — passes
        // gate (a). free_vars(F) = {F}, free_vars(G) = {G} — they DIFFER,
        // so REJECTS (gate b). This means it shouldn't
        // reach the bridge admit path. Let's instead use F twice on lhs
        // then a structurally-same shape wrapping a β-redex.
        //

        // Actually the cleanest non-identity case that clears V3-
        // incremental is when M_α and α_rhs have the SAME free vars +
        // SAME depth but are NOT structurally equal AND NOT β-equal.
        // Constructing such a pair requires careful term shaping.
        //

        // Simplest: M_α = App(Var("id"), Var("F")) and α_rhs = App(Var("id"), Var("F")).
        // But those ARE structurally equal — caught by identity case.
        //

        // Use App(F, x) on one side, x on the other with same fvs:
        // m_α = App(Var("F"), Var("x")) ; depth 0, fvs {F, x}
        // α_rhs needs same fvs {F, x} and same depth.
        //  α_rhs = App(Var("x"), Var("F")) ; depth 0, fvs {F, x}, distinct shape.
        //

        // Not β-equal (no Lam to reduce). admits.
        // routes through the bridge admit.
        let m_alpha = CoreTerm::App(Heap::new(var("F")), Heap::new(var("x")));
        let alpha_rhs = CoreTerm::App(Heap::new(var("x")), Heap::new(var("F")));
        let lhs = eps(m_alpha);
        let rhs = alpha(eps(alpha_rhs));
        let audit = check_eps_mu_coherence_v3_final(&lhs, &rhs, "non-identity").unwrap();
        assert!(
            !audit.is_decidable(),
            "non-identity case must record an A-3 admit"
        );
        let admits = audit.admits();
        assert_eq!(admits.len(), 1);
        assert_eq!(admits[0].bridge, BridgeId::EpsMuTauWitness);
    }

    #[test]
    fn v3_final_rejects_depth_mismatch() {
        // rejects on depth mismatch — must
        // surface the same rejection (is strictly stronger,
        // not strictly weaker).
        // ModalBox bumps depth by 1; if lhs has Box and rhs doesn't,
        // depths differ → rejects via gate (a).
        let f = var("F");
        let lhs = eps(CoreTerm::ModalBox(Heap::new(f.clone())));
        let rhs = alpha(eps(f));
        let result = check_eps_mu_coherence_v3_final(&lhs, &rhs, "depth-mismatch");
        assert!(
            result.is_err(),
            "depth-mismatch must be rejected by V3-final too"
        );
    }

    #[test]
    fn v3_final_rejects_free_var_mismatch() {
        // Same depth (both depth-0), DIFFERENT free vars → gate (b) rejects.
        // m_α = Var("F"), α_rhs = Var("G") — fvs differ.
        let lhs = eps(var("F"));
        let rhs = alpha(eps(var("G")));
        let result = check_eps_mu_coherence_v3_final(&lhs, &rhs, "free-var-mismatch");
        assert!(
            result.is_err(),
            "free-var-mismatch must be rejected by V3-final too"
        );
    }

    #[test]
    fn v3_final_rejects_malformed_pair() {
        // (EpsilonOf(F), AlphaOf(Var("G"))) — inner of AlphaOf is
        // not an EpsilonOf, so rejects shape.
        let lhs = eps(var("F"));
        let rhs = alpha(var("G"));
        let result = check_eps_mu_coherence_v3_final(&lhs, &rhs, "malformed");
        assert!(result.is_err());
    }

    #[test]
    fn v3_final_audit_records_one_admit_per_bridge_invocation() {
        // Audit dedup: the same callsite invoking the same bridge
        // logs once. We invoke the function twice on the same pair
        // — each invocation gets its OWN BridgeAudit, so the
        // single-context-single-admit invariant is per-call.
        let m_alpha = CoreTerm::App(Heap::new(var("F")), Heap::new(var("x")));
        let alpha_rhs = CoreTerm::App(Heap::new(var("x")), Heap::new(var("F")));
        let lhs = eps(m_alpha);
        let rhs = alpha(eps(alpha_rhs));
        let audit1 = check_eps_mu_coherence_v3_final(&lhs, &rhs, "ctx-A").unwrap();
        let audit2 = check_eps_mu_coherence_v3_final(&lhs, &rhs, "ctx-B").unwrap();
        assert_eq!(audit1.admits().len(), 1);
        assert_eq!(audit2.admits().len(), 1);
        assert_ne!(
            audit1.admits()[0].context.as_str(),
            audit2.admits()[0].context.as_str(),
            "different contexts must produce distinct audit entries"
        );
    }

    // -------------------------------------------------------------------------
    // Fail-closed K-Eps-Mu soundness + LCF witness positive & negative controls
    // -------------------------------------------------------------------------

    #[test]
    fn negative_control_check_eps_mu_coherence_rejects_unproven_same_depth_same_fvs() {
        // Same modal depth (0) and identical free-variable set {F, x},
        // yet App(F, x) and App(x, F) are NOT definitionally equal and
        // carry NO coherence derivation. Fail-closed check_eps_mu_coherence
        // MUST reject!
        let m_alpha = CoreTerm::App(Heap::new(var("F")), Heap::new(var("x")));
        let alpha_rhs = CoreTerm::App(Heap::new(var("x")), Heap::new(var("F")));
        let lhs = eps(m_alpha);
        let rhs = alpha(eps(alpha_rhs));

        let err = check_eps_mu_coherence(&lhs, &rhs, "swapped-app")
            .expect_err("unproven non-identity coherence must fail closed");
        match err {
            KernelError::EpsMuNaturalityFailed { context } => {
                assert!(
                    context.as_str().contains("unproven K-Eps-Mu naturality"),
                    "diagnostic must state unproven obligation: {}",
                    context
                );
            }
            other => panic!("expected EpsMuNaturalityFailed, got {:?}", other),
        }

        // Also reject swapped Pair(a, b) vs Pair(b, a).
        let lhs_pair = eps(CoreTerm::Pair(Heap::new(var("a")), Heap::new(var("b"))));
        let rhs_pair = alpha(eps(CoreTerm::Pair(Heap::new(var("b")), Heap::new(var("a")))));
        assert!(
            check_eps_mu_coherence(&lhs_pair, &rhs_pair, "swapped-pair").is_err(),
            "swapped Pair with matching depth/fvs must fail closed"
        );

        // Also reject matching modal depth > 0 with non-equivalent bodies.
        let lhs_box = eps(CoreTerm::ModalBox(Heap::new(CoreTerm::App(
            Heap::new(var("F")),
            Heap::new(var("x")),
        ))));
        let rhs_box = alpha(eps(CoreTerm::ModalBox(Heap::new(CoreTerm::App(
            Heap::new(var("x")),
            Heap::new(var("F")),
        )))));
        assert!(
            check_eps_mu_coherence(&lhs_box, &rhs_box, "modal-swapped-app").is_err(),
            "depth-1 non-equivalent pair must fail closed"
        );
    }

    #[test]
    fn check_eps_mu_coherence_accepts_beta_reducible_identity() {
        // M_α = (λy. y) α ≡_β α — genuine definitional identity square.
        let a = var("α");
        let beta_id_a = CoreTerm::App(
            Heap::new(CoreTerm::Lam {
                binder: Text::from("y"),
                domain: Heap::new(CoreTerm::Universe(crate::UniverseLevel::Concrete(0))),
                body: Heap::new(var("y")),
            }),
            Heap::new(a.clone()),
        );
        let lhs = eps(beta_id_a);
        let rhs = alpha(eps(a));
        assert!(check_eps_mu_coherence(&lhs, &rhs, "beta-identity").is_ok());
    }

    #[test]
    fn check_eps_mu_coherence_with_checked_path_witness_positive_and_negative_controls() {
        let u0 = CoreTerm::Universe(crate::UniverseLevel::Concrete(0));
        let ty_a = var("A");
        let a_to_a = CoreTerm::Pi {
            binder: Text::from("_"),
            domain: Heap::new(ty_a.clone()),
            codomain: Heap::new(ty_a.clone()),
        };

        let m_alpha = CoreTerm::App(Heap::new(var("M")), Heap::new(var("x")));
        let alpha_rhs = CoreTerm::App(Heap::new(var("x")), Heap::new(var("M")));
        // Make both well-typed at A: M : A -> A, x : A, so let's use
        // M_α = App(f, App(g, x)) and α = App(g, App(f, x)) where f, g : A -> A, x : A.
        let _ = (m_alpha, alpha_rhs);
        let fgx = CoreTerm::App(
            Heap::new(var("f")),
            Heap::new(CoreTerm::App(Heap::new(var("g")), Heap::new(var("x")))),
        );
        let gfx = CoreTerm::App(
            Heap::new(var("g")),
            Heap::new(CoreTerm::App(Heap::new(var("f")), Heap::new(var("x")))),
        );
        let lhs = eps(fgx);
        let rhs = alpha(eps(gfx));

        // Without witness, fail-closed check_eps_mu_coherence rejects.
        assert!(check_eps_mu_coherence(&lhs, &rhs, "fgx-vs-gfx-unwitnessed").is_err());

        let expected_path_ty = CoreTerm::PathTy {
            carrier: Heap::new(ty_a.clone()),
            lhs: Heap::new(lhs.clone()),
            rhs: Heap::new(rhs.clone()),
        };
        let wrong_path_ty = CoreTerm::PathTy {
            carrier: Heap::new(ty_a.clone()),
            lhs: Heap::new(lhs.clone()),
            rhs: Heap::new(lhs.clone()),
        };

        let ctx = Context::new()
            .extend(Text::from("A"), u0)
            .extend(Text::from("f"), a_to_a.clone())
            .extend(Text::from("g"), a_to_a)
            .extend(Text::from("x"), ty_a.clone())
            .extend(Text::from("tau_valid"), expected_path_ty)
            .extend(Text::from("tau_wrong_rhs"), wrong_path_ty);
        let axioms = AxiomRegistry::new();

        // Positive control: genuine LCF-checked path witness accepted.
        let good = EpsMuCoherenceWitness::CheckedPath {
            carrier: ty_a.clone(),
            proof_term: var("tau_valid"),
        };
        assert!(
            check_eps_mu_coherence_with_witness(&lhs, &rhs, &good, &ctx, &axioms, "good-witness")
                .is_ok()
        );

        // Negative control 1: witness for wrong endpoints rejected.
        let wrong_end = EpsMuCoherenceWitness::CheckedPath {
            carrier: ty_a.clone(),
            proof_term: var("tau_wrong_rhs"),
        };
        assert!(
            check_eps_mu_coherence_with_witness(
                &lhs,
                &rhs,
                &wrong_end,
                &ctx,
                &axioms,
                "wrong-endpoints"
            )
            .is_err()
        );

        // Negative control 2: forged Refl(lhs) when lhs != rhs rejected.
        let forged_refl = EpsMuCoherenceWitness::CheckedPath {
            carrier: ty_a.clone(),
            proof_term: CoreTerm::Refl(Heap::new(lhs.clone())),
        };
        assert!(
            check_eps_mu_coherence_with_witness(
                &lhs,
                &rhs,
                &forged_refl,
                &ctx,
                &axioms,
                "forged-refl"
            )
            .is_err()
        );

        // Negative control 3: unbound witness term rejected.
        let unbound = EpsMuCoherenceWitness::CheckedPath {
            carrier: ty_a,
            proof_term: var("nonexistent_proof"),
        };
        assert!(
            check_eps_mu_coherence_with_witness(&lhs, &rhs, &unbound, &ctx, &axioms, "unbound")
                .is_err()
        );
    }

    #[test]
    fn check_eps_mu_coherence_with_intertwining_pair_witness_positive_and_negative_controls() {
        let u0 = CoreTerm::Universe(crate::UniverseLevel::Concrete(0));
        let ty_a = var("A");
        let a_to_a = CoreTerm::Pi {
            binder: Text::from("_"),
            domain: Heap::new(ty_a.clone()),
            codomain: Heap::new(ty_a.clone()),
        };

        // Choose m_functor = λz:A. f(z), α = f(x) vs M_α = f(f(x)) — same depth (0),
        // same free vars {f, x}, non-identical!
        let fx = CoreTerm::App(Heap::new(var("f")), Heap::new(var("x")));
        let ffx = CoreTerm::App(Heap::new(var("f")), Heap::new(fx.clone()));
        let m_functor = CoreTerm::Lam {
            binder: Text::from("z"),
            domain: Heap::new(ty_a.clone()),
            body: Heap::new(CoreTerm::App(Heap::new(var("f")), Heap::new(var("z")))),
        };
        let lhs = eps(ffx);
        let rhs = alpha(eps(fx.clone()));
        let perf_mid = CoreTerm::App(Heap::new(var("A_perf")), Heap::new(eps(fx.clone())));

        let applied_m_alpha = CoreTerm::App(Heap::new(m_functor.clone()), Heap::new(fx.clone()));
        let sigma_ty = CoreTerm::PathTy {
            carrier: Heap::new(ty_a.clone()),
            lhs: Heap::new(eps(applied_m_alpha)),
            rhs: Heap::new(perf_mid.clone()),
        };
        let pi_ty = CoreTerm::PathTy {
            carrier: Heap::new(ty_a.clone()),
            lhs: Heap::new(perf_mid.clone()),
            rhs: Heap::new(rhs.clone()),
        };

        let ctx = Context::new()
            .extend(Text::from("A"), u0)
            .extend(Text::from("f"), a_to_a.clone())
            .extend(Text::from("A_perf"), a_to_a)
            .extend(Text::from("x"), ty_a.clone())
            .extend(Text::from("sigma_ok"), sigma_ty)
            .extend(Text::from("pi_ok"), pi_ty);
        let axioms = AxiomRegistry::new();

        // Positive control: valid (M, σ_α, π_α) intertwining witness accepted.
        let good_pair = EpsMuCoherenceWitness::IntertwiningPair {
            carrier: ty_a.clone(),
            m_functor: m_functor.clone(),
            perf_of_eps_alpha: perf_mid.clone(),
            sigma_alpha: var("sigma_ok"),
            pi_alpha: var("pi_ok"),
        };
        assert!(
            check_eps_mu_coherence_with_witness(
                &lhs,
                &rhs,
                &good_pair,
                &ctx,
                &axioms,
                "intertwining-ok"
            )
            .is_ok()
        );

        // Negative control 1: wrong m_functor (identity λz. z does not produce f(f(x))).
        let bad_functor = EpsMuCoherenceWitness::IntertwiningPair {
            carrier: ty_a.clone(),
            m_functor: CoreTerm::Lam {
                binder: Text::from("z"),
                domain: Heap::new(ty_a.clone()),
                body: Heap::new(var("z")),
            },
            perf_of_eps_alpha: perf_mid.clone(),
            sigma_alpha: var("sigma_ok"),
            pi_alpha: var("pi_ok"),
        };
        assert!(
            check_eps_mu_coherence_with_witness(
                &lhs,
                &rhs,
                &bad_functor,
                &ctx,
                &axioms,
                "bad-functor"
            )
            .is_err()
        );

        // Negative control 2: swapped σ_α / π_α fails LCF check.
        let swapped = EpsMuCoherenceWitness::IntertwiningPair {
            carrier: ty_a,
            m_functor,
            perf_of_eps_alpha: perf_mid,
            sigma_alpha: var("pi_ok"),
            pi_alpha: var("sigma_ok"),
        };
        assert!(
            check_eps_mu_coherence_with_witness(&lhs, &rhs, &swapped, &ctx, &axioms, "swapped")
                .is_err()
        );
    }
}
