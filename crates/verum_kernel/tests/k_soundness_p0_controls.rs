//! P0 mathematical soundness integration tests for `verum_kernel`.
//!
//! Pins the three foundational soundness invariants aligned with the
//! sibling MSFS, Diakrisis, and Math-Foundations corpora:
//!
//! 1. **Pre-localization Stage-1 `ε ⊣ α` asymmetry** (`round_trip`):
//!    `α(ε(x)) = x` holds unconditionally (`K-Adj-Unit`), while
//!    `ε(α(x))` does NOT reduce to arbitrary `x` (MSFS §10 Stage 1 /
//!    `ReifActAdjunction.lean`) unless `x` is a syntactic self-enactment
//!    `ε(F)` or explicitly authorized by a Stage-2 `LocalizationWitness`.
//! 2. **Fail-closed `K-Eps-Mu` coherence** (`eps_mu`):
//!    `check_eps_mu_coherence` rejects unproven non-identity pairs that
//!    pass necessary-only depth + free-variable checks, requiring a
//!    kernel-checked `EpsMuCoherenceWitness` (`verify_full`) for
//!    non-identity `M`.
//! 3. **Diakrisis §16 decidability boundary** (`diakrisis_bridge`):
//!    Theorem `16.7` establishes undecidability of general `~_gauge`
//!    equivalence (Novikov–Boone / Adian–Rabin, requiring an explicit
//!    `GaugeEquivalenceWitness` per Theorem `16.6`), whereas decidable
//!    canonical-representative selection (`16.5` / `16.10`) is strictly
//!    gated to the convergent fragment `D_conv` (Definition `16.3a`).

use verum_common::{Heap, List, Text};
use verum_kernel::{
    AxiomRegistry, BridgeAudit, BridgeId, Context, ConvergentFragmentCert, CoreTerm,
    DecidabilityRegime, EpsMuCoherenceWitness, EquationalPresentation, GaugeEquivalenceWitness,
    KernelError, LocalizationWitness, QuotientSelectionError, QuotientSelectionGate, UniverseLevel,
    canonical_form, canonical_form_localized, check_d_conv_membership, check_eps_mu_coherence,
    check_eps_mu_coherence_v3_final, check_eps_mu_coherence_with_witness, check_round_trip,
    check_round_trip_localized, check_round_trip_v2, check_round_trip_v2_localized,
    is_syntactic_self_enactment, select_quotient_representative,
};

fn var(name: &str) -> CoreTerm {
    CoreTerm::Var(Text::from(name))
}

fn eps(t: CoreTerm) -> CoreTerm {
    CoreTerm::EpsilonOf(Heap::new(t))
}

fn alpha(t: CoreTerm) -> CoreTerm {
    CoreTerm::AlphaOf(Heap::new(t))
}

// =============================================================================
// 1. Pre-localization ε ⊣ α asymmetry (MSFS §10 Stage 1 / ReifActAdjunction)
// =============================================================================

#[test]
fn p0_round_trip_preserves_alpha_epsilon_unit_and_blocks_arbitrary_epsilon_alpha() {
    let f = var("F");
    let env = var("budgetedEnv");

    // Positive control: α(ε(F)) = F holds unconditionally.
    let aef = alpha(eps(f.clone()));
    assert!(check_round_trip(&aef, &f, "unit-ok").is_ok());
    assert!(check_round_trip(&f, &aef, "unit-sym-ok").is_ok());
    let mut audit = BridgeAudit::new();
    assert_eq!(canonical_form(&aef, &mut audit, "unit-canon"), f);
    assert!(audit.is_decidable());

    // Semantic negative control: ε(α(budgetedEnv)) MUST NOT collapse to budgetedEnv.
    let ea_env = eps(alpha(env.clone()));
    assert!(!is_syntactic_self_enactment(&env));
    assert!(matches!(
        check_round_trip(&ea_env, &env, "pre-loc-reject"),
        Err(KernelError::RoundTripFailed { .. })
    ));
    assert!(matches!(
        check_round_trip(&env, &ea_env, "pre-loc-reject-sym"),
        Err(KernelError::RoundTripFailed { .. })
    ));
    assert!(matches!(
        check_round_trip_v2(&ea_env, &env, "pre-loc-v2-reject"),
        Err(KernelError::RoundTripFailed { .. })
    ));
    let mut audit2 = BridgeAudit::new();
    assert_eq!(canonical_form(&ea_env, &mut audit2, "pre-loc-canon"), ea_env);
    assert!(audit2.is_decidable());

    // Positive control: syntactic self-enactment ε(F) collapses ε(α(ε(F))) → ε(F).
    let syn_self = eps(f);
    let ea_syn = eps(alpha(syn_self.clone()));
    assert!(is_syntactic_self_enactment(&syn_self));
    assert!(check_round_trip(&ea_syn, &syn_self, "syn-self-ok").is_ok());
    assert!(check_round_trip(&syn_self, &ea_syn, "syn-self-sym-ok").is_ok());
    let mut audit3 = BridgeAudit::new();
    assert_eq!(canonical_form(&ea_syn, &mut audit3, "syn-self-canon"), syn_self);
    assert!(audit3.is_decidable());

    // Positive control: Stage-2 LocalizationWitness explicitly unlocks ε(α(E)) → E.
    let witness = LocalizationWitness::LocalizedEnactment {
        target: env.clone(),
        localization_basis: Text::from("MSFS-10.4-(O-AC1..4) / Pronk-BF1-BF5"),
        counit_inverse_witness: var("retraction_r_budgetedEnv"),
    };
    assert!(check_round_trip_localized(&ea_env, &env, Some(&witness), "stage2").is_ok());
    assert!(check_round_trip_v2_localized(&ea_env, &env, Some(&witness), "stage2-v2").is_ok());
    let mut audit4 = BridgeAudit::new();
    assert_eq!(
        canonical_form_localized(&ea_env, Some(&witness), &mut audit4, "stage2-canon"),
        env
    );
    assert!(audit4.is_decidable());

    // Semantic negative control: mismatched Stage-2 witness MUST NOT unlock ε(α(E)).
    let wrong_witness = LocalizationWitness::LocalizedEnactment {
        target: var("differentEnv"),
        localization_basis: Text::from("Pronk-BF1-BF5"),
        counit_inverse_witness: var("retraction_r_other"),
    };
    assert!(check_round_trip_localized(&ea_env, &env, Some(&wrong_witness), "wrong-loc").is_err());
    let mut audit5 = BridgeAudit::new();
    assert_eq!(
        canonical_form_localized(&ea_env, Some(&wrong_witness), &mut audit5, "wrong-loc-canon"),
        ea_env
    );
}

// =============================================================================
// 2. Fail-closed K-Eps-Mu coherence (Diakrisis Prop 5.1 [C] / MSFS O-AC2)
// =============================================================================

#[test]
fn p0_eps_mu_fails_closed_without_checked_witness() {
    let u0 = CoreTerm::Universe(UniverseLevel::Concrete(0));
    let ty_a = var("A");
    let a_to_a = CoreTerm::Pi {
        binder: Text::from("_"),
        domain: Heap::new(ty_a.clone()),
        codomain: Heap::new(ty_a.clone()),
    };

    // Unproven pair clearing both necessary checks (md^ω = 0, free_vars = {f, g, x}):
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

    // Semantic negative control: zero-admit check_eps_mu_coherence MUST reject.
    let err = check_eps_mu_coherence(&lhs, &rhs, "unproven-square")
        .expect_err("necessary-only checks must never silently yield Ok(())");
    assert!(matches!(err, KernelError::EpsMuNaturalityFailed { .. }));

    // Audit facade surfaces explicit Diakrisis A-3 admit (never claims decidable proof).
    let audit = check_eps_mu_coherence_v3_final(&lhs, &rhs, "bridge-audit")
        .expect("audit facade records explicit A-3 admit");
    assert!(!audit.is_decidable());
    assert_eq!(audit.admits().len(), 1);
    assert_eq!(audit.admits()[0].bridge, BridgeId::EpsMuTauWitness);

    // Positive control: verified LCF witness is accepted.
    let expected_ty = CoreTerm::PathTy {
        carrier: Heap::new(ty_a.clone()),
        lhs: Heap::new(lhs.clone()),
        rhs: Heap::new(rhs.clone()),
    };
    let ctx = Context::new()
        .extend(Text::from("A"), u0)
        .extend(Text::from("f"), a_to_a.clone())
        .extend(Text::from("g"), a_to_a)
        .extend(Text::from("x"), ty_a.clone())
        .extend(Text::from("tau_proof"), expected_ty);
    let axioms = AxiomRegistry::new();

    let good = EpsMuCoherenceWitness::CheckedPath {
        carrier: ty_a.clone(),
        proof_term: var("tau_proof"),
    };
    assert!(check_eps_mu_coherence_with_witness(&lhs, &rhs, &good, &ctx, &axioms, "ok").is_ok());

    // Semantic negative control: forged Refl witness is rejected by LCF verify_full.
    let forged = EpsMuCoherenceWitness::CheckedPath {
        carrier: ty_a,
        proof_term: CoreTerm::Refl(Heap::new(lhs.clone())),
    };
    assert!(
        check_eps_mu_coherence_with_witness(&lhs, &rhs, &forged, &ctx, &axioms, "forged").is_err()
    );
}

// =============================================================================
// 3. Diakrisis Theorem 16.7 (undecidable) vs Theorem 16.10 (decidable on D_conv)
// =============================================================================

#[test]
fn p0_diakrisis_bridge_separates_16_7_undecidability_from_16_10_d_conv() {
    // Theorem citations and decidability regimes must not be inverted.
    assert_eq!(
        BridgeId::QuotientCanonicalRepresentative.as_audit_str(),
        "diakrisis-16.10-dconv"
    );
    assert_eq!(
        BridgeId::QuotientCanonicalRepresentative.decidability_regime(),
        DecidabilityRegime::DecidableOnDConv
    );
    assert_eq!(
        BridgeId::GeneralGaugeEquivalenceWitness.as_audit_str(),
        "diakrisis-16.7-witness"
    );
    assert_eq!(
        BridgeId::GeneralGaugeEquivalenceWitness.decidability_regime(),
        DecidabilityRegime::UndecidableRequiresWitness
    );

    // Semantic negative control: finitely presented group (Theorem 16.7 Novikov–Boone)
    // is REJECTED from decidable D_conv quotient selection.
    let mut skel = List::new();
    skel.push(Text::from("GroupObj"));
    let non_dconv = ConvergentFragmentCert {
        presentation: EquationalPresentation::GeneralFinitelyAxiomatized {
            presentation_name: Text::from("Novikov-Boone <X | R>"),
        },
        finite_skeleton_objects: skel.clone(),
        gauge_orbit_bound: 1,
    };
    assert!(matches!(
        check_d_conv_membership(&non_dconv),
        Err(QuotientSelectionError::UndecidableOutsideDConv { .. })
    ));
    let mut audit_rej = BridgeAudit::new();
    let rej_gate = QuotientSelectionGate::ConvergentDConv(non_dconv);
    assert!(matches!(
        select_quotient_representative(&mut audit_rej, "nb-16.7", &var("g1"), &var("g2"), &rej_gate),
        Err(QuotientSelectionError::UndecidableOutsideDConv { .. })
    ));
    assert!(audit_rej.is_decidable());

    // Positive control 1: certified convergent TRS inside D_conv is accepted under Thm 16.5/16.10.
    let mut rules = List::new();
    rules.push(Text::from("modal_box_idem"));
    let d_conv = ConvergentFragmentCert {
        presentation: EquationalPresentation::ConvergentTrs {
            rule_names: rules,
            confluence_certificate: Text::from("Newman-joinable-critical-pairs"),
            termination_measure: Text::from("strict-subterm-KBO"),
        },
        finite_skeleton_objects: skel,
        gauge_orbit_bound: 4,
    };
    assert!(check_d_conv_membership(&d_conv).is_ok());
    let mut audit_dconv = BridgeAudit::new();
    let dconv_gate = QuotientSelectionGate::ConvergentDConv(d_conv);
    let rep = select_quotient_representative(
        &mut audit_dconv,
        "dconv-16.10",
        &var("q1"),
        &var("q2"),
        &dconv_gate,
    )
    .expect("certified D_conv quotient selection must succeed");
    assert_eq!(rep, var("q1"));
    assert_eq!(audit_dconv.admits().len(), 1);
    assert_eq!(
        audit_dconv.admits()[0].bridge,
        BridgeId::QuotientCanonicalRepresentative
    );

    // Positive control 2: general ~_gauge outside D_conv succeeds ONLY with an
    // explicit finite equivalence witness (Thm 16.6 Σ₁ verification).
    let witness = GaugeEquivalenceWitness {
        lhs: var("G1"),
        rhs: var("G2"),
        forward_morphism: var("iso_fwd"),
        inverse_morphism: var("iso_inv"),
        left_round_trip_cell: var("iso_eta"),
        right_round_trip_cell: var("iso_eps"),
    };
    let mut audit_wit = BridgeAudit::new();
    let wit_gate = QuotientSelectionGate::ExplicitGaugeWitness(witness);
    let rep_wit = select_quotient_representative(
        &mut audit_wit,
        "witness-16.6-16.7",
        &var("G1"),
        &var("G2"),
        &wit_gate,
    )
    .expect("explicit ~_gauge equivalence witness must succeed");
    assert_eq!(rep_wit, var("G1"));
    assert_eq!(audit_wit.admits().len(), 1);
    assert_eq!(
        audit_wit.admits()[0].bridge,
        BridgeId::GeneralGaugeEquivalenceWitness
    );
}
