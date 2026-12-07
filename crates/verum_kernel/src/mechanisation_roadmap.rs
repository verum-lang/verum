//! HTT + Adámek-Rosický mechanisation roadmap — honest obligation tracking.
//!
//! ## What this delivers
//!
//! Lurie's *Higher Topos Theory* (HTT) and Adámek & Rosický's
//! *Locally Presentable and Accessible Categories* (AR 1994) are the
//! two load-bearing reference texts for Verum's (∞,1)-categorical
//! kernel layer. Full mechanisation of either is a multi-decade
//! community project — the kernel exposes a structured roadmap that:
//!
//!  1. Enumerates each chapter / section's honest mechanisation status.
//!  2. Distinguishes genuinely kernel-verified [`MechanisationStatus::Mechanised`]
//!     entries from [`MechanisationStatus::SkeletonOnly`] (V0 bare-`bool`
//!     structural placeholders) and [`MechanisationStatus::Partial`] entries.
//!  3. Allows `verum audit --htt-roadmap` and
//!     `verum audit --adamek-rosicky-roadmap` to surface the truthful
//!     open-obligation table.
//!  4. Ensures [`msfs_self_contained`] returns `true` ONLY when every in-scope
//!     MSFS entry is fully [`MechanisationStatus::Mechanised`] (never while
//!     `Partial`, `SkeletonOnly`, `AxiomCited`, or `Pending` obligations remain).

use serde::{Deserialize, Serialize};
use verum_common::Text;

// =============================================================================
// Roadmap surface
// =============================================================================

/// Per-section mechanisation status.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum MechanisationStatus {
    /// Section is genuinely mechanised in-kernel with verified derivations /
    /// proof terms rather than unchecked boolean flags.
    Mechanised,
    /// Section is partially mechanised: some algorithmic diagnostics exist,
    /// but key obligations remain unverified. Counts as an OPEN obligation.
    Partial,
    /// Section has only a V0 bare-`bool` structural skeleton in-kernel
    /// (unchecked witness flags such as `has_universal_property: bool`).
    /// Counts as an OPEN obligation, NOT satisfied.
    SkeletonOnly,
    /// Section is admitted via a paper-cited framework axiom; no
    /// algorithmic content yet.
    AxiomCited,
    /// Section is not yet covered by any kernel surface.
    Pending,
    /// Section is **outside the MSFS dependency closure**: not cited
    /// by any MSFS proof body, deferred to Diakrisis (sequel preprint)
    /// or to the multi-decade HTT/AR mechanisation community track.
    OutOfScopeForMsfs,
}

impl MechanisationStatus {
    /// Canonical kebab-case name of the status (used by audit
    /// reports + the `verum audit --kernel-rules` CLI surface).
    pub fn name(self) -> &'static str {
        match self {
            MechanisationStatus::Mechanised => "mechanised",
            MechanisationStatus::Partial => "partial",
            MechanisationStatus::SkeletonOnly => "skeleton-only",
            MechanisationStatus::AxiomCited => "axiom-cited",
            MechanisationStatus::Pending => "pending",
            MechanisationStatus::OutOfScopeForMsfs => "out-of-scope-for-MSFS",
        }
    }

    /// True ONLY for fully [`MechanisationStatus::Mechanised`] entries.
    /// `Partial`, `SkeletonOnly`, `AxiomCited`, `Pending`, and
    /// `OutOfScopeForMsfs` are NOT satisfied mechanisations.
    pub fn is_satisfied(self) -> bool {
        matches!(self, MechanisationStatus::Mechanised)
    }

    /// True iff this entry counts against the MSFS dependency closure.
    /// `OutOfScopeForMsfs` returns false — it is excluded from the
    /// MSFS self-containment audit.
    pub fn counts_for_msfs(self) -> bool {
        !matches!(self, MechanisationStatus::OutOfScopeForMsfs)
    }
}

/// A single roadmap entry: chapter/section identifier + mechanisation
/// status + links to the kernel module(s) that discharge it.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct RoadmapEntry {
    /// Section identifier (e.g. "HTT 1.2.1" or "AR 1.26").
    pub section: Text,
    /// Human-readable title.
    pub title: Text,
    /// Current mechanisation status.
    pub status: MechanisationStatus,
    /// Kernel module(s) that discharge or scaffold this section
    /// (empty when status is Pending).
    pub kernel_modules: Text,
}

impl RoadmapEntry {
    /// Construct a fully-mechanised roadmap entry — `status = Mechanised`,
    /// with the discharging kernel module(s) recorded.
    pub fn mechanised(
        section: impl Into<Text>,
        title: impl Into<Text>,
        modules: impl Into<Text>,
    ) -> Self {
        Self {
            section: section.into(),
            title: title.into(),
            status: MechanisationStatus::Mechanised,
            kernel_modules: modules.into(),
        }
    }

    /// Construct a V0 bare-`bool` skeleton roadmap entry — `status = SkeletonOnly`,
    /// recording the scaffold module(s) while honestly tracking the section as
    /// an open mechanisation obligation.
    pub fn skeleton_only(
        section: impl Into<Text>,
        title: impl Into<Text>,
        modules: impl Into<Text>,
    ) -> Self {
        Self {
            section: section.into(),
            title: title.into(),
            status: MechanisationStatus::SkeletonOnly,
            kernel_modules: modules.into(),
        }
    }

    /// Construct a still-pending roadmap entry — `status = Pending`,
    /// with no kernel modules attributed yet.
    pub fn pending(section: impl Into<Text>, title: impl Into<Text>) -> Self {
        Self {
            section: section.into(),
            title: title.into(),
            status: MechanisationStatus::Pending,
            kernel_modules: Text::from(""),
        }
    }
}

// =============================================================================
// HTT roadmap (Lurie 2009, *Higher Topos Theory*)
// =============================================================================

/// Build the HTT mechanisation roadmap as it stands at this Verum
/// release. Per-chapter/section entries; iteration order matches
/// HTT's table of contents.
///
/// The 15 in-scope HTT sections currently map to V0 structural/bare-`bool`
/// skeleton modules (`yoneda`, `whitehead`, `limits_colimits`,
/// `cartesian_fibration`, `grothendieck`, `reflective_subcategory`,
/// `factorisation`, `adjoint_functor`, `truncation`, `infinity_topos`), so
/// they are honestly classified as [`MechanisationStatus::SkeletonOnly`] until
/// kernel-checked derivations replace their boolean flags.
pub fn htt_roadmap() -> Vec<RoadmapEntry> {
    vec![
        RoadmapEntry::skeleton_only(
            "HTT 1.2.1",
            "Yoneda embedding y: C → PSh(C) (V0 bare-bool skeleton)",
            "yoneda::yoneda_embedding",
        ),
        RoadmapEntry::skeleton_only(
            "HTT 1.2.4.3",
            "Whitehead criterion (weak ⟺ honest in Kan complex; V0 bare-bool skeleton)",
            "whitehead::weak_equivalence_lifts_in_kan_complex",
        ),
        RoadmapEntry::skeleton_only(
            "HTT 1.2.13",
            "Limits and colimits of (∞,1)-functors (V0 bare-bool skeleton)",
            "limits_colimits::compute_limit_in_psh",
        ),
        RoadmapEntry::skeleton_only(
            "HTT 3.1",
            "Cartesian fibrations of ∞-categories (V0 bare-bool skeleton)",
            "cartesian_fibration::CartesianFibration",
        ),
        RoadmapEntry::skeleton_only(
            "HTT 3.2.0.1",
            "Straightening / Unstraightening equivalence (V0 bare-bool skeleton)",
            "cartesian_fibration::build_straightening_equivalence",
        ),
        RoadmapEntry::skeleton_only(
            "HTT 4.3.3.7",
            "Kan extensions in ∞-categories (V0 bare-bool skeleton)",
            "yoneda::build_kan_extension",
        ),
        RoadmapEntry::skeleton_only(
            "HTT 4.4 (limits via small-object)",
            "Pullbacks/Pushouts/Equalisers/Coequalisers (V0 bare-bool skeleton)",
            "limits_colimits::{build_pullback, build_pushout, build_equaliser, build_coequaliser}",
        ),
        RoadmapEntry::skeleton_only(
            "HTT 5.1.4",
            "∞-Grothendieck construction (V0 bare-bool skeleton)",
            "grothendieck::build_grothendieck",
        ),
        RoadmapEntry::skeleton_only(
            "HTT 5.2.7",
            "Reflective subcategories (V0 bare-bool skeleton)",
            "reflective_subcategory::build_reflective_subcategory",
        ),
        RoadmapEntry::skeleton_only(
            "HTT 5.2.8",
            "Stable factorisation systems (V0 bare-bool skeleton)",
            "factorisation::FactorisationSystem",
        ),
        RoadmapEntry::skeleton_only(
            "HTT 5.5 (universe ascent)",
            "Presheaf categories live one universe up (V0 bare-bool skeleton)",
            "yoneda::presheaf_category + ordinal::next_inaccessible",
        ),
        RoadmapEntry::skeleton_only(
            "HTT 5.5.2.9",
            "Special Adjoint Functor Theorem (SAFT; V0 bare-bool skeleton)",
            "adjoint_functor::build_adjunction",
        ),
        RoadmapEntry::skeleton_only(
            "HTT 5.5.3.5",
            "Presheaf categories are bicomplete (V0 bare-bool skeleton)",
            "limits_colimits::presheaf_is_bicomplete",
        ),
        RoadmapEntry::skeleton_only(
            "HTT 5.5.6",
            "n-truncation operators (V0 bare-bool skeleton)",
            "truncation::truncate_to_level",
        ),
        RoadmapEntry::skeleton_only(
            "HTT 6.1",
            "(∞,1)-topoi (Giraud's theorem; V0 bare-bool skeleton)",
            "infinity_topos::build_infinity_topos",
        ),
        RoadmapEntry {
            section: Text::from("HTT 7 (sheaves of spaces)"),
            title: Text::from("Sheaves on (∞,1)-sites — NOT cited by MSFS; reserved for Diakrisis"),
            status: MechanisationStatus::OutOfScopeForMsfs,
            kernel_modules: Text::from(""),
        },
        RoadmapEntry {
            section: Text::from("HTT App. A (model-categorical foundations)"),
            title: Text::from(
                "Quillen model structures + simplicial sets — peripheral to MSFS (one of four equivalent presentations, paper §A); not cited as load-bearing",
            ),
            status: MechanisationStatus::OutOfScopeForMsfs,
            kernel_modules: Text::from(
                "framework axioms in core.math.frameworks.lurie_htt (legacy admissions)",
            ),
        },
    ]
}

// =============================================================================
// Adámek-Rosický 1994 roadmap
// =============================================================================

/// Build the AR 1994 mechanisation roadmap. Per-section entries
/// with the chapter/page citation.
pub fn adamek_rosicky_roadmap() -> Vec<RoadmapEntry> {
    vec![
        RoadmapEntry {
            section: "AR 1.26".into(),
            title: "Rank hypotheses for filtered colimits in accessible categories".into(),
            status: MechanisationStatus::Partial,
            kernel_modules: "accessibility::check_filtered_diagram_scope (rank diagnostics)".into(),
        },
        RoadmapEntry {
            section: Text::from("AR 2.6"),
            title: Text::from("Reflexion of accessible category to a presentable one"),
            status: MechanisationStatus::Partial,
            kernel_modules: Text::from(
                "reflective_subcategory::build_reflective_subcategory + accessibility::check_filtered_diagram_scope",
            ),
        },
        RoadmapEntry {
            section: Text::from("AR 2.39 (locally presentable)"),
            title: Text::from(
                "Characterisation of locally presentable categories — MSFS uses LP-categories ABSTRACTLY (κ-presentable + filtered colimits); informal App. A background",
            ),
            status: MechanisationStatus::OutOfScopeForMsfs,
            kernel_modules: Text::from(
                "(meta-characterisation; constructive content tracked under AR 1.26 + AR 5.5.4)",
            ),
        },
        RoadmapEntry::skeleton_only(
            "AR 5.5.4 (Adjoint Functor)",
            "AFT for presentable categories (V0 bare-bool skeleton)",
            "adjoint_functor::build_adjunction",
        ),
        RoadmapEntry {
            section: Text::from("AR Ch.4 (sketches)"),
            title: Text::from(
                "Sketches and accessible models — MSFS uses Ch.2 (locally presentable categories), NOT Ch.4; reserved for Diakrisis",
            ),
            status: MechanisationStatus::OutOfScopeForMsfs,
            kernel_modules: Text::from(""),
        },
        RoadmapEntry {
            section: Text::from("AR Ch.2 (locally presentable categories)"),
            title: Text::from(
                "Adámek-Rosický 1994 Chapter 2 — accessibility-theoretic treatment of locally presentable categories (MSFS App. A informal cite)",
            ),
            status: MechanisationStatus::Partial,
            kernel_modules: Text::from(
                "accessibility::check_filtered_diagram_scope + adjoint_functor::build_adjunction",
            ),
        },
        RoadmapEntry {
            section: Text::from("AR App. (set-theoretic prerequisites)"),
            title: Text::from(
                "Vopěnka's principle, large cardinals beyond κ_2 — NOT cited by MSFS (paper convention is ZFC + 2 inaccessibles only); reserved for Diakrisis advanced extensions",
            ),
            status: MechanisationStatus::OutOfScopeForMsfs,
            kernel_modules: Text::from("zfc_self_recognition (κ_1, κ_2 only)"),
        },
    ]
}

// =============================================================================
// Coverage statistics
// =============================================================================

/// Mechanisation coverage report for a roadmap.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CoverageReport {
    /// Total number of entries in the roadmap.
    pub total: u32,
    /// Number of genuinely `Mechanised` entries.
    pub mechanised: u32,
    /// Number of `Partial` entries (open obligations).
    pub partial: u32,
    /// Number of `SkeletonOnly` bare-`bool` entries (open obligations).
    pub skeleton_only: u32,
    /// Number of `AxiomCited` entries (open obligations).
    pub axiom_cited: u32,
    /// Number of `Pending` entries (open obligations).
    pub pending: u32,
    /// Number of `OutOfScopeForMsfs` entries (excluded from MSFS gap count).
    pub out_of_scope: u32,
}

impl CoverageReport {
    /// Compute coverage from a list of entries.
    pub fn compute(entries: &[RoadmapEntry]) -> Self {
        let mut report = Self {
            total: entries.len() as u32,
            mechanised: 0,
            partial: 0,
            skeleton_only: 0,
            axiom_cited: 0,
            pending: 0,
            out_of_scope: 0,
        };
        for e in entries {
            match e.status {
                MechanisationStatus::Mechanised => report.mechanised += 1,
                MechanisationStatus::Partial => report.partial += 1,
                MechanisationStatus::SkeletonOnly => report.skeleton_only += 1,
                MechanisationStatus::AxiomCited => report.axiom_cited += 1,
                MechanisationStatus::Pending => report.pending += 1,
                MechanisationStatus::OutOfScopeForMsfs => report.out_of_scope += 1,
            }
        }
        report
    }

    /// Honest coverage ratio: `mechanised / (total - out_of_scope)`.
    /// Only genuinely [`MechanisationStatus::Mechanised`] entries satisfy
    /// coverage — `Partial` and `SkeletonOnly` entries are open obligations.
    pub fn coverage_ratio(&self) -> f64 {
        let denom = self.total.saturating_sub(self.out_of_scope);
        if denom == 0 {
            return 0.0;
        }
        self.mechanised as f64 / denom as f64
    }

    /// Number of entries in MSFS scope (excludes OutOfScopeForMsfs).
    pub fn msfs_scope_total(&self) -> u32 {
        self.total - self.out_of_scope
    }

    /// Number of open in-scope mechanisation obligations
    /// (`partial + skeleton_only + axiom_cited + pending`).
    pub fn open_obligations(&self) -> u32 {
        self.partial + self.skeleton_only + self.axiom_cited + self.pending
    }

    /// True iff every MSFS-scope entry is fully [`MechanisationStatus::Mechanised`]
    /// with ZERO `Partial`, `SkeletonOnly`, `AxiomCited`, or `Pending` obligations.
    pub fn msfs_self_contained(&self) -> bool {
        self.open_obligations() == 0
    }

    /// Render a one-line summary.
    pub fn summary(&self, label: &str) -> String {
        format!(
            "{}: {}/{} in-scope mechanised ({:.0}%); mechanised={}, partial={}, skeleton-only={}, axiom-cited={}, pending={}, out-of-scope-for-MSFS={}",
            label,
            self.mechanised,
            self.msfs_scope_total(),
            self.coverage_ratio() * 100.0,
            self.mechanised,
            self.partial,
            self.skeleton_only,
            self.axiom_cited,
            self.pending,
            self.out_of_scope,
        )
    }
}

// =============================================================================
// MSFS self-containment audit
// =============================================================================

/// **MSFS self-containment witness.** Aggregates the HTT and
/// Adámek-Rosický roadmaps into a single honest decision: is every
/// in-scope MSFS dependency genuinely [`MechanisationStatus::Mechanised`]
/// (zero `Partial`, `SkeletonOnly`, `AxiomCited`, or `Pending` entries)?
pub fn msfs_self_contained() -> bool {
    let htt = CoverageReport::compute(&htt_roadmap());
    let ar = CoverageReport::compute(&adamek_rosicky_roadmap());
    htt.msfs_self_contained() && ar.msfs_self_contained()
}

/// Dependencies of MSFS that are NOT yet genuinely mechanised. Returns the
/// list of `(lineage, section)` pairs for every in-scope entry with status
/// `Partial`, `SkeletonOnly`, `AxiomCited`, or `Pending`.
pub fn msfs_unmechanised_dependencies() -> Vec<(&'static str, Text)> {
    let mut gaps = Vec::new();
    for entry in htt_roadmap() {
        if entry.status.counts_for_msfs() && !entry.status.is_satisfied() {
            gaps.push(("HTT (Lurie 2009)", entry.section.clone()));
        }
    }
    for entry in adamek_rosicky_roadmap() {
        if entry.status.counts_for_msfs() && !entry.status.is_satisfied() {
            gaps.push(("AR (Adámek-Rosický 1994)", entry.section.clone()));
        }
    }
    gaps
}

#[cfg(test)]
mod tests {
    use super::*;

    // ----- HTT roadmap -----

    #[test]
    fn htt_roadmap_classifies_bare_bool_yoneda_as_skeleton_only() {
        let roadmap = htt_roadmap();
        let yoneda = roadmap
            .iter()
            .find(|e| e.section.as_str() == "HTT 1.2.1")
            .expect("HTT 1.2.1 must be in the roadmap");
        assert_eq!(yoneda.status, MechanisationStatus::SkeletonOnly);
        assert!(!yoneda.status.is_satisfied());
    }

    #[test]
    fn htt_roadmap_includes_topos_chapter_honestly_as_skeleton_only() {
        let roadmap = htt_roadmap();
        let topos = roadmap
            .iter()
            .find(|e| e.section.as_str() == "HTT 6.1")
            .expect("HTT 6.1 (topos) must be in roadmap");
        assert_eq!(topos.status, MechanisationStatus::SkeletonOnly);
        assert!(!topos.status.is_satisfied());
    }

    #[test]
    fn htt_roadmap_reports_honest_open_obligations() {
        let roadmap = htt_roadmap();
        let report = CoverageReport::compute(&roadmap);
        assert_eq!(report.mechanised, 0);
        assert_eq!(report.skeleton_only, 15);
        assert_eq!(report.out_of_scope, 2);
        assert_eq!(report.open_obligations(), 15);
        assert_eq!(report.coverage_ratio(), 0.0);
        assert!(!report.msfs_self_contained());
    }

    /// **Honest MSFS self-containment accounting (ARH-011).**
    ///
    /// While bare-`bool` skeleton modules (15 HTT + 1 AR) and `Partial`
    /// diagnostic modules (3 AR) remain open, `msfs_self_contained()` MUST
    /// return `false` and `msfs_unmechanised_dependencies()` MUST surface all
    /// 19 open obligations rather than falsely claiming 100% mechanisation.
    #[test]
    fn msfs_roadmap_honestly_reports_open_skeleton_and_partial_obligations() {
        let gaps = msfs_unmechanised_dependencies();
        assert_eq!(
            gaps.len(),
            19,
            "expected 15 HTT SkeletonOnly + 4 AR (3 Partial + 1 SkeletonOnly) = 19 open obligations; got {:?}",
            gaps
        );
        assert!(
            !msfs_self_contained(),
            "msfs_self_contained() must be false while SkeletonOnly or Partial entries remain"
        );
    }

    #[test]
    fn positive_control_fully_mechanised_plus_out_of_scope_is_self_contained() {
        let entries = vec![
            RoadmapEntry::mechanised("a", "A", "kernel::a"),
            RoadmapEntry {
                section: Text::from("z"),
                title: Text::from("Z out of scope"),
                status: MechanisationStatus::OutOfScopeForMsfs,
                kernel_modules: Text::from(""),
            },
        ];
        let r = CoverageReport::compute(&entries);
        assert_eq!(r.msfs_scope_total(), 1);
        assert_eq!(r.open_obligations(), 0);
        assert!(
            r.msfs_self_contained(),
            "Single mechanised + 1 out-of-scope should be MSFS-self-contained"
        );
        assert_eq!(
            r.coverage_ratio(),
            1.0,
            "Coverage ratio excludes out-of-scope from denominator"
        );
    }

    #[test]
    fn negative_controls_partial_skeleton_axiom_and_pending_defeat_self_containment() {
        for status in [
            MechanisationStatus::Partial,
            MechanisationStatus::SkeletonOnly,
            MechanisationStatus::AxiomCited,
            MechanisationStatus::Pending,
        ] {
            let entries = vec![
                RoadmapEntry::mechanised("a", "A", "kernel::a"),
                RoadmapEntry {
                    section: Text::from("b"),
                    title: Text::from("B open obligation"),
                    status,
                    kernel_modules: Text::from(""),
                },
            ];
            let r = CoverageReport::compute(&entries);
            assert!(
                !r.msfs_self_contained(),
                "{:?} entry must defeat MSFS self-containment",
                status
            );
            assert_eq!(r.open_obligations(), 1);
            assert_eq!(r.coverage_ratio(), 0.5);
        }
    }

    // ----- AR roadmap -----

    #[test]
    fn ar_roadmap_has_1_26_partial_and_5_5_4_skeleton_only() {
        let roadmap = adamek_rosicky_roadmap();
        let ar126 = roadmap
            .iter()
            .find(|e| e.section.as_str() == "AR 1.26")
            .expect("AR 1.26 must be in the roadmap");
        assert_eq!(ar126.status, MechanisationStatus::Partial);

        let ar554 = roadmap
            .iter()
            .find(|e| e.section.as_str().starts_with("AR 5.5.4"))
            .expect("AR 5.5.4 must be in the roadmap");
        assert_eq!(ar554.status, MechanisationStatus::SkeletonOnly);

        let report = CoverageReport::compute(&roadmap);
        assert_eq!(report.partial, 3);
        assert_eq!(report.skeleton_only, 1);
        assert_eq!(report.open_obligations(), 4);
        assert!(!report.msfs_self_contained());
    }

    // ----- CoverageReport -----

    #[test]
    fn coverage_report_sums_to_total() {
        let roadmap = htt_roadmap();
        let report = CoverageReport::compute(&roadmap);
        assert_eq!(
            report.total,
            report.mechanised
                + report.partial
                + report.skeleton_only
                + report.axiom_cited
                + report.pending
                + report.out_of_scope
        );
    }

    #[test]
    fn coverage_report_for_empty_is_zero() {
        let report = CoverageReport::compute(&[]);
        assert_eq!(report.total, 0);
        assert_eq!(report.coverage_ratio(), 0.0);
    }

    #[test]
    fn coverage_summary_renders_percentage_and_skeleton_only() {
        let roadmap = adamek_rosicky_roadmap();
        let report = CoverageReport::compute(&roadmap);
        let summary = report.summary("AR 1994");
        assert!(summary.contains("AR 1994"));
        assert!(summary.contains("%"));
        assert!(summary.contains("skeleton-only=1"));
    }

    #[test]
    fn mechanisation_status_satisfied_distinguishes_mechanised_from_partial_and_skeleton() {
        assert!(MechanisationStatus::Mechanised.is_satisfied());
        assert!(!MechanisationStatus::Partial.is_satisfied());
        assert!(!MechanisationStatus::SkeletonOnly.is_satisfied());
        assert!(!MechanisationStatus::AxiomCited.is_satisfied());
        assert!(!MechanisationStatus::Pending.is_satisfied());
        assert!(!MechanisationStatus::OutOfScopeForMsfs.is_satisfied());
    }
}
