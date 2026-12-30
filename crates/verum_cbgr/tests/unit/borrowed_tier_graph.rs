//! Shared graph input, independent per-pass state, and fully owned reports.
use super::{TierAnalysisConfig, TierAnalyzer, analyze_tiers, analyze_tiers_with_config};
use crate::analysis::{BasicBlock, BlockId, ControlFlowGraph, DefSite, RefId, UseeSite};
use crate::tier_types::{ReferenceTier, Tier0Reason};
use std::time::Duration;

fn graph() -> ControlFlowGraph {
    let mut entry = BasicBlock::empty(BlockId(0));
    let mut exit = BasicBlock::empty(BlockId(1));
    entry.successors.insert(exit.id);
    exit.predecessors.insert(entry.id);
    entry
        .definitions
        .push(DefSite::with_span(entry.id, RefId(5), true, (10, 12)));
    entry
        .definitions
        .push(DefSite::with_span(entry.id, RefId(8), true, (18, 20)));
    entry.uses.push(UseeSite::new(entry.id, RefId(5), false));
    exit.uses.push(UseeSite::new(exit.id, RefId(8), false));
    let mut cfg = ControlFlowGraph::new(entry.id, exit.id);
    cfg.add_block(entry);
    cfg.add_block(exit);
    cfg
}

#[test]
fn analyzers_borrow_one_graph_and_reports_outlive_it() {
    let (minimal, full) = {
        let cfg = graph();
        let config = TierAnalysisConfig::minimal();
        let fast = TierAnalyzer::with_config(&cfg, config.clone());
        let detailed = TierAnalyzer::new(&cfg);
        assert!(std::ptr::eq(fast.cfg, &cfg));
        assert!(std::ptr::eq(detailed.cfg, fast.cfg));
        let minimal = fast.analyze();
        let full = detailed.analyze();
        for (actual, via_api) in [
            (&minimal, analyze_tiers_with_config(&cfg, config)),
            (&full, analyze_tiers(&cfg)),
        ] {
            assert_eq!(actual.decisions, via_api.decisions);
            assert_eq!(actual.ref_to_span, via_api.ref_to_span);
            assert_eq!(actual.stats.tier0_reasons, via_api.stats.tier0_reasons);
            assert_eq!(actual.total_warnings(), via_api.total_warnings());
        }
        (minimal, full)
    };
    assert_eq!(minimal.get_tier(RefId(5)), ReferenceTier::tier1());
    assert_eq!(
        minimal.get_tier(RefId(8)),
        ReferenceTier::tier0(Tier0Reason::Escapes)
    );
    for (report, detailed) in [(&minimal, false), (&full, true)] {
        assert_eq!(report.get_span(RefId(5)), Some((10, 12)));
        assert_eq!(report.get_span(RefId(8)), Some((18, 20)));
        assert_eq!(report.stats.total_refs, 2);
        assert_eq!(report.ownership.is_some(), detailed);
        assert_eq!(report.concurrency.is_some(), detailed);
        assert_eq!(report.lifetime.is_some(), detailed);
        assert_eq!(report.nll.is_some(), detailed);
    }
}

#[test]
fn expiration_at_any_checkpoint_discards_every_partial_result() {
    // Two decision batches with a short tail. Local definitions must be
    // promotable in the minimal run so a stale promotion is observable.
    let mut cfg = graph();
    let entry = cfg.blocks.get_mut(&BlockId(0)).unwrap();
    for i in 0..64u32 {
        let start = 100 + 2 * i;
        entry.definitions.push(DefSite::with_span(
            entry.id,
            RefId(u64::from(start)),
            true,
            (start, start + 1),
        ));
    }
    for (config, passes) in [
        (TierAnalysisConfig::minimal(), 2usize),
        (TierAnalysisConfig::full(), 8),
    ] {
        let limit = Duration::from_millis(config.timeout_ms);
        let analyzer = TierAnalyzer::with_config(&cfg, config);
        let mut checkpoints = 0;
        let complete = analyzer.analyze_with_clock(|| {
            checkpoints += 1;
            limit // Exactly at the deadline is still in budget.
        });
        assert_eq!(complete.decisions.len(), 66);
        assert_eq!(complete.ref_to_span.len(), 66);
        assert_eq!(complete.ownership.is_some(), passes == 8);
        if passes == 2 {
            assert_eq!(complete.get_tier(RefId(5)), ReferenceTier::tier1());
        }

        // Expire at each pass boundary, in the middle of the decision
        // loop, and on the final check before returning the merged result.
        assert_eq!(checkpoints, passes + 2 + 1); // two batches, then publication
        for stop in 1..=checkpoints {
            let mut reads = 0;
            let timed_out = analyzer.analyze_with_clock(|| {
                reads += 1;
                if reads < stop {
                    Duration::ZERO
                } else {
                    limit + Duration::from_millis(1)
                }
            });
            assert_eq!(timed_out.ref_to_span, complete.ref_to_span);
            assert_eq!(timed_out.decisions.len(), 66);
            for id in complete.decisions.keys() {
                assert_eq!(
                    timed_out.get_tier(*id),
                    ReferenceTier::tier0(Tier0Reason::AnalysisTimeout)
                );
            }
            assert_eq!(timed_out.stats.functions_analyzed, 1);
            assert_eq!(timed_out.stats.total_refs, 66);
            assert_eq!(timed_out.stats.tier0_count, 66);
            assert_eq!(timed_out.stats.tier1_count + timed_out.stats.tier2_count, 0);
            assert_eq!(timed_out.stats.estimated_savings_ns, 0);
            assert_eq!(
                timed_out
                    .stats
                    .tier0_reasons
                    .get(&Tier0Reason::AnalysisTimeout),
                Some(&66)
            );
            assert!(timed_out.ownership.is_none());
            assert!(timed_out.concurrency.is_none());
            assert!(timed_out.lifetime.is_none());
            assert!(timed_out.nll.is_none());
        }
    }
}

#[test]
fn disabled_timeout_reads_the_clock_only_for_statistics() {
    let cfg = graph();
    let mut config = TierAnalysisConfig::minimal();
    config.timeout_ms = 0;
    let mut reads = 0;
    let result = TierAnalyzer::with_config(&cfg, config).analyze_with_clock(|| {
        reads += 1;
        Duration::from_secs(30)
    });
    assert_eq!(reads, 1);
    assert_eq!(result.stats.analysis_duration_us, 30_000_000);
    assert_eq!(result.get_tier(RefId(5)), ReferenceTier::tier1());
    assert_eq!(
        result.get_tier(RefId(8)),
        ReferenceTier::tier0(Tier0Reason::Escapes)
    );
}
