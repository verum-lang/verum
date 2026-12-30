//! Exercise the same CFG-consuming helper as both VBC emission paths.
use super::{CfgConstructor, ModuleCfg, TierAnalysisConfig, analyze_module_tiers};
use crate::phases::cfg_constructor::FunctionCfg;
use verum_cbgr::{
    Tier0Reason,
    analysis::{BasicBlock, BlockId, ControlFlowGraph, DefSite, FunctionId, RefId, UseeSite},
};
use verum_vbc::{codegen::ExprId, types::CbgrTier};

fn empty() -> ModuleCfg {
    ModuleCfg {
        functions: Default::default(),
        span_to_ref: Default::default(),
        ref_to_span: Default::default(),
    }
}

fn graph(start: u32, escapes: bool, handler: bool) -> FunctionCfg {
    let mut entry = BasicBlock::empty(BlockId(0));
    let mut exit = BasicBlock::empty(BlockId(1));
    entry.successors.insert(exit.id);
    exit.predecessors.insert(entry.id);
    entry.is_exception_handler = handler;
    // Local reference numbers deliberately restart in every function.
    entry.definitions.push(DefSite::with_span(
        entry.id,
        RefId(0),
        true,
        (start, start + 2),
    ));
    let block = if escapes { &mut exit } else { &mut entry };
    block.uses.push(UseeSite::new(block.id, RefId(0), false));
    let mut cfg = ControlFlowGraph::new(entry.id, exit.id);
    cfg.add_block(entry);
    cfg.add_block(exit);
    FunctionCfg {
        cfg,
        name: format!("probe_{start}"),
        def_count: 1,
        use_count: 1,
    }
}

#[test]
fn empty_and_single_function_keep_the_default_and_caller_policy() {
    for parallel in [false, true] {
        let mut config = TierAnalysisConfig::minimal();
        let zero = analyze_module_tiers(empty(), &config, parallel);
        assert!(zero.enabled);
        assert_eq!(zero.decision_count(), 0);
        assert_eq!(zero.get_tier_for_span(10, 12), CbgrTier::Tier0);
        for check in [false, true] {
            config.analyze_exception_paths = check;
            let mut module = empty();
            module
                .functions
                .insert(FunctionId(9), graph(10, false, true));
            let ctx = analyze_module_tiers(module, &config, parallel);
            assert_eq!(ctx.decision_count(), 1);
            let expected = if check {
                CbgrTier::Tier0
            } else {
                CbgrTier::Tier1
            };
            assert_eq!(ctx.get_tier_for_span(10, 12), expected);
            assert_eq!(
                ctx.get_tier0_reason(ExprId((10 << 32) | 12)),
                check.then_some(Tier0Reason::ExceptionPath)
            );
        }
    }
}

#[test]
fn worker_count_preserves_span_decisions_refusals_and_merge_order() {
    let mut config = TierAnalysisConfig::minimal();
    config.analyze_exception_paths = true;
    for workers in [1, 2, 3] {
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(workers)
            .build()
            .unwrap();
        for parallel in [false, true] {
            // Seven decisions cross multiple windows with a partial tail.
            // The escaping use at ID 90 must keep the overlapping span
            // checked even though the earlier function can promote it.
            let ctx = pool.install(|| {
                let mut module = empty();
                for (id, span, escapes, handler) in [
                    (90, 10, true, false),
                    (20, 20, false, true),
                    (30, 30, false, false),
                    (9, 10, false, false),
                    (50, 50, true, false),
                    (7, 70, false, false),
                    (60, 60, false, true),
                ] {
                    module
                        .functions
                        .insert(FunctionId(id), graph(span, escapes, handler));
                }
                analyze_module_tiers(module, &config, parallel)
            });
            assert!(ctx.enabled);
            assert_eq!(ctx.decision_count(), 6);
            assert_eq!(ctx.iter_tier0_reasons().count(), 4);
            for (start, reason) in [
                (10u32, Some(Tier0Reason::Escapes)),
                (20, Some(Tier0Reason::ExceptionPath)),
                (30, None),
                (50, Some(Tier0Reason::Escapes)),
                (60, Some(Tier0Reason::ExceptionPath)),
                (70, None),
            ] {
                let id = ExprId((u64::from(start) << 32) | u64::from(start + 2));
                let expected = if reason.is_some() {
                    CbgrTier::Tier0
                } else {
                    CbgrTier::Tier1
                };
                assert_eq!(ctx.get_tier(id), expected);
                assert_eq!(ctx.get_tier0_reason(id), reason);
            }
        }
    }
}

#[test]
fn a_later_promotion_cannot_erase_an_earlier_escape_at_the_same_span() {
    // Reverse the collision above. A last-writer merge would keep the
    // diagnostic but unsafely promote the escaping reference to Tier 1.
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(2)
        .build()
        .unwrap();
    for parallel in [false, true] {
        let ctx = pool.install(|| {
            let mut module = empty();
            module
                .functions
                .insert(FunctionId(9), graph(10, true, false));
            module
                .functions
                .insert(FunctionId(90), graph(10, false, false));
            analyze_module_tiers(module, &TierAnalysisConfig::minimal(), parallel)
        });
        let id = ExprId((10u64 << 32) | 12);
        assert_eq!(ctx.decision_count(), 1);
        assert_eq!(ctx.get_tier(id), CbgrTier::Tier0);
        assert_eq!(ctx.get_tier0_reason(id), Some(Tier0Reason::Escapes));
    }
}

#[test]
fn parsed_references_keep_their_original_byte_ranges() {
    let source =
        "module app; fn read(x: &Int) -> Int { *x } fn main() -> Int { let n = 42; read(&n) }";
    let module = verum_fast_parser::VerumParser::new()
        .parse_module_str(source, verum_ast::FileId::dummy())
        .unwrap();
    let start = source.find("&n").unwrap() as u32;
    let deref = source.find("*x").unwrap() as u32;
    let config = TierAnalysisConfig::minimal();
    let ctx = analyze_module_tiers(CfgConstructor::from_module(&module), &config, false);
    assert_eq!(ctx.decision_count(), 2);
    assert_eq!(ctx.get_tier_for_span(start, start + 2), CbgrTier::Tier1);
    let key = ExprId((u64::from(deref) << 32) | u64::from(deref + 2));
    assert_eq!(ctx.get_tier(key), CbgrTier::Tier0);
    assert_eq!(ctx.get_tier0_reason(key), Some(Tier0Reason::Escapes));
}
