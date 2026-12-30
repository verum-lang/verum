//! Colliding analysis keys must retain runtime checks independently of traversal order.
use super::{CbgrTier, DereferenceCodegen, ExprId, Tier0Reason, TierContext};
use verum_cbgr::analysis::{RefId, Span};
use verum_cbgr::tier_analysis::TierAnalysisResult;
use verum_cbgr::tier_types::ReferenceTier;
use verum_common::{Map, Maybe};

fn analyze(rows: &[(u64, Maybe<Span>, ReferenceTier)]) -> TierContext {
    let mut result = TierAnalysisResult::empty();
    for (id, span, tier) in rows {
        let id = RefId(*id);
        result.decisions.insert(id, tier.clone());
        if let Some(span) = span {
            result.ref_to_span.insert(id, *span);
        }
    }
    TierContext::from_analysis_result(&result)
}

fn expect_check(ctx: &TierContext, id: ExprId, reason: Maybe<Tier0Reason>) {
    assert!(ctx.enabled);
    assert_eq!(ctx.decision_count(), 1);
    assert_eq!(ctx.iter_decisions().next(), Some((id, CbgrTier::Tier0)));
    assert_eq!(ctx.get_tier0_reason(id), reason);
    assert!(ctx.iter_tier0_reasons().eq(reason.map(|r| (id, r))));
    assert!(matches!(
        ctx.get_deref_strategy(id),
        DereferenceCodegen::InlineCbgrCheck { .. }
    ));
}

#[test]
fn conflicting_reference_and_function_orders_keep_checks_and_reasons_together() {
    use Tier0Reason::{Conservative, Escapes, ExceptionPath};

    let span = Some((10, 12));
    let id = ExprId((10 << 32) | 12);
    let escape = ReferenceTier::tier0(Escapes);
    for (a, b, reason) in [
        (escape.clone(), ReferenceTier::tier1(), Some(Escapes)),
        (escape.clone(), ReferenceTier::tier2(), Some(Escapes)),
        (ReferenceTier::tier1(), ReferenceTier::tier2(), None),
        (
            escape.clone(),
            ReferenceTier::tier0(ExceptionPath),
            Some(Conservative),
        ),
    ] {
        for (first, second) in [(&a, &b), (&b, &a)] {
            // Reassign the larger ID too, so a sorted last-RefId policy fails.
            let entries = [(1, span, first.clone()), (2, span, second.clone())];
            expect_check(&analyze(&entries), id, reason);

            let mut merged = analyze(&entries[..1]);
            merged.merge_from(&analyze(&entries[1..]));
            expect_check(&merged, id, reason);
            merged.merge_from(&analyze(&[(3, span, escape.clone())]));
            expect_check(&merged, id, reason.or(Some(Escapes)));
        }
    }
}

#[test]
fn agreeing_promotions_are_preserved() {
    let span = Some((0, 7));
    for (tier, expected) in [
        (ReferenceTier::tier1(), CbgrTier::Tier1),
        (ReferenceTier::tier2(), CbgrTier::Tier2),
    ] {
        let ctx = analyze(&[(1, span, tier.clone()), (2, span, tier)]);
        assert_eq!(ctx.decision_count(), 1);
        assert_eq!(ctx.get_tier_for_span(0, 7), expected);
        assert_eq!(ctx.get_tier0_reason(ExprId(7)), None);
    }
}

#[test]
fn raw_ids_cannot_authorize_a_packed_source_range() {
    for tier in [ReferenceTier::tier1(), ReferenceTier::tier2()] {
        let raw = analyze(&[(7, None, tier)]);
        expect_check(&raw, ExprId(7), None);
        assert_eq!(raw.get_tier_for_span(0, 7), CbgrTier::Tier0);
        let real = analyze(&[(4, Some((0, 7)), ReferenceTier::tier1())]);
        for (mut lhs, rhs) in [(raw.clone(), &real), (real.clone(), &raw)] {
            lhs.merge_from(rhs);
            expect_check(&lhs, ExprId(7), None);
        }
    }
    let reason = Tier0Reason::Escapes;
    let ctx = analyze(&[
        (7, None, ReferenceTier::tier0(reason)),
        (8, Some((0, 7)), ReferenceTier::tier1()),
    ]);
    expect_check(&ctx, ExprId(7), Some(reason));
}

#[test]
fn explicit_assignments_replace_reasons_and_ignore_orphans() {
    let id = ExprId(7);
    let reason = Tier0Reason::Escapes;
    let mut decisions = Map::new();
    decisions.insert(id, CbgrTier::Tier0);
    let mut reasons = Map::new();
    reasons.insert(id, reason);
    reasons.insert(ExprId(8), reason);
    let mut ctx = TierContext::with_decisions_and_reasons(decisions, reasons);
    expect_check(&ctx, id, Some(reason));
    ctx.set_tier(id, CbgrTier::Tier1);
    assert_eq!(ctx.get_tier(id), CbgrTier::Tier1);
    assert_eq!(ctx.get_tier0_reason(id), None);
    ctx.set_tier_with_reason(id, CbgrTier::Tier2, Some(reason));
    assert_eq!(ctx.get_tier(id), CbgrTier::Tier2);
    assert_eq!(ctx.iter_tier0_reasons().count(), 0);
    ctx.set_tier_with_reason(id, CbgrTier::Tier0, Some(reason));
    ctx.set_tier(id, CbgrTier::Tier0);
    expect_check(&ctx, id, None);
}

#[test]
fn decision_and_reason_are_associative_commutative_and_idempotent() {
    use super::TierDecision;
    let values = [
        TierDecision::new(CbgrTier::Tier1, None),
        TierDecision::new(CbgrTier::Tier2, None),
        TierDecision::new(CbgrTier::Tier0, None),
        TierDecision::new(CbgrTier::Tier0, Some(Tier0Reason::Conservative)),
        TierDecision::new(CbgrTier::Tier0, Some(Tier0Reason::Escapes)),
        TierDecision::new(CbgrTier::Tier0, Some(Tier0Reason::ExceptionPath)),
    ];
    for a in values {
        assert_eq!(a.merge(a), a);
        for b in values {
            assert_eq!(a.merge(b), b.merge(a));
            for c in values {
                assert_eq!(a.merge(b).merge(c), a.merge(b.merge(c)));
            }
        }
    }
}
