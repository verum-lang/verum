//! The checked result must be derived from the wrapper, including the tag
//! and the binding in the selected arm. No facts about user spellings.
#![cfg(feature = "smt-verification")]

use std::time::Duration;
use verum_ast::{FileId, ItemKind};
use verum_common::Text;
use verum_compiler::phases::proof_verification::{
    ProofEvidence, ProofFailureKind, ProofVerificationPolicy, ProofVerificationResult,
    verify_proof_body_with_policy,
};
use verum_fast_parser::FastParser;
use verum_smt::{
    Context, ContextConfig, proof_search::ProofSearchEngine, routing_stats::RoutingStats,
};

const CHECKED: &str = include_str!("../../../core/math/checked.vr");
const LOCAL: &str = r#"
    type Outcome<A> is TooLarge | Present(A);
    fn difference(a: Int64, b: Int64) -> Outcome<Int64> {
        match @intrinsic("llvm.ssub.with.overflow.i64", a, b) {
            Maybe.None => Outcome.TooLarge,
            Maybe.Some(n) => Outcome.Present(n),
        }
    }
    theorem identity(x: Int64)
        ensures match difference(x, 0) {
            Outcome.TooLarge => false,
            Outcome.Present(y) => y == x,
        }
        proof by auto;
"#;

fn verify(source: &str, name: &str, timeout: Duration) -> ProofVerificationResult {
    verify_with_context(source, name, timeout, &Context::new())
}

fn verify_with_context(
    source: &str,
    name: &str,
    timeout: Duration,
    context: &Context,
) -> ProofVerificationResult {
    let mut module = FastParser::new()
        .parse_module_str(source, FileId::new(37))
        .expect("well-formed source");
    // Exercise the ordinary user-module path, not just the parser's AST.
    verum_ast::prelude::inject_implicit_prelude_mount(&mut module);
    let theorem = module
        .items
        .iter()
        .find_map(|item| match &item.kind {
            ItemKind::Theorem(t) if t.name.as_str() == name => Some(t),
            _ => None,
        })
        .expect("target theorem");
    let mut engine = ProofSearchEngine::new();
    engine.set_timeout(timeout);
    verify_proof_body_with_policy(
        &mut engine,
        context,
        theorem,
        &Default::default(),
        None,
        Some(&module),
        &Default::default(),
        ProofVerificationPolicy::strict(),
    )
}

fn prove(source: &str, name: &str) {
    let verdict = verify(source, name, Duration::from_secs(5));
    assert!(
        matches!(&verdict, ProofVerificationResult::Verified(summary)
            if summary.evidence == ProofEvidence::TacticDischarge),
        "{name}: {verdict:?}"
    );
}

fn reject(source: &str, name: &str, expected: ProofFailureKind) {
    let verdict = verify(source, name, Duration::from_secs(5));
    assert!(
        matches!(&verdict, ProofVerificationResult::Failed { kind, .. } if *kind == expected),
        "{name}: {verdict:?}"
    );
}

fn change(source: &str, from: &str, to: &str) -> Text {
    assert!(source.contains(from), "mutation did not match {from}");
    source.replacen(from, to, 1).into()
}

#[test]
fn actual_signed_wrappers_and_overflow_have_nonconstant_semantics() {
    for (name, from, to) in [
        ("checked_add_zero", "checked_add(x, 0)", "checked_add(x, 1)"),
        ("checked_mul_one", "checked_mul(x, 1)", "checked_mul(x, 0)"),
        ("checked_sub_self", "checked_sub(x, x)", "checked_sub(x, 0)"),
        (
            "checked_add_above_max",
            "checked_add(Int64.MAX, 1)",
            "checked_add(Int64.MAX, 0)",
        ),
        (
            "checked_sub_below_min",
            "checked_sub(Int64.MIN, 1)",
            "checked_sub(Int64.MIN, 0)",
        ),
        (
            "checked_mul_below_min",
            "checked_mul(Int64.MIN, 2)",
            "checked_mul(Int64.MIN, 1)",
        ),
    ] {
        prove(CHECKED, name);
        reject(
            &change(CHECKED, from, to),
            name,
            ProofFailureKind::Counterexample,
        );
    }
}

#[test]
fn implicit_prelude_cannot_authorize_user_globs_or_aliases() {
    use verum_ast::prelude::{inject_implicit_prelude_mount, is_injected_prelude_mount};
    use verum_ast::{Ident, Module, MountTreeKind, PathSegment, Visibility};

    prove(LOCAL, "identity");
    for import in [
        "mount other.*;",
        "mount core.prelude.*;",
        "mount core.prelude.extra.*;",
        "mount core.prelude.Other as difference;",
    ] {
        reject(
            &format!("{import}\n{LOCAL}"),
            "identity",
            ProofFailureKind::Unproved,
        );
    }

    let id = FileId::new(37);
    let mut module = Module::empty(id);
    inject_implicit_prelude_mount(&mut module);
    let item = module.items.first().expect("standard verifier prelude");
    assert!(is_injected_prelude_mount(item, id));
    assert!(!is_injected_prelude_mount(item, FileId::new(0)));

    // Even a zero-width synthetic import must match the entire declaration.
    let fake = Ident::new("difference", item.span);
    for change in 0..4 {
        let mut changed = item.clone();
        let ItemKind::Mount(decl) = &mut changed.kind else {
            panic!("missing prelude")
        };
        match change {
            0 => decl.alias = Some(fake.clone()),
            1 => decl.tree.alias = Some(fake.clone()),
            2 => decl.visibility = Visibility::Public,
            _ => {
                let MountTreeKind::Glob(path) = &mut decl.tree.kind else {
                    panic!("missing glob")
                };
                path.segments.push(PathSegment::Name(fake.clone()));
            }
        }
        assert!(!is_injected_prelude_mount(&changed, id));
    }
}

#[test]
fn projection_uses_the_resolved_operation_actual_arguments_and_lexical_payload() {
    prove(LOCAL, "identity");
    prove(
        &LOCAL.replace("Present(y) => y", "Present(z) => z"),
        "identity",
    );
    for (from, to) in [
        ("ssub", "smul"),
        ("a, b)", "b, a)"),
        ("y == x", "y != x"),
        ("Present(y) => y == x", "Present(x) => x == 0"),
        ("difference(x, 0)", "difference(0, x)"),
    ] {
        reject(
            &change(LOCAL, from, to),
            "identity",
            ProofFailureKind::Counterexample,
        );
    }
}

#[test]
fn an_explicit_match_cannot_hide_other_postconditions() {
    prove(&change(LOCAL, "ensures match", ": match"), "identity");
    for clauses in ["ensures x == 0", "ensures x != 1, x == 0"] {
        let source = change(LOCAL, "ensures match", &format!("{clauses} : match"));
        let result = verify(&source, "identity", Duration::from_secs(5));
        assert!(
            matches!(result, ProofVerificationResult::Failed { .. }),
            "{source}: {result:?}"
        );
    }
}

#[test]
fn separate_postconditions_in_a_supplied_ast_stop_before_the_solver() {
    let mut module = FastParser::new()
        .parse_module_str(LOCAL, FileId::new(0))
        .unwrap();
    let ItemKind::Theorem(target) = &mut module.items.last_mut().unwrap().kind else {
        panic!("missing theorem")
    };
    // Keep the same span and the same explicit match but change the
    // postcondition, as could happen in an independent AST transformation.
    target.ensures[0] =
        verum_ast::Expr::literal(verum_ast::Literal::bool(false, target.proposition.span));
    let ItemKind::Theorem(target) = &module.items.last().unwrap().kind else {
        unreachable!()
    };
    let context = Context::new().with_routing_stats(RoutingStats::new().into());
    let result = verify_proof_body_with_policy(
        &mut ProofSearchEngine::new(),
        &context,
        target,
        &Default::default(),
        None,
        Some(&module),
        &Default::default(),
        ProofVerificationPolicy::strict(),
    );
    assert!(
        matches!(&result, ProofVerificationResult::Failed {
            kind: ProofFailureKind::Inconclusive, unproved, ..
        } if unproved.iter().any(|goal| goal.goal.contains("ensures"))),
        "{result:?}"
    );
    assert_eq!(
        context.routing_stats().unwrap().as_json()["total_queries"],
        0
    );
}

#[test]
fn unsupported_bindings_callees_and_control_flow_never_gain_projection_authority() {
    for (from, to) in [
        ("Outcome.Present(n)", "Outcome.Present(b)"),
        ("Outcome.Present(n)", "Outcome.Present(0)"),
        ("Outcome.TooLarge,", "Outcome.Present(0),"),
        ("Present(y) =>", "Present(y) if false =>"),
        ("TooLarge | Present", "TooLarge | Unknown | Present"),
        ("Present(A)", "Present(Bool)"),
        (
            "type Outcome",
            "type Maybe<T> is Some(T) | None; type Outcome",
        ),
        ("difference(x, 0)", "other(x, 0)"),
        (
            "fn difference",
            "mount other.call as difference; fn difference",
        ),
        (
            "fn difference",
            "axiom difference(a:Int64,b:Int64) -> Outcome<Int64>; fn difference",
        ),
        (
            "fn difference",
            "extern \"C\" { fn difference(a:Int64,b:Int64) -> Int64; } fn difference",
        ),
        (
            "fn difference",
            "module Outcome { public fn Present(n:Int64) -> Int64 { 0 } } fn difference",
        ),
        (
            "fn difference",
            "type Other is Empty | difference(Int64, Int64); fn difference",
        ),
        (
            "identity(x: Int64)",
            "identity(x: Int64, difference: Int64)",
        ),
        ("ssub.with.overflow", "unknown.with.overflow"),
        (
            "fn difference",
            "fn difference(a: Int64,b: Int64) -> Outcome<Int64> { Outcome.TooLarge } fn difference",
        ),
        ("proof by auto", "proof by assumption"),
    ] {
        reject(
            &change(LOCAL, from, to),
            "identity",
            ProofFailureKind::Unproved,
        );
    }
}

#[test]
fn context_deadline_and_statistics_apply_only_to_the_current_solver_query() {
    let ctx = Context::with_config(ContextConfig {
        timeout: Some(Duration::ZERO),
        ..Default::default()
    })
    .with_routing_stats(RoutingStats::new().into());
    let stats = ctx.routing_stats().unwrap().clone();
    let verdict = verify_with_context(LOCAL, "identity", Duration::from_secs(5), &ctx);
    assert!(
        matches!(
            verdict,
            ProofVerificationResult::Failed {
                kind: ProofFailureKind::Timeout,
                ..
            }
        ),
        "{verdict:?}"
    );
    assert_eq!(stats.as_json()["total_queries"], 0);

    let live = Context::new().with_routing_stats(stats.clone());
    let verdict = verify_with_context(LOCAL, "identity", Duration::from_secs(5), &live);
    assert!(
        matches!(verdict, ProofVerificationResult::Verified(_)),
        "{verdict:?}"
    );
    assert_eq!(stats.as_json()["total_queries"], 1);
    let altered = change(LOCAL, "difference(x, 0)", "difference(x, 1)");
    let verdict = verify_with_context(&altered, "identity", Duration::from_secs(5), &live);
    assert!(
        matches!(
            verdict,
            ProofVerificationResult::Failed {
                kind: ProofFailureKind::Counterexample,
                ..
            }
        ),
        "{verdict:?}"
    );
    assert_eq!(stats.as_json()["total_queries"], 2);
    assert_eq!(stats.as_json()["per_theory"]["BV"]["z3_only"], 2);
    assert_eq!(stats.as_json()["outcomes"]["unsat"], 1);
    assert_eq!(stats.as_json()["outcomes"]["sat"], 1);
}

#[test]
fn a_selected_method_or_different_constructor_cannot_supply_the_payload() {
    use verum_ast::{ExprKind, decl::FunctionBody, expr::ResolvedCallTarget};
    let constructor = |name: &str, tag| ResolvedCallTarget::VariantCtor {
        tag,
        parent_type_name: Some(name.into()),
    };
    for (selected, supported) in [
        (constructor("Outcome", 1), true),
        (constructor("Outcome", 0), false),
        (constructor("Other", 1), false),
        (
            ResolvedCallTarget::StaticCall {
                qualified_name: "Outcome.Present".into(),
                source_method: None,
                type_prefix_receiver: true,
                resolver_pinned: true,
            },
            false,
        ),
    ] {
        let mut module = FastParser::new()
            .parse_module_str(LOCAL, FileId::new(0))
            .unwrap();
        let ItemKind::Function(f) = &mut module.items[1].kind else {
            panic!("missing wrapper")
        };
        let Some(FunctionBody::Block(block)) = &mut f.body else {
            panic!("missing block")
        };
        let ExprKind::Match { arms, .. } = &mut block.expr.as_mut().unwrap().kind else {
            panic!("missing transfer")
        };
        arms[1].body.set_resolved_call_target(selected);
        let ItemKind::Theorem(target) = &module.items.last().unwrap().kind else {
            panic!("missing theorem")
        };
        let result = verify_proof_body_with_policy(
            &mut ProofSearchEngine::new(),
            &Context::new(),
            target,
            &Default::default(),
            None,
            Some(&module),
            &Default::default(),
            ProofVerificationPolicy::strict(),
        );
        assert_eq!(
            matches!(result, ProofVerificationResult::Verified(_)),
            supported,
            "{result:?}"
        );
    }
}

#[test]
fn zero_budget_is_a_stop_even_for_simplifiable_matches() {
    let verdict = verify(LOCAL, "identity", Duration::ZERO);
    assert!(
        matches!(
            verdict,
            ProofVerificationResult::Failed {
                kind: ProofFailureKind::Timeout,
                ..
            }
        ),
        "{verdict:?}"
    );
}
