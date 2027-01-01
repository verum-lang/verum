//! Ordered source inventories for the two decision score contracts.
use verum_source_proof::guard_intent::{
    Error,
    plan::{
        IntOp::{Add, Constant as K, Eq, Mul, Param as P, Sub},
        Op::{Integer as I, Result as Out},
        build_integer,
        difference::{
            BoundPlan, Query,
            affine::{
                Failure,
                conditional::{Scope, Split},
            },
            symbolic::Symbolic,
        },
        file::{FilePlan, Scope::WholeFile},
    },
};

const RISK: &str = r"@verify(formal)
fn decision_delta(old_hits: Int, old_errors: Int, new_hits: Int, new_errors: Int) -> Int
    requires old_hits >= 0 && old_hits <= 1000000 && old_errors >= 0 && old_errors <= 1000000
    requires new_hits >= 0 && new_hits <= 1000000 && new_errors >= 0 && new_errors <= 1000000
    ensures result + old_hits + new_errors == new_hits + old_errors
    ensures (old_hits + new_errors < new_hits + old_errors) -> result > 0
    ensures (old_hits + new_errors >= new_hits + old_errors) -> result <= 0
    ensures (old_hits == 240 && old_errors == 148 && new_hits == 324 && new_errors == 344) -> result + 112 == 0
{
    (new_hits - new_errors) - (old_hits - old_errors)
}";
const WEIGHT: &str = r"@verify(formal)
fn xylem_delta(p: Int) -> Int
    requires p >= 0 && p <= 1000000
    ensures result + 240 + 344 * p == 324 + 148 * p
    ensures (p == 0) -> result == 84
    ensures (p == 1) -> result + 112 == 0
    ensures (p >= 1) -> result < 0
{
    84 - 196 * p
}";

#[test]
fn ordered_differences_bind_the_body_without_changing_the_domain() {
    let plan = build_integer(RISK, "decision_delta").unwrap();
    let reversed = RISK.replace(
        "(new_hits - new_errors) - (old_hits - old_errors)",
        "(old_hits - old_errors) - (new_hits - new_errors)",
    );
    let other = build_integer(&reversed, "decision_delta").unwrap();
    assert_eq!(plan.context.arithmetic, "source_int_unresolved");
    assert_eq!(plan.context.requires.len(), 2);
    assert_eq!(plan.ensures.len(), 4);
    assert_eq!(
        plan.context.result_equals.postfix.as_slice(),
        &[I(P(2)), I(P(3)), I(Sub), I(P(0)), I(P(1)), I(Sub), I(Sub)],
    );
    assert_eq!(
        other.context.result_equals.postfix.as_slice(),
        &[I(P(0)), I(P(1)), I(Sub), I(P(2)), I(P(3)), I(Sub), I(Sub)],
    );
    assert_eq!(plan.input_domain, other.input_domain);
    assert_ne!(plan.ensures[0].conjuncts[0].id, other.ensures[0].conjuncts[0].id);
    assert_eq!(plan.check_inventory(RISK, &other), Err(Error::ChangedContext));
}

#[test]
fn weighting_keeps_multiplication_order_and_each_postcondition_operator() {
    let plan = build_integer(WEIGHT, "xylem_delta").unwrap();
    assert_eq!(plan.ensures.len(), 4);
    assert_eq!(
        plan.context.result_equals.postfix.as_slice(),
        &[I(K(84)), I(K(196)), I(P(0)), I(Mul), I(Sub)],
    );
    assert_eq!(
        plan.ensures[0].conjuncts[0].formula.postfix.as_slice(),
        &[
            Out, I(K(240)), I(Add), I(K(344)), I(P(0)), I(Mul), I(Add),
            I(K(324)), I(K(148)), I(P(0)), I(Mul), I(Add), I(Eq),
        ],
    );
    for (body, expected) in [
        ("196 * p - 84", [I(K(196)), I(P(0)), I(Mul), I(K(84)), I(Sub)]),
        ("84 - p * 196", [I(K(84)), I(P(0)), I(K(196)), I(Mul), I(Sub)]),
    ] {
        let source = WEIGHT.replace("84 - 196 * p", body);
        let other = build_integer(&source, "xylem_delta").unwrap();
        assert_eq!(other.context.result_equals.postfix.as_slice(), &expected);
        assert_eq!(plan.input_domain, other.input_domain);
        assert_eq!(plan.check_inventory(WEIGHT, &other), Err(Error::ChangedContext));
    }
    let mut forged = plan.clone();
    forged.ensures[0].conjuncts[0].formula.postfix[5] = I(Add);
    assert_eq!(plan.check_inventory(WEIGHT, &forged), Err(Error::ChangedRoot));
    let division = WEIGHT.replace("196 * p", "196 / p");
    assert_eq!(build_integer(&division, "xylem_delta"), Err(Error::Unsupported));
    let wrong = WEIGHT.replace("196 * p", "false * p");
    assert_eq!(build_integer(&wrong, "xylem_delta"), Err(Error::WrongType));
}

#[test]
fn difference_profiles_refuse_each_operator_even_with_fixed_inputs() {
    for body in ["p - 1", "2 * p"] {
        let source = format!(
            "@verify(formal) fn score(p: Int) -> Int requires p > 0 ensures result >= 0 {{ {body} }}"
        );
        let p = build_integer(&source, "score").unwrap();
        let point = BoundPlan::bind(&source, &p, &p, &[1]).unwrap();
        // The input domain alone is still a valid query.
        point.with_request(Query::Domain, |_| ()).unwrap();
        let target = Query::Violation { slot: 0, component: 0 };
        assert_eq!(point.with_request(target, |_| ()), Err(Error::Unsupported));
        assert!(matches!(
            Symbolic::prepare(&source, &p, &p, 0, 0),
            Err(Error::Unsupported)
        ));
    }
}

#[test]
fn conditional_profile_remains_additive_even_on_inactive_branches() {
    let base = "@verify(formal) fn score(p: Int) -> Int \
                ensures result <= p + 1 { if p < 1 { p } else { p + 1 } }";
    let valid = FilePlan::prepare(base, WholeFile).unwrap();
    Split::from_selection(valid.selections().next().unwrap(), Scope::All).unwrap();
    for source in [
        base.replace("else { p + 1 }", "else { p - 1 }"),
        base.replace("else { p + 1 }", "else { 2 * p }"),
        base.replace("result <= p + 1", "result <= p - 1"),
        base.replace("result <= p + 1", "result <= 2 * p"),
    ] {
        let file = FilePlan::prepare(&source, WholeFile).unwrap();
        let selection = file.selections().next().unwrap();
        for scope in [Scope::All, Scope::Point(&[0])] {
            assert!(matches!(
                Split::from_selection(selection, scope),
                Err(Failure::Unsupported)
            ));
        }
    }
}

#[test]
fn a_cancelled_product_or_difference_does_not_extend_elimination_v1() {
    use verum_source_proof::guard_intent::plan::difference::affine::{
        Definition, Elimination, entailment,
    };
    let base = "@verify(formal) fn score(p: Int) -> Int requires p >= 1 \
                ensures result == p + p { p + p }";
    let file = FilePlan::prepare(base, WholeFile).unwrap();
    let selected = file.selections().next().unwrap();
    let p = selected.plan();
    Definition::from_selection(selected).unwrap().projection(0, 0).unwrap();
    Elimination::prepare(base, p, p, 0, 0).unwrap();

    for source in [
        base.replace("{ p + p }", "{ 2 * p }"),
        base.replace("result == p + p", "result == 2 * p"),
        base.replace("p >= 1", "p - 1 >= 0"),
    ] {
        let file = FilePlan::prepare(&source, WholeFile).unwrap();
        let selected = file.selections().next().unwrap();
        let p = selected.plan();
        assert!(matches!(Definition::from_selection(selected), Err(Failure::Unsupported)));
        assert!(matches!(
            Elimination::prepare(&source, p, p, 0, 0),
            Err(Failure::Unsupported)
        ));
        let stmt = entailment::statement(selected).unwrap();
        assert_eq!(stmt["profile"], entailment::PROFILE);
        assert_eq!(stmt["definition"]["coefficients"], serde_json::json!([2, 0]));
    }
}
