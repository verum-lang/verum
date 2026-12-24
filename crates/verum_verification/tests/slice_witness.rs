//! A model of a slice needs a length and each selected element.
use verum_common::{Heap, List, Text};
use verum_smt::context::Context;
use verum_verification::vcgen::SmtUnOp;
use verum_verification::{Formula, HoareZ3Verifier, SmtExpr, VCVariable, VarType};

fn input() -> SmtExpr {
    SmtExpr::Var(VCVariable::typed(
        "sizes",
        VarType::Array(Heap::new(VarType::Int), Heap::new(VarType::Int)),
    ))
}

fn length() -> SmtExpr {
    SmtExpr::UnOp(SmtUnOp::Len, Heap::new(input()))
}

fn first() -> SmtExpr {
    SmtExpr::Select(Heap::new(input()), Heap::new(SmtExpr::int(0)))
}

#[test]
fn empty_and_zero_dimension_are_distinct_from_missing_data() {
    let ctx = Context::new();
    let verifier = HoareZ3Verifier::new(&ctx);
    for n in [0, 1, 65, -1, i64::MAX] {
        let assumption = Formula::and([
            Formula::eq(length(), SmtExpr::int(n)),
            Formula::eq(first(), SmtExpr::int(0)),
        ]);
        let verdict = verifier
            .verify_labeled_formula(&Formula::not(assumption))
            .unwrap();
        assert!(!verdict.valid);
        let values = verdict.array_values.get(&Text::from("sizes"));
        match n {
            0 => assert!(values.unwrap().is_empty()),
            1 => assert_eq!(
                values.unwrap(),
                &[Text::from("0")].into_iter().collect::<List<_>>()
            ),
            _ => assert!(values.is_none()),
        }
    }
}

#[test]
fn length_operator_has_the_same_domain_as_a_slice_method() {
    let ctx = Context::new();
    let verifier = HoareZ3Verifier::new(&ctx);
    let operator = SmtExpr::UnOp(SmtUnOp::Len, Heap::new(input()));
    assert!(
        verifier
            .verify_labeled_formula(&Formula::eq(operator, length()))
            .unwrap()
            .valid
    );
}

#[test]
fn unknown_length_cannot_be_filled_by_model_completion() {
    let ctx = Context::new();
    let verdict = HoareZ3Verifier::new(&ctx)
        .verify_labeled_formula(&Formula::gt(first(), SmtExpr::int(0)))
        .unwrap();
    assert!(!verdict.valid);
    assert!(verdict.array_values.is_empty());
}

#[test]
fn inactive_branches_do_not_receive_blame_for_another_failure() {
    let ctx = Context::new();
    let verifier = HoareZ3Verifier::new(&ctx);
    let label = |id| Formula::Labeled(id, Heap::new(Formula::False));
    let guard = Formula::eq(length(), SmtExpr::int(0));
    let goal = Formula::And(
        [
            Formula::Implies(Heap::new(Formula::False), Heap::new(label(1))),
            Formula::Or([label(2), Formula::True].into_iter().collect()),
            Formula::Implies(Heap::new(guard), Heap::new(label(3))),
        ]
        .into_iter()
        .collect(),
    );
    let result = verifier.verify_labeled_formula(&goal).unwrap();
    assert!(!result.valid);
    assert_eq!(result.failed_labels.as_slice(), [3]);
}
