use super::renew_source;
use verum_source_proof::guard_intent::plan::{
    difference::{
        affine::conditional::{
            Query, Scope, Split,
            violation::{PROFILE, Refusal, Witness},
        },
        symbolic::Arm::{Direct, Else, Then},
    },
    file::{FilePlan, Scope::Only},
};

const NAME: &str = "renew_deadline";
const EDGE: [i64; 8] = [1, 7, 1, 10, 7, 1, 10, 2];
fn file(narrow: bool, inclusive: bool) -> FilePlan {
    FilePlan::prepare(renew_source(narrow, inclusive).as_str(), Only(&[NAME])).unwrap()
}
fn all(f: &FilePlan) -> Split<'_> {
    Split::from_selection(f.selections().next().unwrap(), Scope::All).unwrap()
}

#[test]
fn equal_deadline_refutes_exactly_the_second_implication_in_all() {
    let source = file(false, true);
    let receiver = all(&source);
    let goal = receiver.violation(1, Then).unwrap();
    let address = goal.goal();
    assert_eq!(address.profile, PROFILE);
    assert_eq!(address.scope, "All");
    assert_eq!(address.source.declaration, NAME);
    assert_eq!(
        (
            address.selector.slot,
            address.selector.component,
            address.arm
        ),
        (1, 0, Then)
    );
    let request = receiver
        .with_request(1, Query::Inactive(Then), |r| r.source_manifest_sha256)
        .unwrap();
    assert_eq!(request, address.all_manifest_sha256);
    let witness = Witness {
        goal: address,
        inputs: &EDGE,
        result: 12,
    };
    let checked = goal.replay(witness).unwrap();
    assert_eq!(checked.witness().inputs, &EDGE);
    assert_eq!(checked.witness().result, 12);
    assert_eq!(
        serde_json::to_value(&checked).unwrap()["witness"]["result"],
        "12"
    );
    // Same All domain and owner, but now < expiry. The offending antecedent
    // is false. Recomputing only the branch and result would wrongly accept.
    assert_eq!(
        goal.replay(Witness {
            inputs: &[1, 7, 1, 10, 7, 1, 9, 2],
            result: 11,
            ..witness
        })
        .unwrap_err(),
        Refusal::NotViolated
    );
    assert_eq!(
        goal.replay(Witness {
            inputs: &[1, 7, 1, 10, 7, 1, 11, 2],
            result: 10,
            ..witness
        })
        .unwrap_err(),
        Refusal::WrongArm(Else)
    );
    assert_eq!(
        goal.replay(Witness {
            inputs: &[1, 7, 1, 10, 7, 1, 10, 0],
            result: 10,
            ..witness
        })
        .unwrap_err(),
        Refusal::OutsideDomain(0)
    );
    assert_eq!(
        goal.replay(Witness {
            inputs: &[2, 7, 1, 10, 7, 1, 10, 2],
            ..witness
        })
        .unwrap_err(),
        Refusal::InvalidBool(0)
    );
    assert_eq!(
        goal.replay(Witness {
            inputs: &EDGE[..7],
            ..witness
        })
        .unwrap_err(),
        Refusal::Arity
    );
    assert_eq!(
        goal.replay(Witness {
            inputs: &[1, 7, 1, 10, 7, 1, 10, 2, 12],
            ..witness
        })
        .unwrap_err(),
        Refusal::Arity
    );
    assert_eq!(
        goal.replay(Witness {
            result: 10,
            ..witness
        })
        .unwrap_err(),
        Refusal::WrongResult
    );
    assert!(matches!(
        receiver.violation(1, Else),
        Err(Refusal::WrongQuery)
    ));
    assert!(matches!(
        receiver.violation(1, Direct),
        Err(Refusal::WrongQuery)
    ));
    assert!(matches!(
        receiver.violation(usize::MAX, Then),
        Err(Refusal::WrongQuery)
    ));
}

#[test]
fn no_upgrade_from_point_or_replay_after_changing_a_binding() {
    let source = file(false, true);
    let selected = source.selections().next().unwrap();
    let point = Split::from_selection(selected, Scope::Point(&EDGE)).unwrap();
    assert!(matches!(point.violation(1, Then), Err(Refusal::PointScope)));
    let all_inputs = all(&source);
    let original = all_inputs.violation(1, Then).unwrap();
    let w = Witness {
        goal: original.goal(),
        inputs: &EDGE,
        result: 12,
    };
    let mut wrong = w;
    wrong.goal.profile = "other";
    assert_eq!(original.replay(wrong).unwrap_err(), Refusal::TargetMismatch);
    let mut wrong = w;
    wrong.goal.all_manifest_sha256[0] ^= 1;
    assert_eq!(original.replay(wrong).unwrap_err(), Refusal::TargetMismatch);
    let mut wrong = w;
    wrong.goal.selector.component = 1;
    assert_eq!(original.replay(wrong).unwrap_err(), Refusal::TargetMismatch);
    let other = all_inputs.violation(0, Else).unwrap();
    assert_eq!(other.replay(w).unwrap_err(), Refusal::TargetMismatch);
    let changed = file(false, false);
    let strict = all(&changed).violation(1, Then).unwrap();
    assert_eq!(strict.replay(w).unwrap_err(), Refusal::TargetMismatch);
    assert_eq!(
        strict
            .replay(Witness {
                goal: strict.goal(),
                result: 10,
                ..w
            })
            .unwrap_err(),
        Refusal::WrongArm(Else)
    );
    let excluded = file(true, true);
    let narrow = all(&excluded).violation(1, Then).unwrap();
    assert_eq!(narrow.replay(w).unwrap_err(), Refusal::TargetMismatch);
    assert_eq!(
        narrow
            .replay(Witness {
                goal: narrow.goal(),
                ..w
            })
            .unwrap_err(),
        Refusal::OutsideDomain(0)
    );
}

#[test]
fn a_live_residual_can_be_true_and_the_else_sum_can_exceed_i64() {
    let source = r#"@verify(formal)
fn combine(enabled: Bool, a: Int, b: Int) -> Int
    ensures result == 0
{ if enabled { 0 } else { a + b } }
"#;
    let file = FilePlan::prepare(source, Only(&["combine"])).unwrap();
    let obligation = all(&file).violation(0, Else).unwrap();
    let w = Witness {
        goal: obligation.goal(),
        inputs: &[0, -8, 8],
        result: 0,
    };
    assert_eq!(obligation.replay(w).unwrap_err(), Refusal::NotViolated);
    let expected = i128::from(i64::MAX) * 2;
    let proof = obligation
        .replay(Witness {
            inputs: &[0, i64::MAX, i64::MAX],
            result: expected,
            ..w
        })
        .unwrap();
    assert_eq!(proof.witness().result, expected);
    assert_eq!(
        obligation
            .replay(Witness {
                inputs: &[0, i64::MAX, i64::MAX],
                result: -2,
                ..w
            })
            .unwrap_err(),
        Refusal::WrongResult
    );
}
