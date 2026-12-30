//! One entry per postcondition. A supported selector is never a source verdict.

use serde_json::Value;
use verum_source_proof::{
    guard_intent::{Error, Worker, extract, inventory},
    sha256,
};

const SOURCE: &str = r#"@verify(formal)
fn active(present: Bool, a: Int, b: Int, n: Int, t: Int) -> Bool
    requires n >= 0 && t >= 0
    ensures (a != b) -> !result
    ensures (n >= t) -> !result
    ensures (!present || a != b) -> !result
{
    present && a == b && n < t
}
"#;

fn inspect(source: &str, worker: Worker) -> Value {
    serde_json::to_value(inventory(source, "active", worker).unwrap()).unwrap()
}

#[test]
fn all_guards_keep_their_exact_source_ranges_and_diagnostics() {
    let report = inspect(SOURCE, Worker::NotRun);
    assert_eq!(report["source_status"], "unknown");
    assert_eq!(report["owner"]["sha256"], sha256(SOURCE.as_bytes()));
    let rows = report["ensures"].as_array().unwrap();
    assert_eq!(rows.len(), 3);
    for (index, (text, code)) in [
        ("(a != b) -> !result", "requires_reviewed_projection"),
        ("(n >= t) -> !result", "order_guard"),
        ("(!present || a != b) -> !result", "disjunction_guard"),
    ]
    .into_iter()
    .enumerate()
    {
        let row = &rows[index];
        let start = SOURCE.find(text).unwrap();
        assert_eq!(row["index"], index);
        assert_eq!(row["diagnostic"], code);
        assert_eq!(row["span"]["start"], start);
        assert_eq!(row["span"]["end"], start + text.len());
        assert_eq!(row["span"]["sha256"], sha256(text.as_bytes()));
        assert_eq!(row["id"].as_str().unwrap().len(), 64);
        if index == 0 {
            let intent = extract(SOURCE, "active", index).unwrap();
            assert_eq!(row["span"], serde_json::to_value(intent.clause_span).unwrap());
            assert_eq!(row["projection"], "pending");
            assert_eq!(row["worker"], "not_run");
        } else {
            assert_eq!(extract(SOURCE, "active", index), Err(Error::Unsupported));
            assert_eq!(row["projection"], "unsupported");
            assert_eq!(row["worker"], Value::Null);
        }
    }
}

#[test]
fn worker_availability_does_not_change_the_goal_or_other_clauses() {
    let mut expected = inspect(SOURCE, Worker::NotRun);
    expected["ensures"][0]["worker"] = Value::from("unavailable");
    assert_eq!(inspect(SOURCE, Worker::Unavailable), expected);
}

#[test]
fn identity_binds_the_entire_declaration_and_occurrence() {
    let changed = SOURCE.replace("n >= t", "a >= b");
    let original = inspect(SOURCE, Worker::NotRun);
    let revised = inspect(&changed, Worker::NotRun);
    assert_eq!(original["ensures"][0]["span"], revised["ensures"][0]["span"]);
    assert_ne!(original["ensures"][0]["id"], revised["ensures"][0]["id"]);
    let repeated = inspect(&SOURCE.replace("n >= t", "a != b"), Worker::Unavailable);
    let rows = &repeated["ensures"];
    assert_eq!(rows[0]["span"]["sha256"], rows[1]["span"]["sha256"]);
    assert_ne!(rows[0]["id"], rows[1]["id"]);
    assert_eq!(rows[1]["worker"], "unavailable");
}

#[test]
fn zero_goals_and_invalid_siblings_cannot_yield_complete_coverage() {
    let empty = "@verify(formal) fn active(a: Int, b: Int) -> Bool { a == b && a < b }";
    assert_eq!(inventory(empty, "active", Worker::NotRun).unwrap_err(), Error::Missing);
    let invalid = SOURCE.replace("n >= t", "n >= undeclared");
    assert_eq!(
        inventory(&invalid, "active", Worker::Unavailable).unwrap_err(),
        Error::UnknownParameter
    );
    assert_eq!(extract(&invalid, "active", 0), Err(Error::UnknownParameter));
}
