use super::*;

fn report(error: VerifyError) -> VerificationReportJson {
    let mut report = VerificationReport::new();
    let (_, verdict) = error.classify(
        "sample",
        Duration::from_millis(8),
        Duration::from_millis(10),
    );
    report.add_result("sample".into(), verdict);
    report.to_json()
}

#[test]
fn requires_only_sat_establishes_feasibility() {
    assert!(VerifyError::precondition_verdict(z3::SatResult::Sat, None).is_ok());
    let Err(error) = VerifyError::precondition_verdict(z3::SatResult::Unsat, None) else {
        panic!("accepted contradictory precondition")
    };
    let result = report(error);
    assert_eq!(result.proved, 0);
    assert_eq!(result.failed, 1);
    assert!(result.results[0].counterexample.is_none());
    assert!(
        result.results[0]
            .diagnostic
            .as_deref()
            .unwrap()
            .contains("contradictory")
    );
}

#[test]
fn unknown_never_verifies_or_invents_a_counterexample() {
    for (reason, expected) in [
        (None, "inconclusive"),
        (Some("incomplete quantifiers"), "inconclusive"),
        (Some("not a timeout"), "inconclusive"),
        (Some("timeout"), "timeout"),
        (Some("canceled"), "interrupted"),
        (Some("interrupted"), "interrupted"),
    ] {
        let Err(error) = VerifyError::precondition_verdict(z3::SatResult::Unknown, reason) else {
            panic!("accepted unknown feasibility")
        };
        for failure in [
            error,
            VerifyError::Stopped(SolverStop::from_z3(reason), "ensures".into()),
            VerifyError::Stopped(SolverStop::from_z3(reason), "body obligation".into()),
        ] {
            let result = report(failure);
            let row = &result.results[0];
            assert_eq!(row.status, expected);
            assert_eq!(result.proved, 0);
            assert_eq!(result.timeout, usize::from(expected == "timeout"));
            assert_eq!(result.failed, usize::from(expected != "timeout"));
            assert!(row.counterexample.is_none());
            if expected != "timeout" {
                assert!(row.diagnostic.is_some());
            }
        }
    }
}

#[test]
fn model_available_and_model_missing_are_distinct() {
    let missing = report(VerifyError::Failed("no model".into(), None));
    assert_eq!(missing.results[0].status, "failed");
    assert!(missing.results[0].counterexample.is_none());
    assert_eq!(missing.results[0].diagnostic.as_deref(), Some("no model"));

    let mut assignments = Map::new();
    assignments.insert("input".into(), verum_smt::CounterExampleValue::Int(41));
    let model = verum_smt::CounterExample::new(assignments, "input > 41".into());
    let expected = model.format_with_suggestions(&[]);
    let present = report(VerifyError::Failed("ensures".into(), Some(model)));
    assert_eq!(present.results[0].status, "failed");
    assert_eq!(
        present.results[0].counterexample.as_deref(),
        Some(expected.as_str())
    );
}
