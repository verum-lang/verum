use super::{compiler_budget, project_budget_status};
use std::time::Duration;

#[test]
fn t6829_project_budget_checks_the_last_file_without_truncating_the_remainder() {
    let tick = Duration::from_nanos(1);
    let limit = Duration::from_secs(2);
    assert_eq!(compiler_budget(tick), Duration::from_secs(1));
    assert_eq!(compiler_budget(limit - tick), limit);
    assert_eq!(compiler_budget(limit), limit);
    assert_eq!(project_budget_status(None, limit, false), None);
    assert_eq!(project_budget_status(Some(limit), limit, false), None);
    assert_eq!(
        project_budget_status(Some(limit), limit, true),
        Some("exhausted")
    );
    assert_eq!(
        project_budget_status(Some(limit), limit + tick, false),
        Some("exceeded")
    );
}

#[test]
fn t6829_project_budget_preserves_fractional_milliseconds() {
    use super::parse_duration;
    assert_eq!(parse_duration("0.5ms").unwrap(), Duration::from_micros(500));
    assert_eq!(parse_duration("1.001s").unwrap(), Duration::from_millis(1001));
    assert!(parse_duration("18446744073709551616s").is_err());
}
