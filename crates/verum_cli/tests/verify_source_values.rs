//! Source declarations, shadowing, and diagnostics through the real CLI.
#![cfg(feature = "verification")]
use serde_json::Value;
use std::{fs, process::Command};

fn verify(source: &str) -> Value {
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("sample.vr"),
        format!("@no_implicit_prelude module test.values;\n{source}"),
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_verum"))
        .current_dir(dir.path())
        .env_remove("VERUM_LSP_MODE")
        .args(["verify", "sample.vr", "--export", "result.json"])
        .output()
        .unwrap();
    let json = fs::read(dir.path().join("result.json")).unwrap_or_else(|e| {
        panic!(
            "no report: {e}: {}",
            String::from_utf8_lossy(&output.stderr)
        )
    });
    let report: Value = serde_json::from_slice(&json).unwrap();
    assert_eq!(output.status.success(), report["failed"] == 0, "{report}");
    report
}

fn result<'a>(report: &'a Value, name: &str) -> &'a Value {
    report["results"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["function"] == name)
        .unwrap_or_else(|| panic!("{name} missing: {report}"))
}

#[test]
fn visible_literal_is_shared_by_the_contract_and_divisor_checks() {
    for (mask, verdict) in [("0b1010101", "proved"), ("0b1010100", "failed")] {
        let report = verify(&format!(
            "
            public const MASK: Int = {mask};
            public const RATE: Float = 0.00000001;
            public fn read_mask() -> Int ensures result == 85 {{ MASK }}
            public fn ratio(x: Float) -> Float {{ x / RATE }}
            public fn divide(x: Int) -> Int {{ x / MASK }}
            public fn shadow(MASK: Int) -> Int ensures result == 85 {{ MASK }}
            public fn local() -> Int ensures result == 85 {{ let MASK = 2; MASK }}
        "
        ));
        for (name, expected) in [
            ("read_mask", verdict),
            ("ratio", "proved"),
            ("divide", "proved"),
            ("shadow", "failed"),
            ("local", "failed"),
        ] {
            assert_eq!(
                result(&report, name)["status"],
                expected,
                "{name}: {report}"
            );
        }
    }
}

#[test]
fn a_zero_denominator_cannot_be_discarded_by_substitution() {
    let report = verify("const ZERO: Int = 0; fn broken(x: Int) -> Int { x / ZERO }");
    assert_eq!(result(&report, "broken")["status"], "failed", "{report}");
}

#[test]
fn closed_comparisons_use_the_declared_binary64_literal() {
    for (value, valid) in [("1.00000001", true), ("1.0", false), ("1.00000002", false)] {
        let report = verify(&format!(
            "const UNIT: Float = {value};
             theorem band()
                 ensures UNIT > 1.0 && UNIT < 1.00000002
                 proof by auto;"
        ));
        assert_eq!(report["total_functions"], 1, "{report}");
        assert_eq!(report["tactic_checked"], u64::from(valid), "{report}");
        assert_eq!(report["failed"], u64::from(!valid), "{report}");
        if !valid {
            let row = result(&report, "theorem band");
            assert_eq!(row["status"], "failed", "{report}");
            assert!(row.to_string().contains("UNIT"), "{row}");
        }
    }
}

#[test]
fn impossible_integer_models_are_not_source_counterexamples() {
    let report = verify(
        "fn bad(x: Int) -> Int requires x > 9223372036854775806
        ensures result == 9223372036854775807 { x }",
    );
    let row = result(&report, "bad");
    assert_eq!(row["status"], "inconclusive", "{report}");
    assert!(row.to_string().contains("representable Int"), "{row}");
}

#[test]
fn slice_bounds_distinguish_empty_input_from_valid_access() {
    let report = verify(
        "
        fn head(xs: &[Int]) -> Int { xs[0] }
        fn guarded(xs: &[Int]) -> Int requires xs.len() > 0 { xs[0] }
    ",
    );
    let head = result(&report, "head");
    assert_eq!(head["status"], "failed", "{report}");
    assert!(head.to_string().contains("xs = []"), "{head}");
    assert_eq!(result(&report, "guarded")["status"], "proved", "{report}");
}

#[test]
fn synthetic_postconditions_resolve_constants_before_translation() {
    let report = verify(
        "
        const LIMIT: Int = 10;
        type Small is Int{it <= LIMIT};
        fn direct(x: Int) -> Int{it <= LIMIT} requires x <= 10 { x }
        fn via_alias(x: Int) -> Small requires x <= 10 { x }
        fn too_high(x: Int) -> Small requires x <= 11 { x }
    ",
    );
    for name in ["direct", "via_alias"] {
        assert_eq!(result(&report, name)["status"], "proved", "{report}");
    }
    assert_eq!(result(&report, "too_high")["status"], "failed", "{report}");
}

#[test]
fn callee_limit_is_not_the_callers_argument() {
    let report = verify(
        "
        const LIMIT: Int = 10;
        fn checked_value(x: Int) -> Int requires x < LIMIT { x }
        fn safe(LIMIT: Int) -> Int requires LIMIT < 5 { checked_value(9) }
        fn broken(LIMIT: Int) -> Int requires LIMIT > 12 { checked_value(11) }
    ",
    );
    assert_eq!(result(&report, "safe")["status"], "proved", "{report}");
    assert_eq!(result(&report, "broken")["status"], "failed", "{report}");
}

#[test]
fn free_len_is_not_a_slice_guard() {
    let report = verify(
        "
        fn len(s: &[Int]) -> Int { 1 }
        fn broken(xs: &[Int]) -> Int { if len(xs) > 0 { xs[0] } else { 0 } }
        fn guarded(xs: &[Int]) -> Int { if xs.len() > 0 { xs[0] } else { 0 } }
    ",
    );
    let verdict = &result(&report, "broken")["status"];
    assert!(verdict == "failed" || verdict == "inconclusive", "{report}");
    assert_eq!(result(&report, "guarded")["status"], "proved", "{report}");
}
