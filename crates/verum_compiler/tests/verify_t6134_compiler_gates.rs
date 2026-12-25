#![cfg(test)]

//! T6134 regression suite:
//! - Fixed-width integer `ConstDecl` (`Byte` / `UInt8..64` / `Int8..64`, bare and `as` cast)
//! - Record inline-refined field hypotheses flowing into theorems and body-obligation VCs
//! - Preservation of explicit tactic failure over inconclusive secondary word checks

use std::io::Write;
use std::path::PathBuf;
use tempfile::NamedTempFile;
use verum_compiler::verify_cmd::VerifyCommand;
use verum_compiler::{CompilerOptions, Session, VerifyMode};

fn run_verify(source: &str) -> (bool, verum_compiler::verify_cmd::VerificationReportJson) {
    let mut file = NamedTempFile::new().expect("temp vr");
    write!(file, "{source}").expect("write vr");
    let opts = CompilerOptions {
        input: file.path().to_path_buf(),
        output: PathBuf::from("/tmp/t6134_verify_test.out"),
        verify_mode: VerifyMode::Proof,
        ..Default::default()
    };
    let mut session = Session::new(opts);
    let cmd = VerifyCommand::new(&mut session);
    let (json_opt, res) = cmd.run_with_report(None);
    let json = json_opt.expect("expected JSON report");
    (res.is_ok(), json)
}

#[test]
fn t6134_fixed_width_byte_constants_bind_cleanly_without_inconclusive() {
    let src = r#"
        @no_implicit_prelude
        module test.t6134_byte_const;

        public const PKT_OK: Byte = 0x00 as Byte;
        public const PKT_ERR: Byte = 0xFF as Byte;
        public const SAT_LIMIT: Int = 1 << 30;

        fn check_hdr(tag: Byte, minimum: Int{> 0}) -> Int
            ensures result >= 0
        {
            if tag == PKT_OK && minimum <= SAT_LIMIT {
                minimum
            } else {
                0
            }
        }
    "#;
    let (ok, report) = run_verify(src);
    assert!(ok, "fixed-width Byte const must verify cleanly: {report:?}");
    let row = report
        .results
        .iter()
        .find(|r| r.function.as_str() == "check_hdr")
        .expect("missing check_hdr");
    assert_eq!(row.status.as_str(), "proved");
}

#[test]
fn t6134_record_inline_refined_field_flows_into_theorems_and_body_vcs_with_negative_control() {
    let valid = r#"
        @no_implicit_prelude
        module test.t6134_rec_ok;

        public type BitVec is {
            bits: Int,
            width: Int{>= 1, <= 64},
        };

        fn require_width(w: Int{>= 1, <= 64}) -> Int { w }

        public fn use_width(a: BitVec) -> Int {
            require_width(a.width)
        }

        public theorem width_positive(a: &BitVec)
            ensures a.width >= 1
            proof by auto;
    "#;
    let (ok, report) = run_verify(valid);
    assert!(ok, "inline-refined record field must verify in body VC & theorem: {report:?}");
    let fn_row = report
        .results
        .iter()
        .find(|r| r.function.as_str() == "use_width")
        .expect("missing use_width");
    assert_eq!(fn_row.status.as_str(), "proved");
    let thm_row = report
        .results
        .iter()
        .find(|r| r.function.as_str() == "theorem width_positive")
        .expect("missing theorem width_positive");
    assert_eq!(thm_row.status.as_str(), "tactic_checked");

    // Negative control: unrefined field must NOT satisfy require_width.
    let bad = r#"
        @no_implicit_prelude
        module test.t6134_rec_bad;

        public type UnrefinedVec is {
            bits: Int,
            width: Int,
        };

        fn require_width(w: Int{>= 1, <= 64}) -> Int { w }

        public fn use_width(a: UnrefinedVec) -> Int {
            require_width(a.width)
        }
    "#;
    let (bad_ok, bad_report) = run_verify(bad);
    assert!(!bad_ok, "unrefined field must fail require_width");
    let bad_row = bad_report
        .results
        .iter()
        .find(|r| r.function.as_str() == "use_width")
        .expect("missing use_width");
    assert_eq!(bad_row.status.as_str(), "failed");
}

#[test]
fn t6134_missing_lemma_stays_failed_not_inconclusive() {
    let src = r#"
        @no_implicit_prelude
        module test.t6134_missing_lemma;

        public theorem needs_missing(x: Int)
            ensures x + 1 > x
            proof {
                apply nonexistent_external_lemma;
            };
    "#;
    let (ok, report) = run_verify(src);
    assert!(!ok, "missing lemma must fail verification");
    let row = report
        .results
        .iter()
        .find(|r| r.function.as_str() == "theorem needs_missing")
        .expect("missing theorem needs_missing");
    assert_eq!(
        row.status.as_str(),
        "failed",
        "explicit missing-lemma failure must NOT be overwritten to inconclusive: {row:?}"
    );
}
