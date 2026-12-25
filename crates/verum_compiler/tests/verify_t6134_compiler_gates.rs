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

#[test]
fn t6136_shorthand_and_branching_record_init_result_and_const_scoping() {
    let ok_src = r#"
        @no_implicit_prelude
        module test.t6136_ok;

        public const INF_VAL: Float = 1.0 / 0.0;

        public type Z3 is {
            value: Int{>= 0, < 3},
        };

        public type Wrap is {
            width: Int{>= 1},
        };

        public fn make_wrap(width: Int{>= 1}) -> Wrap
            ensures result.width == width
        {
            Wrap { width }
        }

        public fn z3_add(x: &Z3, y: &Z3) -> Z3 {
            let s = x.value + y.value;
            if s >= 3 {
                Z3 { value: s - 3 }
            } else {
                Z3 { value: s }
            }
        }

        public type Result<T, E> is Ok(T) | Err(E);
        implement<T, E> Result<T, E> {
            public fn is_ok(&self) -> Bool {
                match self {
                    Result.Ok(_) => true,
                    Result.Err(_) => false,
                }
            }
        }

        public fn check_span(offset: Int, count: Int, limit: Int) -> Result<(), Int>
            ensures result.is_ok() => (offset >= 0 && count >= 0 && offset + count <= limit)
        {
            if offset < 0 || count < 0 || offset + count > limit {
                Result.Err(1)
            } else {
                Result.Ok(())
            }
        }

        public fn unused_inf_in_body(x: Float, n: Int{> 0}) -> Int {
            if x != x { let _ = INF_VAL; }
            100 / n
        }
    "#;
    let (ok, report) = run_verify(ok_src);
    assert!(ok, "all T6136 positive functions must verify cleanly: {report:?}");
    for name in ["make_wrap", "z3_add", "check_span", "unused_inf_in_body"] {
        let row = report
            .results
            .iter()
            .find(|r| r.function.as_str() == name)
            .unwrap_or_else(|| panic!("missing {name}"));
        assert_eq!(row.status.as_str(), "proved", "{name} expected proved: {row:?}");
    }

    // Negative controls:
    // 1. Out-of-range record literal construction MUST fail.
    // 2. Non-scalar constant referenced directly in a contract MUST remain inconclusive.
    let bad_src = r#"
        @no_implicit_prelude
        module test.t6136_bad;

        public const INF_VAL: Float = 1.0 / 0.0;

        public type Z3 is {
            value: Int{>= 0, < 3},
        };

        public fn bad_z3(x: &Z3, y: &Z3) -> Z3 {
            Z3 { value: x.value + y.value }
        }

        public fn contract_reads_inf(x: Float) -> Float
            ensures result == INF_VAL
        {
            x
        }
    "#;
    let (bad_ok, bad_report) = run_verify(bad_src);
    assert!(!bad_ok, "negative controls must fail verification");
    let bad_z3 = bad_report
        .results
        .iter()
        .find(|r| r.function.as_str() == "bad_z3")
        .expect("missing bad_z3");
    assert_eq!(bad_z3.status.as_str(), "failed", "bad_z3 must fail: {bad_z3:?}");
    let bad_inf = bad_report
        .results
        .iter()
        .find(|r| r.function.as_str() == "contract_reads_inf")
        .expect("missing contract_reads_inf");
    assert_eq!(
        bad_inf.status.as_str(),
        "inconclusive",
        "contract mentioning non-scalar INF_VAL must be inconclusive: {bad_inf:?}"
    );
}

#[test]
fn t6136_pow2_self_type_and_path_trans_assert_with_negative_control() {
    let ok_src = r#"
        @no_implicit_prelude
        module test.t6136_sw_ok;

        public type PartialEq is protocol {
            fn eq(&self, other: &Self) -> Bool;
        };
        public type Pow2 is {
            has_zero: Bool,
            has_one: Bool,
        };
        public fn pow2_join(x: &Pow2, y: &Pow2) -> Pow2 {
            Pow2 { has_zero: x.has_zero || y.has_zero, has_one: x.has_one || y.has_one }
        }
        implement PartialEq for Pow2 {
            fn eq(&self, other: &Self) -> Bool {
                self.has_zero == other.has_zero && self.has_one == other.has_one
            }
        }
        public type PathInt is {
            lhs: Int,
            rhs: Int,
            proof_tag: Int,
        };
        public fn path_trans(p: PathInt, q: PathInt) -> PathInt {
            assert(p.rhs == q.lhs, "endpoints must meet");
            PathInt { lhs: p.lhs, rhs: q.rhs, proof_tag: p.proof_tag + q.proof_tag + 1 }
        }

        public theorem ok_pow2_idem(x: Pow2)
            ensures pow2_join(&x, &x).eq(&x)
            proof by auto;

        public theorem ok_path_trans(p: PathInt, q: PathInt)
            requires p.rhs == q.lhs
            ensures path_trans(p, q).lhs == p.lhs
            proof by auto;
    "#;
    let (ok, report) = run_verify(ok_src);
    assert!(ok, "Pow2 &Self and guarded path_trans must discharge: {report:?}");
    for name in ["theorem ok_pow2_idem", "theorem ok_path_trans"] {
        let row = report
            .results
            .iter()
            .find(|r| r.function.as_str() == name)
            .unwrap_or_else(|| panic!("missing {name}"));
        assert_eq!(row.status.as_str(), "tactic_checked", "{name}: {row:?}");
    }

    let bad_src = r#"
        @no_implicit_prelude
        module test.t6136_sw_bad;

        public type PathInt is {
            lhs: Int,
            rhs: Int,
            proof_tag: Int,
        };
        public fn path_trans(p: PathInt, q: PathInt) -> PathInt {
            assert(p.rhs == q.lhs, "endpoints must meet");
            PathInt { lhs: p.lhs, rhs: q.rhs, proof_tag: p.proof_tag + q.proof_tag + 1 }
        }

        public theorem bad_path_trans(p: PathInt, q: PathInt)
            ensures path_trans(p, q).lhs == p.lhs
            proof by auto;
    "#;
    let (bad_ok, bad_report) = run_verify(bad_src);
    assert!(
        !bad_ok,
        "negative control: unguarded call to path_trans MUST fail assert obligation: {bad_report:?}"
    );
}

#[test]
fn t6138_record_sorts_list_lengths_text_predicates_and_source_words_with_negative_controls() {
    let ok_src = r#"
        @no_implicit_prelude
        module test.t6138_ok;

        implement Text {
            public fn as_bytes(&self) -> &[Byte] { loop {} }
        }

        public const MASK7: Int = 85;

        public type Status is Low | High;

        implement Status {
            public fn rank(&self) -> Int {
                match self {
                    Status.Low => 0,
                    Status.High => 6,
                }
            }
        }

        public type OracleCfg is {
            min_confidence: Float,
        };

        public fn default_cfg() -> OracleCfg
            ensures result.min_confidence >= 0.0 && result.min_confidence <= 1.0
        {
            OracleCfg { min_confidence: 0.5 }
        }

        public type BitRec is {
            width: Int{>= 1, <= 64},
            bits: Int,
        };

        public fn make_zero(w: Int{>= 1, <= 64}) -> BitRec {
            BitRec { width: w, bits: 0 }
        }

        public fn shift_rec(a: BitRec, n: Int{>= 0}) -> BitRec {
            if n >= a.width { make_zero(a.width) }
            else { BitRec { width: a.width, bits: a.bits } }
        }

        public fn is_lower_id(value: &Text) -> Bool {
            let bytes = value.as_bytes();
            let len = bytes.len();
            if len == 0 { return false; }
            let mut i = 0;
            while i < len {
                let b = bytes[i];
                if !(b >= b'a' && b <= b'z') {
                    return false;
                }
                i += 1;
            }
            true
        }

        public type LowerId is Text where |id| is_lower_id(&id);

        public fn id_toml() -> LowerId {
            "toml"
        }

        public theorem ok_int_max_split(source: Int, left: Int, right: Int)
            requires source >= 0 && source < Int.MAX
            requires left == (source + 1) / 2 && right == (source + 1) - left
            ensures left + right == source + 1 && right >= 1
            proof by auto;

        public theorem ok_enum_rank()
            ensures Status.High.rank() == 6 && Status.Low.rank() == 0
            proof by auto;

        public theorem ok_const_mask(x: Int)
            requires x >= 0 && x < 128
            ensures (x & MASK7) >= 0 && (x & MASK7) <= MASK7
            proof by auto;
    "#;
    let (ok, report) = run_verify(ok_src);
    assert!(ok, "all T6138 positive obligations must pass: {report:?}");
    for name in ["default_cfg", "make_zero", "shift_rec", "id_toml"] {
        let row = report
            .results
            .iter()
            .find(|r| r.function.as_str() == name)
            .unwrap_or_else(|| panic!("missing {name}: {report:?}"));
        assert_eq!(row.status.as_str(), "proved", "{name}: {row:?}");
    }
    for name in [
        "theorem ok_int_max_split",
        "theorem ok_enum_rank",
        "theorem ok_const_mask",
    ] {
        let row = report
            .results
            .iter()
            .find(|r| r.function.as_str() == name)
            .unwrap_or_else(|| panic!("missing {name}: {report:?}"));
        assert_eq!(row.status.as_str(), "tactic_checked", "{name}: {row:?}");
    }

    // Negative controls: uppercase text literal and invalid float field MUST fail.
    let bad_src = r#"
        @no_implicit_prelude
        module test.t6138_bad;

        implement Text {
            public fn as_bytes(&self) -> &[Byte] { loop {} }
        }

        public type OracleCfg is {
            min_confidence: Float,
        };

        public fn bad_cfg() -> OracleCfg
            ensures result.min_confidence >= 0.0
        {
            OracleCfg { min_confidence: -0.25 }
        }

        public fn is_lower_id(value: &Text) -> Bool {
            let bytes = value.as_bytes();
            let len = bytes.len();
            if len == 0 { return false; }
            let mut i = 0;
            while i < len {
                let b = bytes[i];
                if !(b >= b'a' && b <= b'z') {
                    return false;
                }
                i += 1;
            }
            true
        }

        public type LowerId is Text where |id| is_lower_id(&id);

        public fn id_bad() -> LowerId {
            "TOML"
        }
    "#;
    let (bad_ok, bad_report) = run_verify(bad_src);
    assert!(!bad_ok, "negative controls must fail: {bad_report:?}");
    for name in ["bad_cfg", "id_bad"] {
        let row = bad_report
            .results
            .iter()
            .find(|r| r.function.as_str() == name)
            .unwrap_or_else(|| panic!("missing {name}: {bad_report:?}"));
        assert_eq!(row.status.as_str(), "failed", "{name} must fail: {row:?}");
    }
}
