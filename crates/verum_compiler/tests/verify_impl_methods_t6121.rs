#![cfg(test)]

//! T6121 regression suite: `ItemKind::Impl` and `protocol` method verification
//! under canonical owner-qualified labels matching `scripts/ci/proof_gate.py`.

use std::io::Write;
use std::path::PathBuf;
use tempfile::NamedTempFile;
use verum_ast::{FileId, ItemKind};
use verum_compiler::verify_cmd::{
    VerifyCommand, format_impl_method_label, format_protocol_method_label,
};
use verum_compiler::{CompilerOptions, Session, VerifyMode};
use verum_fast_parser::FastParser;

fn run_verify_source(source: &str) -> (bool, verum_compiler::verify_cmd::VerificationReportJson) {
    let mut file = NamedTempFile::new().expect("create temp vr");
    write!(file, "{source}").expect("write vr");
    let opts = CompilerOptions {
        input: file.path().to_path_buf(),
        output: PathBuf::from("/tmp/t6121_verify_test.out"),
        verify_mode: VerifyMode::Proof,
        ..Default::default()
    };
    let mut session = Session::new(opts);
    let cmd = VerifyCommand::new(&mut session);
    let (json_opt, res) = cmd.run_with_report(None);
    let json = json_opt.expect("expected JSON report from VerifyCommand::run_with_report");
    (res.is_ok(), json)
}

#[test]
fn canonical_method_labels_match_proof_gate_format() {
    let src = r#"
        type Read<T> is protocol {
            fn count(&self) -> Int{>= 0};
        };
        type MambaBlock<D: meta Int, N: meta Int> is { x: Int };
        implement<D: meta Int, N: meta Int> MambaBlock<D, N> {
            fn new(k: Int{> 0}) -> Int { k }
        }
        implement<T: Eq> Read<T> for Reader<T> where T: Clone {
            fn count(&self) -> Int{>= 0} { 1 }
        }
        implement InfinityFunctor<PointSimplicialSet, PointSimplicialSet> for IdentityInfinityFunctor {
            fn preserves_faces(i: Int{>= 0}) -> Bool { true }
        }
    "#;
    let module = FastParser::new()
        .parse_module_str(src, FileId::new(1))
        .expect("parse");

    let mut labels: Vec<String> = Vec::new();
    for item in &module.items {
        match &item.kind {
            ItemKind::Type(td) => {
                if let verum_ast::decl::TypeDeclBody::Protocol(pb) = &td.body {
                    for pi in &pb.items {
                        if let verum_ast::decl::ProtocolItemKind::Function { decl, .. } = &pi.kind {
                            labels.push(
                                format_protocol_method_label(td.name.as_str(), decl.name.as_str())
                                    .to_string(),
                            );
                        }
                    }
                }
            }
            ItemKind::Impl(imp) => {
                for ii in &imp.items {
                    if let verum_ast::decl::ImplItemKind::Function(fd) = &ii.kind {
                        labels.push(
                            format_impl_method_label(&imp.kind, fd.name.as_str()).to_string(),
                        );
                    }
                }
            }
            _ => {}
        }
    }

    assert_eq!(
        labels,
        vec![
            "method protocol Read.count",
            "method MambaBlock<D,N>.new",
            "method Read<T> for Reader<T>.count",
            "method InfinityFunctor<PointSimplicialSet,PointSimplicialSet> for IdentityInfinityFunctor.preserves_faces",
        ]
    );
}

#[test]
fn inherent_impl_methods_verify_positively_and_reject_broken_contracts() {
    let valid_src = r#"
        @no_implicit_prelude
        module test.t6121_inherent;

        type Reader is { count: Int };

        implement Reader {
            public fn depth(&self) -> Int
                requires self.count >= 0
                ensures result == self.count && result >= 0
            {
                return self.count;
            }
        }
    "#;
    let (ok, report) = run_verify_source(valid_src);
    assert!(ok, "valid inherent impl method must verify: {report:?}");
    let row = report
        .results
        .iter()
        .find(|r| r.function.as_str() == "method Reader.depth")
        .expect("expected method Reader.depth in report");
    assert_eq!(row.status.as_str(), "proved");

    // Negative control: broken postcondition must FAIL under the same qualified label.
    let invalid_src = r#"
        @no_implicit_prelude
        module test.t6121_inherent_bad;

        type Reader is { count: Int };

        implement Reader {
            public fn depth(&self) -> Int
                requires self.count >= 0
                ensures result > self.count
            {
                return self.count;
            }
        }
    "#;
    let (bad_ok, bad_report) = run_verify_source(invalid_src);
    assert!(!bad_ok, "broken inherent impl method must fail verification");
    let bad_row = bad_report
        .results
        .iter()
        .find(|r| r.function.as_str() == "method Reader.depth")
        .expect("expected method Reader.depth in failing report");
    assert_eq!(bad_row.status.as_str(), "failed");
}

#[test]
fn same_named_methods_across_distinct_owners_never_collide() {
    let src = r#"
        @no_implicit_prelude
        module test.t6121_collision;

        type Alpha is { v: Int };
        type Beta is { v: Int };

        fn as_raw(x: Int{>= 0}) -> Int{>= 0} { x }

        implement Alpha {
            public fn as_raw(&self, x: Int{>= 0}) -> Int{>= 0} { x }
        }

        implement Beta {
            public fn as_raw(&self, x: Int{>= 0}) -> Int{>= 0} { x + 1 }
        }
    "#;
    let (ok, report) = run_verify_source(src);
    assert!(ok, "distinct owners must all verify: {report:?}");
    let names: Vec<&str> = report.results.iter().map(|r| r.function.as_str()).collect();
    assert!(names.contains(&"as_raw"), "missing free fn as_raw: {names:?}");
    assert!(
        names.contains(&"method Alpha.as_raw"),
        "missing method Alpha.as_raw: {names:?}"
    );
    assert!(
        names.contains(&"method Beta.as_raw"),
        "missing method Beta.as_raw: {names:?}"
    );
    for r in &report.results {
        assert_eq!(r.status.as_str(), "proved", "unexpected status for {}", r.function);
    }
}

#[test]
fn protocol_specs_check_realizability_and_protocol_impls_check_bodies() {
    let valid_src = r#"
        @no_implicit_prelude
        module test.t6121_proto_ok;

        type Read<T> is protocol {
            fn count(&self, n: Int{>= 0}) -> Int{>= 0};
        };

        type Boxed<T> is { item: T };

        implement<T> Read<T> for Boxed<T> {
            fn count(&self, n: Int{>= 0}) -> Int{>= 0} {
                n + 1
            }
        }
    "#;
    let (ok, report) = run_verify_source(valid_src);
    assert!(ok, "valid protocol spec + impl must verify: {report:?}");
    let proto_row = report
        .results
        .iter()
        .find(|r| r.function.as_str() == "method protocol Read.count")
        .expect("missing method protocol Read.count");
    assert_eq!(proto_row.status.as_str(), "proved");
    let impl_row = report
        .results
        .iter()
        .find(|r| r.function.as_str() == "method Read<T> for Boxed<T>.count")
        .expect("missing method Read<T> for Boxed<T>.count");
    assert_eq!(impl_row.status.as_str(), "proved");

    // Negative control 1: unrealizable protocol contract must FAIL.
    let bad_proto_src = r#"
        @no_implicit_prelude
        module test.t6121_proto_bad;

        type BadProto is protocol {
            fn impossible(n: Int{>= 0}) -> Int{>= 0}
                ensures result < 0;
        };
    "#;
    let (bp_ok, bp_report) = run_verify_source(bad_proto_src);
    assert!(!bp_ok, "unrealizable protocol contract must fail");
    let bp_row = bp_report
        .results
        .iter()
        .find(|r| r.function.as_str() == "method protocol BadProto.impossible")
        .expect("missing method protocol BadProto.impossible");
    assert_eq!(bp_row.status.as_str(), "failed");

    // Negative control 2: protocol impl violating return refinement must FAIL.
    let bad_impl_src = r#"
        @no_implicit_prelude
        module test.t6121_proto_impl_bad;

        type Read<T> is protocol {
            fn count(&self, n: Int{>= 0}) -> Int{>= 0};
        };

        type Boxed<T> is { item: T };

        implement<T> Read<T> for Boxed<T> {
            fn count(&self, n: Int{>= 0}) -> Int{>= 0} {
                n - 1
            }
        }
    "#;
    let (bi_ok, bi_report) = run_verify_source(bad_impl_src);
    assert!(!bi_ok, "protocol impl violating refinement must fail");
    let bi_row = bi_report
        .results
        .iter()
        .find(|r| r.function.as_str() == "method Read<T> for Boxed<T>.count")
        .expect("missing method Read<T> for Boxed<T>.count");
    assert_eq!(bi_row.status.as_str(), "failed");
}

#[test]
fn alias_refined_self_receiver_flows_into_impl_method_verification() {
    let valid_src = r#"
        @no_implicit_prelude
        module test.t6121_self_alias;

        type PosInt is Int where |n| n >= 0;

        implement PosInt {
            public fn as_nonneg(&self) -> Int{>= 0} {
                *self
            }
        }
    "#;
    let (ok, report) = run_verify_source(valid_src);
    assert!(ok, "alias-refined self receiver must verify: {report:?}");
    let row = report
        .results
        .iter()
        .find(|r| r.function.as_str() == "method PosInt.as_nonneg")
        .expect("missing method PosInt.as_nonneg");
    assert_eq!(row.status.as_str(), "proved");

    // Negative control: returning *self - 1 violates Int{>= 0}.
    let bad_src = r#"
        @no_implicit_prelude
        module test.t6121_self_alias_bad;

        type PosInt is Int where |n| n >= 0;

        implement PosInt {
            public fn as_nonneg(&self) -> Int{>= 0} {
                *self - 1
            }
        }
    "#;
    let (bad_ok, bad_report) = run_verify_source(bad_src);
    assert!(!bad_ok, "violated return refinement on alias-refined self must fail");
    let bad_row = bad_report
        .results
        .iter()
        .find(|r| r.function.as_str() == "method PosInt.as_nonneg")
        .expect("missing method PosInt.as_nonneg");
    assert_eq!(bad_row.status.as_str(), "failed");
}
