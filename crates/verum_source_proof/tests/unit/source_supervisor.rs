use super::*;
use crate::{PROFILE, finite, replay, replay_with_requires};
use serde_json::{Value, json};
use verum_common::List;

fn sample(requires: bool) -> (SourceRequest, List<u8>, Header, Value) {
    let request = SourceRequest {
        profile: if requires { finite::PROFILE } else { PROFILE }.into(),
        declaration: "t".into(),
        source: if requires {
            "fn t(x:Bool)->Bool requires x ensures result { x }"
        } else {
            "theorem t(A:Type,x:A):A proof=x;"
        }
        .into(),
    };
    let input: List<_> = serde_json::to_vec(&request).unwrap().into();
    let report = if requires {
        replay_with_requires(&input)
    } else {
        replay(&input)
    };
    assert_eq!(report.status, "verified");
    let header = Header {
        closed: false,
        request_sha256: sha256(&input).into(),
        check_requires: requires,
        installed: InstalledLimits {
            cpu_seconds: 2,
            address_space_bytes: None,
            stack_bytes: 8388608,
            output_bytes: WORKER_LIMITS.process.output_bytes,
        },
    };
    (
        request,
        input,
        header,
        serde_json::to_value(report).unwrap(),
    )
}

fn frame(header: &Header, report: &Value) -> List<u8> {
    let mut bytes: List<u8> = serde_json::to_vec(header).unwrap().into();
    bytes.push(b'\n');
    serde_json::to_writer(&mut bytes, report).unwrap();
    bytes
}

#[test]
fn damaged_mixed_or_unbound_worker_output_is_inconclusive() {
    let (request, input, header, report) = sample(false);
    let expected = header.installed;
    let refuses = |bytes: &[u8], requires, expected| {
        let mut receipt = Receipt::new(&input, requires);
        let error = receipt.consume(bytes, expected, &request).unwrap_err();
        assert_eq!(error.code, "worker_protocol");
        assert_eq!(interrupted(&error), ReplayOutcome::Inconclusive);
        assert!(receipt.report.is_none() && receipt.worker.installed.is_none());
    };
    let bytes = frame(&header, &report);
    refuses(b"", false, expected);
    let header_end = bytes.iter().position(|&b| b == b'\n').unwrap() + 1;
    refuses(&bytes.as_slice()[..header_end], false, expected);
    refuses(&bytes.as_slice()[..bytes.len() - 1], false, expected);
    refuses(&bytes, true, expected);
    // An ordinary or legacy private response carries no attestation of
    // the stricter single-file environment.
    let mut closed = Receipt::new(&input, false);
    closed.closed = true;
    let error = closed.consume(&bytes, expected, &request).unwrap_err();
    assert_eq!(error.code, "worker_protocol");
    assert!(closed.report.is_none() && closed.worker.installed.is_none());
    refuses(
        &bytes,
        false,
        InstalledLimits {
            cpu_seconds: 1,
            ..expected
        },
    );
    refuses(b"{}\n{}", false, expected);
    let mut trailing = bytes.clone();
    trailing.push(b']');
    refuses(&trailing, false, expected);
    for (path, value) in [
        ("/elaborator", json!("alien")),
        ("/source/span/start", json!(1)),
        ("/source/sha256", json!(sha256(b"other"))),
        ("/source/declaration", json!("other")),
        ("/native/checker", json!("wrong")),
        (
            "/native/worker",
            json!(WorkerReceipt {
                requested: WORKER_LIMITS,
                installed: Some(expected)
            }),
        ),
        ("/native/accepted", json!(false)),
        ("/status", json!("inconclusive")),
        ("/native/outcome", json!("resource_exhausted")),
        ("/conclusion", json!({"Var":0})),
        ("/telescope/0/domain", json!({"Var":0})),
        ("/judgment/certificate/claimed_type", json!({"Var":0})),
    ] {
        let mut changed = report.clone();
        *changed.pointer_mut(path).unwrap() = value;
        refuses(&frame(&header, &changed), false, expected);
    }
    let altered = Header {
        request_sha256: sha256(b"other wire bytes").into(),
        ..header
    };
    refuses(&frame(&altered, &report), false, expected);
    let mut valid = Receipt::new(&input, false);
    valid.consume(&bytes, expected, &request).unwrap();
    assert_eq!(valid.outcome, ReplayOutcome::Accepted);
}

#[test]
fn execution_failures_cannot_masquerade_as_semantic_source_refusals() {
    let (mut request, _, mut header, _) = sample(false);
    request.source = "theorem t(A:Type,x:A):A proof=A;".into();
    let input = serde_json::to_vec(&request).unwrap();
    header.request_sha256 = sha256(&input).into();
    let mut report = replay(&input);
    assert!(report.native.is_none());
    assert_eq!(report.validate_for(&request), Ok(SourceOutcome::Rejected));
    for (stage, code) in [
        ("process", "worker_failed"),
        ("process", "output_limit"),
        ("protocol", "invalid_native_report"),
    ] {
        report.diagnostic = Some(diagnostic(stage, code, "arbitrary diagnostic text"));
        for status in ["rejected", "unsupported"] {
            report.status = status.into();
            let mut receipt = Receipt::new(&input, false);
            let error = receipt
                .consume(&frame(&header, &json!(report)), header.installed, &request)
                .unwrap_err();
            assert_eq!(error.code, "worker_protocol");
            assert_eq!(interrupted(&error), ReplayOutcome::Inconclusive);
            assert!(receipt.report.is_none() && receipt.worker.installed.is_none());
        }
        report.status = "inconclusive".into();
        let mut receipt = Receipt::new(&input, false);
        receipt
            .consume(&frame(&header, &json!(report)), header.installed, &request)
            .unwrap();
        let expected = if code == "output_limit" {
            ReplayOutcome::ResourceExhausted
        } else {
            ReplayOutcome::Inconclusive
        };
        assert_eq!(receipt.outcome, expected);
    }
}

#[test]
fn conditional_success_does_not_hide_missing_or_exhausted_evidence() {
    let (request, input, header, mut report) = sample(true);
    let mut receipt = Receipt::new(&input, true);
    let evidence = "/implementation/requires_evidence";
    *report.pointer_mut(evidence).unwrap() = Value::Null;
    let error = receipt
        .consume(&frame(&header, &report), header.installed, &request)
        .unwrap_err();
    assert_eq!(error.code, "worker_protocol");
    *report.pointer_mut(evidence).unwrap() = json!(Outcome::output_limit());
    receipt
        .consume(&frame(&header, &report), header.installed, &request)
        .unwrap();
    assert_eq!(receipt.outcome, ReplayOutcome::ResourceExhausted);
    assert_eq!(receipt.diagnostic.unwrap().code, "output_limit");
    assert_eq!(receipt.report.unwrap().status, "verified");
}

#[test]
fn output_cutoff_and_signalled_resource_limits_are_distinct_from_protocol_errors() {
    let (request, input, header, report) = sample(false);
    let bytes = frame(&header, &report);
    let expected = InstalledLimits {
        output_bytes: bytes.len() as u64 - 1,
        ..header.installed
    };
    let mut receipt = Receipt::new(&input, false);
    let error = receipt.consume(&bytes, expected, &request).unwrap_err();
    assert_eq!(error.code, "output_limit");
    assert!(receipt.report.is_none() && receipt.worker.installed.is_none());
    for code in ["wall_limit", "cpu_limit", "memory_limit", "output_limit"] {
        assert_eq!(
            interrupted(&diagnostic("process", code, "")),
            ReplayOutcome::ResourceExhausted
        );
    }
    for code in ["sandbox_unavailable", "worker_failed", "worker_protocol"] {
        assert_eq!(
            interrupted(&diagnostic("process", code, "")),
            ReplayOutcome::Inconclusive
        );
    }
    // Only the native checker's own category determines native refusals.
    let mut raw = replay(&input);
    let native = raw.native.as_mut().unwrap();
    native.accepted = false;
    native.outcome = ReplayOutcome::ResourceExhausted;
    native.diagnostic = Some(diagnostic("unknown", "future_kind", ""));
    raw.diagnostic = native.diagnostic.clone();
    raw.status = "inconclusive".into();
    raw.judgment = None;
    raw.conclusion = None;
    raw.telescope.clear();
    receipt
        .consume(&frame(&header, &json!(raw)), header.installed, &request)
        .unwrap();
    assert_eq!(receipt.outcome, ReplayOutcome::ResourceExhausted);
}
