//! T5670: Bounded JSON decoding for source proof reports deeper than serde_json's
//! default 128-container limit, preserving byte, physical-nesting, and logical bounds
//! on ordinary thread stacks.

use verum_proof::{limits::AdmissionLimits, proof_checker::Term};
use verum_source_proof::{
    RECEIPT_JSON_NESTING_LIMIT, REPORT_BYTE_LIMIT, REPORT_JSON_NESTING_LIMIT, SourceOutcome,
    SourceReport, SourceRequest, check_json_envelope, decode_bounded_json, finite, replay, sha256,
};

fn with_ordinary_stack<F: FnOnce() + Send + 'static>(f: F) {
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(f)
        .unwrap()
        .join()
        .unwrap();
}

fn measure_json_nesting(bytes: &[u8]) -> usize {
    let mut depth = 0usize;
    let mut max_depth = 0usize;
    let mut quoted = false;
    let mut escaped = false;
    for &b in bytes {
        if quoted {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == b'"' {
                quoted = false;
            }
            continue;
        }
        match b {
            b'"' => quoted = true,
            b'{' | b'[' => {
                depth += 1;
                max_depth = max_depth.max(depth);
            }
            b'}' | b']' => depth = depth.saturating_sub(1),
            _ => {}
        }
    }
    max_depth
}

#[test]
fn decodes_exact_t5669_finite_orbit_report_deeper_than_128_on_ordinary_stack() {
    with_ordinary_stack(|| {
        let raw = include_str!("fixtures/finite_orbit.vr");
        let source = raw.strip_suffix('\n').unwrap_or(raw);
        assert_eq!(
            sha256(source.as_bytes()),
            "8be81c90a9b8725edd1e289c9181a8f5b0d6883a835e78cd49623ea7b0d76d59",
            "fixture must match exact T5669 source without trailing LF"
        );
        let request = SourceRequest {
            profile: finite::PROFILE.into(),
            source: source.into(),
            declaration: "dev_orbit".into(),
        };
        let report = replay(&serde_json::to_vec(&request).expect("encode source request"));
        assert_eq!(report.status, "verified", "{:?}", report.diagnostic);
        let bytes = serde_json::to_vec(&report).expect("serialize verified report");
        let physical_depth = measure_json_nesting(&bytes);
        assert!(
            physical_depth > 128,
            "expected T5669 report physical JSON depth > 128, got {physical_depth}"
        );

        // Confirm default serde_json fails on this exact report (proving the regression).
        assert!(
            serde_json::from_slice::<SourceReport>(&bytes).is_err(),
            "default serde_json::from_slice must hit its 128 recursion cap at depth {physical_depth}"
        );

        // Shared bounded decoder must succeed and validate cleanly.
        let (decoded, outcome) = SourceReport::decode_for(&bytes, &request)
            .expect("bounded decoder must accept valid report deeper than 128 containers");
        assert_eq!(outcome, SourceOutcome::Verified);
        assert_eq!(decoded.source.declaration, "dev_orbit");
        assert_eq!(decoded.profile, finite::PROFILE);

        // Wrapped inside a receipt-like envelope (adding outer JSON depth), bounded decode succeeds.
        let wrapped = serde_json::to_vec(&serde_json::json!({
            "id": "job-1",
            "proof": serde_json::from_str::<serde_json::Value>("null").unwrap(),
        }))
        .unwrap();
        let mut receipt_bytes = Vec::with_capacity(bytes.len() + 64);
        receipt_bytes.extend_from_slice(br#"{"id":"job-1","proof":"#);
        receipt_bytes.extend_from_slice(&bytes);
        receipt_bytes.extend_from_slice(b"}");
        let _ = wrapped;
        let receipt_val: serde_json::Value = decode_bounded_json(
            &receipt_bytes,
            4 * REPORT_BYTE_LIMIT,
            RECEIPT_JSON_NESTING_LIMIT,
        )
        .expect("bounded receipt reload must handle embedded deep report");
        let inner_bytes = serde_json::to_vec(&receipt_val["proof"]).unwrap();
        let (_, inner_outcome) = SourceReport::decode_for(&inner_bytes, &request)
            .expect("re-serialized embedded proof must validate");
        assert_eq!(inner_outcome, SourceOutcome::Verified);

        // Negative controls on the exact T5669 payload:
        // 1. Mismatched declaration / source request fails validation.
        let wrong_decl = SourceRequest {
            profile: finite::PROFILE.into(),
            source: source.into(),
            declaration: "other_fn".into(),
        };
        assert!(SourceReport::decode_for(&bytes, &wrong_decl).is_err());

        // 2. Truncated report fails cleanly before full deserialization.
        assert!(SourceReport::decode_for(&bytes[..bytes.len() - 1], &request).is_err());
        assert!(SourceReport::decode_for(&bytes[..bytes.len() / 2], &request).is_err());

        // 3. Trailing garbage fails decoder.end().
        let mut trailing = bytes.clone();
        trailing.extend_from_slice(b" {}");
        assert!(SourceReport::decode_for(&trailing, &request).is_err());
    });
}

#[test]
fn bounded_json_decoder_rejects_over_budget_malformed_and_logical_overflow_controls() {
    with_ordinary_stack(|| {
        // 1. Over-budget byte length
        let big = vec![b' '; REPORT_BYTE_LIMIT + 1];
        assert!(SourceReport::decode_bounded(&big).is_err());

        // 2. Over-budget physical JSON nesting (exceeds REPORT_JSON_NESTING_LIMIT)
        let too_deep = REPORT_JSON_NESTING_LIMIT + 1;
        let mut deep_json = Vec::with_capacity(too_deep * 2);
        deep_json.resize(too_deep, b'[');
        deep_json.resize(too_deep * 2, b']');
        assert!(check_json_envelope(&deep_json, REPORT_JSON_NESTING_LIMIT).is_err());
        assert!(decode_bounded_json::<serde_json::Value>(
            &deep_json,
            REPORT_BYTE_LIMIT,
            REPORT_JSON_NESTING_LIMIT,
        )
        .is_err());

        // 3. Malformed container nesting (mismatched and unclosed)
        for bad in [&b"{]"[..], &b"[}"[..], &b"{\"a\":[1,2}"[..], &b"\"unclosed"[..]] {
            assert!(check_json_envelope(bad, REPORT_JSON_NESTING_LIMIT).is_err());
            assert!(SourceReport::decode_bounded(bad).is_err());
        }

        // 4. Ordinary logical depth limit (AdmissionLimits::DEFAULT.max_depth) still enforced
        // even when physical JSON nesting stays under REPORT_JSON_NESTING_LIMIT.
        let mut deep_term = Term::universe(0);
        for _ in 0..=AdmissionLimits::DEFAULT.max_depth + 2 {
            deep_term = Term::lam(Term::universe(0), deep_term);
        }
        let mut report = SourceReport::failure("rejected", "test", "probe", "synthetic");
        report.conclusion = Some(deep_term);
        assert!(
            report.check_logical_limits().is_err(),
            "logical depth above AdmissionLimits::DEFAULT.max_depth must be rejected"
        );
    });
}
