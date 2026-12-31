use super::*;
use verum_proof::difference::{
    Evidence::{self, Cycle, Model},
    Step::Forward as F,
};
use verum_source_proof::guard_intent::plan::build_integer;

const NAME: &str = "deadline";
const SOURCE: &str = r#"@verify(formal)
fn deadline(now: Int, ttl: Int) -> Int
    requires now >= 0 && now <= 1000000000000 && ttl >= 1 && ttl <= 3600
    ensures result == now + ttl && result > now
    ensures result <= now + 3600
{
    now + ttl
}
"#;
const ORDER: [(usize, usize); 3] = [(0, 0), (0, 1), (1, 0)];

fn pin(source: &str) -> Text {
    let mut bytes = serde_json::to_vec(&build_integer(source, NAME).unwrap()).unwrap();
    bytes.push(b'\n');
    sha256(&bytes).into()
}

fn send(check: &Elimination<'_>, q: Query, proofs: &[Evidence<'_>]) -> Box<[u8]> {
    let cases: Box<[_]> = proofs
        .iter()
        .enumerate()
        .map(|(index, &evidence)| branch::Case { index, evidence })
        .collect();
    check
        .with_request(q, |req| {
            serde_json::to_vec(&wire::packet(req, &cases))
                .unwrap()
                .into_boxed_slice()
        })
        .unwrap()
}

// The sender uses the original individual API, not the receiver's inventory.
// The three residuals are 0 != 0, ttl <= 0 and 3600 < ttl.
fn packets(source: &str, domain: Evidence<'_>, middle: Evidence<'_>) -> [Box<[u8]>; 9] {
    let plan = build_integer(source, NAME).unwrap();
    let [a, b, c] =
        ORDER.map(|(slot, part)| Elimination::prepare(source, &plan, &plan, slot, part).unwrap());
    [
        a.trace().into(),
        send(&a, Query::Domain, &[domain]),
        send(&a, Query::Violation, &[Cycle(&[F(4)]), Cycle(&[F(4)])]),
        b.trace().into(),
        send(&b, Query::Domain, &[domain]),
        send(&b, Query::Violation, &[middle]),
        c.trace().into(),
        send(&c, Query::Domain, &[domain]),
        send(&c, Query::Violation, &[Cycle(&[F(3), F(4)])]),
    ]
}
fn normal() -> [Box<[u8]>; 9] {
    packets(SOURCE, Model(&[5, 3600]), Cycle(&[F(2), F(4)]))
}
const ALL: [usize; 9] = [0, 1, 2, 3, 4, 5, 6, 7, 8];
const DOMAIN: [usize; 6] = [0, 1, 3, 4, 6, 7];

fn stream(rows: &[Box<[u8]>], order: &[usize]) -> List<u8> {
    let mut bytes = List::new();
    for &index in order {
        bytes.extend_from_slice(&rows[index]);
        bytes.push(b'\n');
    }
    bytes
}

fn check(source: &str, bytes: List<u8>) -> Result<(u8, Value)> {
    let (code, b) = run(
        &["--replay-all", NAME, pin(source).as_str(), "packets"],
        source,
        |_| Ok(bytes),
    )?;
    Ok((code, serde_json::from_slice(b.as_slice())?))
}
fn no_evidence(_: &str) -> Result<List<u8>> {
    panic!("opened unapproved evidence")
}

#[test]
fn all_addresses_requests_and_packet_bytes_are_bound() {
    let p = pin(SOURCE);
    let (rc, bytes) = run(&["--statement-all", NAME, p.as_str()], SOURCE, no_evidence).unwrap();
    assert_eq!(rc, 0);
    let statement: Value = serde_json::from_slice(bytes.as_slice()).unwrap();
    assert!(statement.get("outcome").is_none());
    assert_eq!(statement["selectors"].as_array().unwrap().len(), 3);
    let rows = normal();
    for (ordinal, (slot, part)) in ORDER.into_iter().enumerate() {
        let item = &statement["selectors"][ordinal];
        assert_eq!(item["ordinal"], ordinal);
        assert_eq!(item["slot"], slot);
        assert_eq!(item["component"], part);
        for (label, key) in [
            ("Trace", "trace_sha256"),
            ("Domain", "domain_sha256"),
            ("Violation", "violation_sha256"),
        ] {
            let (_, data) = run(
                &[
                    "--request",
                    label,
                    NAME,
                    p.as_str(),
                    &slot.to_string(),
                    &part.to_string(),
                ],
                SOURCE,
                no_evidence,
            )
            .unwrap();
            assert_eq!(sha256(data.as_slice()), item[key].as_str().unwrap());
            if label == "Trace" {
                assert_eq!(data.as_slice(), rows[ordinal * 3].as_ref());
            }
        }
    }
    let (rc, reply) = check(SOURCE, stream(&rows, &ALL)).unwrap();
    assert_eq!(rc, 0);
    assert_eq!(reply["outcome"], "NoViolationInDomain");
    assert_eq!(reply["selectors"], statement["selectors"]);
    assert_eq!(reply["records_per_component"], 3);
}

#[test]
fn source_and_last_residual_are_checked_before_opening_evidence() {
    let p = pin(SOURCE);
    let other = SOURCE.replace("ttl >= 1", "ttl >= 0");
    let bad = sha256(&serde_json::to_vec(&build_integer(SOURCE, NAME).unwrap()).unwrap());
    for (input, pin) in [(other.as_str(), p.as_str()), (SOURCE, bad.as_str())] {
        let error = run(&["--replay-all", NAME, pin, "never"], input, no_evidence).unwrap_err();
        assert_eq!(error.response()["code"], "plan_mismatch");
    }
    let hard = SOURCE.replace("result <= now + 3600", "result <= 3600");
    let err = run(
        &["--replay-all", NAME, pin(&hard).as_str(), "never"],
        &hard,
        no_evidence,
    )
    .unwrap_err()
    .response();
    assert_eq!(err["outcome"], "unsupported");
    assert_eq!(err["code"], "not_difference");
    assert_eq!(err["address"]["ordinal"], 2);
    assert_eq!(err["address"]["slot"], 1);
    assert_eq!(err["address"]["component"], 0);
}

#[test]
fn no_duplicate_reordered_or_dropped_component_even_when_premises_match() {
    let rows = normal();
    for (order, code) in [
        ([0, 1, 2, 0, 1, 2, 6, 7, 8], "trace_mismatch"),
        ([3, 4, 5, 0, 1, 2, 6, 7, 8], "trace_mismatch"),
        ([0, 4, 2, 3, 1, 5, 6, 7, 8], "wrong_input_or_encoding"),
        ([0, 1, 2, 3, 4, 8, 6, 7, 5], "wrong_input_or_encoding"),
        ([0, 2, 1, 3, 4, 5, 6, 7, 8], "wrong_input_or_encoding"),
    ] {
        assert_eq!(
            check(SOURCE, stream(&rows, &order)).unwrap_err().response()["code"],
            code
        );
    }
    let mut short = stream(&rows, &ALL);
    short.pop();
    assert_eq!(
        check(SOURCE, short).unwrap_err().response()["code"],
        "truncated_packet"
    );
    assert_eq!(
        check(SOURCE, stream(&rows, &ALL[..8]))
            .unwrap_err()
            .response()["code"],
        "incomplete_inventory"
    );
    assert_eq!(
        check(SOURCE, stream(&rows, &DOMAIN))
            .unwrap_err()
            .response()["code"],
        "missing_violation"
    );
    let mut extra = stream(&rows, &ALL);
    extra.extend_from_slice(b"{}\n");
    assert_eq!(
        check(SOURCE, extra).unwrap_err().response()["code"],
        "invalid_packet_sequence"
    );
}

#[test]
fn counterexample_never_accepts_an_unverified_suffix() {
    let changed = SOURCE.replace("ttl >= 1", "ttl >= 0");
    let mut rows = packets(&changed, Model(&[5, 0]), Model(&[5, 0]));
    let (rc, reply) = check(&changed, stream(&rows, &ALL)).unwrap();
    assert_eq!(rc, 1);
    assert_eq!(
        reply["outcome"],
        json!({"Counterexample":{"slot":0,"component":1,"arm":"Direct"}})
    );
    rows[8] = normal()[8].clone();
    let err = check(&changed, stream(&rows, &ALL)).unwrap_err().response();
    assert_eq!(err["code"], "wrong_input_or_encoding");
    assert_eq!(err["address"]["ordinal"], 2);
    assert_eq!(err["address"]["slot"], 1);
    assert_eq!(err["address"]["component"], 0);
}

#[test]
fn every_empty_domain_requires_its_own_certificate_and_forbids_violations() {
    let empty = SOURCE.replace("ttl <= 3600", "ttl <= 0");
    let rows = packets(&empty, Cycle(&[F(2), F(3)]), Cycle(&[F(2), F(4)]));
    let (rc, reply) = check(&empty, stream(&rows, &DOMAIN)).unwrap();
    assert_eq!(rc, 1);
    assert_eq!(reply["outcome"], "EmptyDomain");
    assert_eq!(reply["records_per_component"], 2);
    assert_eq!(
        check(&empty, stream(&rows, &ALL)).unwrap_err().response()["code"],
        "trailing_packet"
    );
    assert_eq!(
        check(&empty, stream(&rows, &[0, 1, 3, 4, 6, 1]))
            .unwrap_err()
            .response()["code"],
        "wrong_input_or_encoding"
    );
    assert!(check(&empty, stream(&rows, &DOMAIN[..4])).is_err());
}

#[test]
fn bounded_stream_includes_all_lf_bytes() {
    assert_eq!(
        bounded(io::repeat(0).take(MAX_BYTES as u64)).unwrap().len(),
        MAX_BYTES
    );
    assert_eq!(
        bounded(io::repeat(0)).unwrap_err().response()["code"],
        "byte_limit"
    );
}

#[test]
fn branch_and_row_belong_to_the_approved_occurrence() {
    let rows = packets(SOURCE, Model(&[5, 3600]), Cycle(&[F(2)]));
    let err = check(SOURCE, stream(&rows, &ALL)).unwrap_err().response();
    assert_eq!(err["code"], "broken_cycle");
    assert_eq!(
        err["address"],
        json!({"ordinal":1,"slot":0,"component":1,"branch":0,"row":null})
    );
    let rows = packets(SOURCE, Model(&[5, 0]), Cycle(&[F(2), F(4)]));
    let err = check(SOURCE, stream(&rows, &ALL)).unwrap_err().response();
    assert_eq!(err["code"], "false_row");
    assert_eq!(
        err["address"],
        json!({"ordinal":0,"slot":0,"component":0,"branch":0,"row":2})
    );
}
