use super::*;
use verum_proof::{
    difference::{
        Evidence::{Cycle, Model},
        Step::Forward as F,
    },
    difference_branch::Case,
    difference_branch_load::packet,
};

const SOURCE: &str = r#"@verify(formal)
fn cap(ttl: Int, remaining: Int) -> Int
requires ttl > 0 && remaining >= 0
ensures result <= ttl && result <= remaining
ensures result <= remaining
ensures result + 1 <= ttl
{ ttl }"#;

#[test]
fn full_inventory_even_for_unsupported_suffix_and_duplicate_formula() {
    let origin = build_integer(SOURCE, "cap").unwrap();
    let pin = sha256(format!("{}\n", serde_json::to_string(&origin).unwrap()).as_bytes());
    let reviewed = approved(SOURCE, "cap", &pin).unwrap();
    let edit = SOURCE.replace("result + 1", "result + 2");
    assert!(approved(&edit, "cap", &pin).is_err());
    let receiver = BoundPlan::bind(SOURCE, &reviewed, &origin, &[1, 0]).unwrap();
    let sender = BoundPlan::bind(SOURCE, &origin, &origin, &[1, 0]).unwrap();
    let save = |query, proof| {
        sender
            .with_request(query, |request| {
                let hash = sha256(&serde_json::to_vec(&request).unwrap());
                let bytes = serde_json::to_vec(&packet(
                    request,
                    &[Case {
                        index: 0,
                        evidence: proof,
                    }],
                ))
                .unwrap();
                (hash, bytes)
            })
            .unwrap()
    };
    let goal = |slot, component| Query::Violation { slot, component };
    let (domain_vc, domain) = save(Query::Domain, Model(&[1, 0, 0]));
    let (_, first) = save(goal(0, 0), Cycle(&[F(4), F(5)]));
    let (vc, second) = save(goal(0, 1), Model(&[1, 0, 1]));
    let (_, sibling) = save(goal(1, 0), Model(&[1, 0, 1]));
    let request = |selector| request_bytes(&receiver, selector).unwrap();
    assert_eq!(sha256(request("domain").as_slice()), domain_vc);
    assert_eq!(sha256(request("[0,1]").as_slice()), vc);
    assert_ne!(request("[0,1]"), request("[1,0]"));
    for selector in [
        "[2,0]", "[0,2]", "[3,0]", "[1]", "[0,1,2]", "Domain", "[-1,0]",
    ] {
        assert!(request_bytes(&receiver, selector).is_err(), "{selector}");
    }
    assert!(export(&receiver, &pin, &domain, &[&first, &sibling]).is_err());
    let short = export(&receiver, &pin, &domain, &[&first]).unwrap();
    assert_eq!(
        short.occurrences[1].unsubmitted_reason,
        Some("missing_packet")
    );
    let result = export(&receiver, &pin, &domain, &[&first, &second]).unwrap();
    compare_after_counterexample(&sender, &result, &short, &domain, &[&first, &second]);
    assert!(export(&receiver, &pin, &domain, &[&first, &second, &sibling]).is_err());
    let json = serde_json::to_value(result).unwrap();
    let rows = &json["occurrences"];
    assert_eq!(json["prefix"]["outcome"], "counterexample");
    assert_eq!(json["ensures_count"], 3);
    assert_eq!(rows.as_array().unwrap().len(), 4);
    assert_eq!(rows[1]["mapped_vc"]["request_sha256"], vc);
    for (ordinal, (slot, part)) in [(0usize, 0usize), (0, 1), (1, 0), (2, 0)]
        .into_iter()
        .enumerate()
    {
        let row = &rows[ordinal];
        assert_eq!(row["ordinal"], ordinal);
        assert_eq!(row["ensures_index"], slot);
        assert_eq!(row["component_index"], part);
        assert_eq!(
            row["component_id"],
            json["prefix"]["components"][ordinal][0]
        );
        let formula = json
            .pointer(row["formula_pointer"].as_str().unwrap())
            .unwrap();
        assert_eq!(
            formula,
            &serde_json::to_value(&origin.ensures[slot].conjuncts[part].formula).unwrap()
        );
        assert_eq!(
            row["ensures_span"],
            serde_json::to_value(&origin.ensures[slot].span).unwrap()
        );
        if ordinal >= 2 {
            assert_eq!(row["unsubmitted_reason"], "after_counterexample");
            assert!(row["mapped_vc"].is_null());
            assert_eq!(
                json["prefix"]["components"][ordinal][1]["status"],
                "unsubmitted"
            );
        }
    }
    let excluded = BoundPlan::bind(SOURCE, &reviewed, &origin, &[0, 0]).unwrap();
    let bytes = excluded
        .with_request(Query::Domain, |request| {
            serde_json::to_vec(&packet(
                request,
                &[Case {
                    index: 0,
                    evidence: Cycle(&[F(0), F(2)]),
                }],
            ))
            .unwrap()
        })
        .unwrap();
    let outside = export(&excluded, &pin, &bytes, &[]).unwrap();
    review(&outside, encoded(&outside).as_slice()).unwrap();
    assert!(review(&outside, encoded(&short).as_slice()).is_err());
    assert!(
        outside
            .occurrences
            .iter()
            .all(|row| row.unsubmitted_reason == Some("outside_domain") && row.mapped_vc.is_none())
    );
}

#[test]
fn aggregate_read_cap_precedes_replay() {
    let mut remaining = 3;
    assert_eq!(
        read(&b"abc"[..], &mut remaining).unwrap().as_slice(),
        b"abc"
    );
    assert!(read(&b"X"[..], &mut remaining).is_err());
}

fn encoded(report: &Export<'_>) -> List<u8> {
    let mut bytes = List::new();
    emit(report, &mut bytes).unwrap();
    bytes
}

// Serialize even the forgeries with the real encoder to isolate each
// semantic mutation from whitespace and object-field order.
fn compare_after_counterexample(
    sender: &BoundPlan<'_>,
    expected: &Export<'_>,
    shortened: &Export<'_>,
    domain: &[u8],
    packets: &[&[u8]],
) {
    use verum_proof::difference::Conclusion;
    let mut issued = export(sender, expected.int_plan_sha256, domain, packets).unwrap();
    let raw = encoded(&issued);
    review(expected, BufReader::with_capacity(1, raw.as_slice())).unwrap();
    assert!(review(expected, &raw.as_slice()[..raw.len() - 1]).is_err());
    assert!(
        review(
            expected,
            [raw.as_slice(), raw.as_slice()].concat().as_slice()
        )
        .is_err()
    );
    assert!(review(expected, encoded(shortened).as_slice()).is_err());
    assert!(review(shortened, raw.as_slice()).is_err());

    let reject =
        |report: &Export<'_>| assert!(review(expected, encoded(report).as_slice()).is_err());
    issued.prefix.components[2].1 = ComponentState::Replayed {
        violation: Conclusion::Unsat,
        packet_sha256: sha256(packets[0]).into(),
    };
    reject(&issued);
    issued.prefix.components[2].1 = ComponentState::Unsubmitted;
    issued.prefix.outcome = Outcome::NoViolationAtPoint;
    reject(&issued);
    issued.prefix.outcome = Outcome::Counterexample;
    issued.occurrences[2].unsubmitted_reason = Some("missing_packet");
    reject(&issued);
    issued.occurrences[2].unsubmitted_reason = Some("after_counterexample");
    issued.occurrences.as_mut_slice().swap(1, 2);
    reject(&issued);
}

#[test]
fn report_binding_rejects_changed_body_domain_or_order_at_same_point() {
    let original = build_integer(SOURCE, "cap").unwrap();
    let pin = sha256(format!("{}\n", serde_json::to_string(&original).unwrap()).as_bytes());
    let sender = BoundPlan::bind(SOURCE, &original, &original, &[1, 0]).unwrap();
    let q = Query::Violation {
        slot: 0,
        component: 1,
    };
    let proof = sender
        .with_request(q, |request| {
            serde_json::to_vec(&packet(
                request,
                &[Case {
                    index: 0,
                    evidence: Model(&[1, 0, 1]),
                }],
            ))
            .unwrap()
        })
        .unwrap();
    assert_eq!(
        sender.replay(q, &proof),
        Ok(verum_proof::difference::Conclusion::Sat)
    );
    for changed in [
        SOURCE.replace("{ ttl }", "{ 1 }"),
        SOURCE.replace("ttl > 0", "ttl >= 0"),
        SOURCE.replace(
            "result <= ttl && result <= remaining",
            "result <= remaining && result <= ttl",
        ),
    ] {
        assert!(approved(&changed, "cap", &pin).is_err());
        let other = build_integer(&changed, "cap").unwrap();
        assert_ne!(
            other.ensures[0].conjuncts[1].id,
            original.ensures[0].conjuncts[1].id
        );
        let receiver = BoundPlan::bind(&changed, &other, &other, &[1, 0]).unwrap();
        assert!(matches!(
            receiver.replay(q, &proof),
            Err(
                verum_source_proof::guard_intent::plan::difference::ReplayError::Packet(
                    verum_proof::difference_branch_load::Error::WrongInputOrEncoding
                )
            )
        ));
    }
}

#[path = "conjuncts.rs"]
mod conjuncts;
