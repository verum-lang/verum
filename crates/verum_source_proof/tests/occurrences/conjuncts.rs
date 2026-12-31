//! The emitter exposes only the occurrence boundaries already bound by
//! the source plan. Equal postfix programs need independent addresses.
use super::*;

const REPEATED: &str = concat!(
    "// Ω\r\n",
    "@verify(formal)\r\n",
    "fn cap(ttl: Int, remaining: Int) -> Int\r\n",
    "requires ttl > 0 && remaining >= 0\r\n",
    "ensures result <= ttl && (result <= ttl && (result <= ttl))\r\n",
    "ensures result <= ttl\r\n",
    "ensures (result <= ttl && result <= ttl) || result <= ttl\r\n",
    "{ ttl }",
);

#[test]
fn nested_leaves_are_positional_and_a_conjunction_inside_or_stays_whole() {
    let plan = build_integer(REPEATED, "cap").unwrap();
    let pin = sha256(format!("{}\n", serde_json::to_string(&plan).unwrap()).as_bytes());
    let approved = approved(REPEATED, "cap", &pin).unwrap();
    let sender = BoundPlan::bind(REPEATED, &plan, &plan, &[1, 0]).unwrap();
    let receiver = BoundPlan::bind(REPEATED, &approved, &plan, &[1, 0]).unwrap();

    let save = |query, proof| {
        sender
            .with_request(query, |r| {
                serde_json::to_vec(&packet(
                    r,
                    &[Case {
                        index: 0,
                        evidence: proof,
                    }],
                ))
                .unwrap()
            })
            .unwrap()
    };
    let domain = save(Query::Domain, Model(&[1, 0, 0]));
    let goal = |slot, component| Query::Violation { slot, component };
    // The first four leaves have identical logical denials. All can use
    // the same cycle, but the serialized requests cannot be exchanged.
    let raws =
        [goal(0, 0), goal(0, 1), goal(0, 2), goal(1, 0)].map(|q| save(q, Cycle(&[F(4), F(5)])));
    let packets = raws.each_ref().map(|p| p.as_slice());
    let expected = export(&receiver, &pin, &domain, &packets).unwrap();
    assert_eq!(expected.prefix.outcome, Outcome::Incomplete);
    assert_eq!(expected.ensures_count, 3);
    assert_eq!(expected.occurrences.len(), 5);
    let bounds = [
        (0, 0, 3, (109, 160), (109, 122)),
        (0, 1, 3, (109, 160), (127, 140)),
        (0, 2, 3, (109, 160), (144, 159)),
        (1, 0, 1, (170, 183), (170, 183)),
        (2, 0, 1, (193, 242), (193, 242)),
    ];
    for (ordinal, (slot, part, count, parent, leaf)) in bounds.into_iter().enumerate() {
        let row = &expected.occurrences[ordinal];
        assert_eq!(
            (
                row.ordinal,
                row.ensures_index,
                row.component_index,
                row.component_count
            ),
            (ordinal, slot, part, count)
        );
        assert_eq!(row.ensures_id, plan.ensures[slot].id.as_str());
        assert_eq!((row.ensures_span.start, row.ensures_span.end), parent);
        assert_eq!((row.component_span.start, row.component_span.end), leaf);
        assert_eq!(
            row.component_span.sha256,
            sha256(&REPEATED.as_bytes()[leaf.0 as usize..leaf.1 as usize])
        );
        assert!(
            expected.occurrences.as_slice()[..ordinal]
                .iter()
                .all(|p| p.component_id != row.component_id)
        );
        if ordinal < 4 {
            assert_eq!(
                plan.ensures[slot].conjuncts[part].formula.postfix,
                plan.ensures[0].conjuncts[0].formula.postfix
            );
            assert!(row.mapped_vc.is_some());
        }
    }
    assert!(expected.occurrences[4].mapped_vc.is_none());
    assert_eq!(
        receiver.with_request(goal(2, 0), |_| ()),
        Err(verum_source_proof::guard_intent::Error::Unsupported)
    );
    for pair in [(0, 1), (0, 3)] {
        let mut moved = packets;
        moved.swap(pair.0, pair.1);
        assert!(export(&receiver, &pin, &domain, &moved).is_err());
    }
    let mut candidate = export(&sender, &pin, &domain, &packets).unwrap();
    review(&expected, encoded(&candidate).as_slice()).unwrap();
    // Identical source bytes and SHA, different physical positions.
    let previous = candidate.occurrences[1].component_span;
    candidate.occurrences[1].component_span = candidate.occurrences[0].component_span;
    assert!(review(&expected, encoded(&candidate).as_slice()).is_err());
    candidate.occurrences[1].component_span = previous;
    candidate.occurrences[1].component_count = 2;
    assert!(review(&expected, encoded(&candidate).as_slice()).is_err());
    candidate.occurrences[1].component_count = 3;
    // A sender dropping both records for the unsupported final component
    // must still disagree with the full receiver-owned source inventory.
    assert!(candidate.occurrences.pop().is_some());
    assert!(candidate.prefix.components.pop().is_some());
    assert!(review(&expected, encoded(&candidate).as_slice()).is_err());
}
