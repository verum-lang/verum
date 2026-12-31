//! Separate acceptance controls for the closed source log. Neither the
//! submitted ledger nor the observation hashes identify a delivery.
use serde::Serialize;
use sha2::{Digest, Sha256};
use verum_proof::paid_exposure as x;
use x::{Event, Failure::*, Kind::*};

fn sha(bytes: &[u8]) -> Box<str> {
    let hash = Sha256::digest(bytes);
    hash.iter()
        .flat_map(|b| {
            [
                char::from_digit(u32::from(b >> 4), 16).unwrap(),
                char::from_digit(u32::from(b & 15), 16).unwrap(),
            ]
        })
        .collect()
}
fn pin(t: impl Serialize) -> Box<str> {
    sha(&serde_json::to_vec(&t).unwrap())
}
fn all<'a>(events: impl IntoIterator<Item = Event<'a>>) -> Box<[Event<'a>]> {
    events
        .into_iter()
        .enumerate()
        .map(|(sequence, e)| Event { sequence, ..e })
        .collect()
}

#[test]
fn one_source_cannot_replace_a_second_execution_at_another_destination() {
    const OP: &str = r#"["P4","setUint8",0,90]"#;
    const SENSOR: &str = "buffer-view";
    let root = pin("independent-opaque-plan");
    let slots = [
        x::Slot {
            id: "cmd0",
            attempt: "try0",
            ticket: "debit0",
            initial: &[0, 0],
        },
        x::Slot {
            id: "cmd1",
            attempt: "try1",
            ticket: "debit1",
            initial: &[0, 0],
        },
    ];
    let prior = x::Prior {
        root: &root,
        slots: &slots,
        cost: 3,
        sensor: SENSOR,
        operation: OP,
    };
    let frozen = x::freeze_redelivery(prior).unwrap();
    for (i, key) in frozen.keys().iter().enumerate() {
        let slot = format!(
            r#"["{root}",{i},{{"id":"cmd{i}","attempt":"try{i}","ticket":"debit{i}","initial":[0,0]}}]"#
        );
        assert_eq!(*key, sha(slot.as_bytes()));
    }
    let keys = [frozen.keys()[0].as_ref(), frozen.keys()[1].as_ref()];
    let bytes = [[90u8, 0], [90, 0]];
    let before = pin([0, 0]);
    let after = bytes.map(pin);
    let submitted = std::array::from_fn::<_, 2, _>(|i| x::Submitted {
        key: keys[i],
        tap: x::Tap {
            key: keys[i],
            kind: "observed",
            sensor: SENSOR,
            bytes: &bytes[i],
        },
        execution: x::Execution {
            key: keys[i],
            stage: "executed",
            span: [0, 1],
            operation: OP,
            before: &before,
            after: &after[i],
        },
    });
    let observed = pin(("unchanged", "P4", " 0."));
    let values = [observed.as_ref()];
    let source = pin("unchanged origin");
    let hashes = std::array::from_fn::<_, 2, _>(|i| {
        let key = keys[i];
        let publication = pin((key, "publish", "same"));
        let offered = pin((key, "read", "same"));
        let account = pin((key, "debit", (slots[i].ticket, 3)));
        let quoted = serde_json::to_string(OP).unwrap();
        let current = &after[i];
        let op = format!(
            r#"["{key}","execution",{{"key":"{key}","operation":{quoted},"stage":"executed","span":[0,1],"before":"{before}","after":"{current}"}}]"#
        );
        let audit = sha(op.as_bytes());
        let message = pin((key, "reply", "same"));
        let tap = format!(
            r#"["{key}","raw",{{"key":"{key}","sensor":"{SENSOR}","kind":"observed","bytes":[90,0]}}]"#
        );
        let effect = sha(tap.as_bytes());
        let commit = pin((
            key,
            "committed",
            (
                &publication,
                &offered,
                &account,
                &audit,
                &message,
                &effect,
                values,
                &source,
            ),
        ));
        [
            publication,
            offered,
            account,
            audit,
            message,
            effect,
            commit,
        ]
    });
    let receipts = std::array::from_fn::<_, 2, _>(|i| x::Receipt {
        key: keys[i],
        ticket: slots[i].ticket,
        charged: 3,
        publication: &hashes[i][0],
        offered: &hashes[i][1],
        account: &hashes[i][2],
        audit: &hashes[i][3],
        message: &hashes[i][4],
        effect: &hashes[i][5],
        commit: &hashes[i][6],
        observed: &values,
        source_pin: &source,
    });
    let ev = |i: usize, kind| {
        let a = receipts[i];
        Event {
            sequence: 0,
            key: keys[i],
            kind,
            exec: (!matches!(kind, Ack | Charged)).then_some(["source-0", "source-1"][i]),
            value: match kind {
                Ack => a.publication,
                Charged => a.account,
                Start => OP,
                Done => a.audit,
                Tap | Delivery => a.effect,
                Report => a.message,
                Commit => a.commit,
            },
            destination: (kind == Delivery).then_some(keys[i]),
        }
    };

    let two = all([
        ev(0, Ack),
        ev(0, Charged),
        ev(0, Start),
        ev(0, Done),
        ev(0, Tap),
        ev(0, Delivery),
        ev(0, Report),
        ev(0, Commit),
        ev(1, Ack),
        ev(1, Charged),
        ev(1, Start),
        ev(1, Done),
        ev(1, Tap),
        ev(1, Delivery),
        ev(1, Report),
        ev(1, Commit),
    ]);
    let one = all(two[..10].iter().copied().chain([
        Event {
            destination: Some(keys[1]),
            ..ev(0, Delivery)
        },
        Event {
            exec: Some("source-0"),
            ..ev(1, Report)
        },
        Event {
            exec: Some("source-0"),
            ..ev(1, Commit)
        },
    ]));
    let review = |events: &[Event<'_>]| {
        let closed = pin((&root, "closed", events));
        frozen.check(&receipts, &submitted, events, Some(&closed))
    };
    assert_eq!(
        review(&two),
        Ok(x::Checked {
            executions: 2,
            deliveries: 2,
            events: 16
        })
    );
    assert_eq!(review(&one), Err(WrongDelivery(10)));
    for events in [&two, &one] {
        assert_eq!(frozen.check(&receipts, &submitted, events, None), Err(Open));
    }
    let repeated = all(two[..10]
        .iter()
        .copied()
        .chain([ev(0, Delivery)])
        .chain(two[10..].iter().copied()));
    assert_eq!(
        review(&repeated),
        Ok(x::Checked {
            executions: 2,
            deliveries: 3,
            events: 17
        })
    );
    let mut altered = two.clone();
    altered[10].exec = Some("source-0");
    assert_eq!(review(&altered), Err(ExecutionId(10)));
    let mut altered = two.clone();
    altered[15].exec = Some("source-0");
    assert_eq!(review(&altered), Err(WrongExecution(15)));
    // Receipt order belongs to the selected codec. Do not retry another
    // layout just because it could yield the same semantic fields.
    let old = x::freeze(prior).unwrap();
    let closed = pin((&root, "closed", &two));
    assert_eq!(
        old.check(&receipts, &submitted, &two, Some(&closed)),
        Err(SubmittedMismatch(0))
    );
}
