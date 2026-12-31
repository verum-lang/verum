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
fn interleaved_delivery_is_bound_to_upstream_identity_until_close() {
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
    let frozen = x::freeze(prior).unwrap();
    for (i, key) in frozen.keys().iter().enumerate() {
        let slot = format!(
            r#"["{root}",{i},{{"id":"cmd{i}","attempt":"try{i}","ticket":"debit{i}","initial":[0,0]}}]"#
        );
        assert_eq!(*key, sha(slot.as_bytes()));
    }
    let keys = [frozen.keys()[0].as_ref(), frozen.keys()[1].as_ref()];
    let bytes = [[90u8, 0], [0, 90]];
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
            span: [i, i + 1],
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
        let audit = pin((key, "execution", submitted[i].execution));
        let message = pin((key, "reply", "same"));
        let effect = pin((key, "raw", submitted[i].tap));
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
    let log = all([
        ev(0, Ack),
        ev(1, Ack),
        ev(0, Charged),
        ev(1, Charged),
        ev(0, Start),
        ev(0, Done),
        ev(0, Tap),
        ev(1, Start),
        ev(1, Done),
        ev(1, Tap),
        ev(1, Delivery),
        ev(0, Delivery),
        ev(0, Report),
        ev(0, Commit),
        ev(1, Report),
        ev(1, Commit),
    ]);
    let verify = |e: &[Event<'_>]| {
        let closed = pin((&root, "closed", e));
        frozen.check(&receipts, &submitted, e, Some(&closed))
    };
    assert_eq!(
        verify(&log),
        Ok(x::Checked {
            executions: 2,
            deliveries: 2,
            events: 16
        })
    );
    let mut ordered = log.clone();
    ordered.swap(10, 11);
    assert!(verify(&all(ordered.iter().copied())).is_ok());
    let close = pin((&root, "closed", &log));
    assert_eq!(frozen.check(&receipts, &submitted, &log, None), Err(Open));
    assert_eq!(
        frozen.check(&receipts, &submitted, &log[..15], Some(&close)),
        Err(CloseMismatch)
    );
    assert_eq!(verify(&log[..15]), Err(Incomplete));

    // Same bundle and amounts, freshly retained logs. Every control below
    // crosses the digest guard and must be checked by the state machine.
    let mut cross = log.clone();
    cross[10].destination = Some(keys[0]);
    cross[11].destination = Some(keys[1]);
    assert_eq!(verify(&cross), Err(WrongDelivery(10)));
    let mut unbound = log.clone();
    unbound[10].destination = None;
    assert_eq!(verify(&unbound), Err(DeliveryUnfixed(10)));
    let mut missing_exec = log.clone();
    missing_exec[10].exec = None;
    assert_eq!(verify(&missing_exec), Err(DeliveryUnfixed(10)));
    let absent = all(log[..11].iter().copied().chain(log[12..].iter().copied()));
    assert_eq!(verify(&absent), Err(DeliveryUnfixed(11)));
    let mut delayed = log.clone();
    delayed.swap(11, 12);
    assert_eq!(
        verify(&all(delayed.iter().copied())),
        Err(DeliveryUnfixed(11))
    );
    let redelivery = all(log.iter().copied().chain([ev(1, Delivery)]));
    assert_eq!(
        verify(&redelivery),
        Ok(x::Checked {
            executions: 2,
            deliveries: 3,
            events: 17
        })
    );
    let mut wrong = redelivery.clone();
    wrong[16].exec = Some("source-0");
    assert_eq!(verify(&wrong), Err(WrongDelivery(16)));
    wrong[16] = Event {
        sequence: 16,
        value: receipts[0].effect,
        ..ev(1, Delivery)
    };
    assert_eq!(verify(&wrong), Err(WrongDelivery(16)));

    let extra = Event {
        exec: Some("source-2"),
        ..ev(0, Start)
    };
    let first = all(log[..10]
        .iter()
        .copied()
        .chain([extra])
        .chain(log[10..].iter().copied()));
    assert_eq!(verify(&first), Err(DuplicateExecution(10)));
    let late = all(log.iter().copied().chain([extra]));
    assert_eq!(verify(&late), Err(DuplicateExecution(16)));
    let mut duplicate_id = log.clone();
    duplicate_id[7].exec = Some("source-0");
    assert_eq!(verify(&duplicate_id), Err(ExecutionId(7)));
    let mut same = log.clone();
    same[5].value = receipts[1].audit;
    assert_eq!(verify(&same), Err(Origin(5)));
    let mut reversed = log.clone();
    reversed.swap(5, 6);
    assert_eq!(verify(&all(reversed.iter().copied())), Err(Order(5)));
    let mut altered = submitted;
    altered[0].tap.bytes = &bytes[1];
    assert_eq!(
        frozen.check(&receipts, &altered, &log, Some(&close)),
        Err(SubmittedMismatch(0))
    );
    let mut paid = receipts;
    paid[0].charged = 2;
    assert_eq!(
        frozen.check(&paid, &submitted, &log, Some(&close)),
        Err(ReceiptMismatch(0))
    );
    let mut reservation = slots;
    reservation[1].ticket = slots[0].ticket;
    assert_eq!(
        x::freeze(x::Prior {
            slots: &reservation,
            ..prior
        })
        .err(),
        Some(InvalidPrior)
    );
}

#[path = "paid_exposure/redelivery.rs"]
mod redelivery;
