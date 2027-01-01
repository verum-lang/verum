//! Use the unmodified example decoders in the test host only.
use super::*;
use credit_wire::Reject;
use stable_rule_wire::with_ledger;
use std::io::{self, Read};

#[allow(dead_code)]
#[path = "../../examples/credit_wire/mod.rs"]
mod credit_wire;
#[allow(dead_code)]
#[path = "../../examples/renaming_wire/mod.rs"]
mod renaming_wire;
#[path = "../../examples/stable_rule_wire/mod.rs"]
mod stable_rule_wire;
#[allow(dead_code)]
#[path = "../../examples/graph_replay/wire.rs"]
mod wire;

const RECORDS: &str = include_str!("stable_rule_records.json");

fn packet(pin: [u8; 32], records: &str) -> Box<str> {
    let p = blake3::Hash::from_bytes(pin).to_hex();
    let profile = rule::PROFILE;
    format!(r#"{{"profile":"{profile}","rule_pin":"{p}","closed":true,"records":{records}}}"#)
        .into()
}

#[test]
fn a_new_capture_pin_cannot_relocate_a_repeated_word_or_drop_the_last_copy() {
    with_stable_lesson(|entries, original, item, e| {
        let pins = [equal::pin(entries[1].pair.pin().unwrap())];
        let roster = registry(&pins);
        let registered = roster.pin().unwrap();
        let g = goal(original);
        let link = approve(registered, g);
        let p = rule::pin(link);
        let replay = |records: &str| {
            let frozen = rule::freeze(registered, p, roster, &entries[1..], g).unwrap();
            let proof = proof_for(link, g, e.joint);
            let raw = packet(p, records);
            let capture = blake3::hash(raw.as_bytes()).into();
            with_ledger(raw.as_bytes(), p, capture, |ledger| {
                let checked = frozen.verify(item, proof, ledger)?;
                assert_eq!(checked.copies, [e.ledger.records[3], e.ledger.records[11]]);
                Ok::<_, rule::Error>(())
            })
            .unwrap()
        };
        replay(RECORDS).unwrap();
        let moved = RECORDS.replacen(
            r#""slot":3,"query":{"start":13,"end":16}"#,
            r#""slot":3,"query":{"start":9,"end":12}"#,
            1,
        );
        assert_eq!(
            replay(&moved),
            Err(rule::Error::Ledger(r::Failure::Mismatch(8)))
        );
        let (head, _) = RECORDS.rsplit_once(",\n").unwrap();
        assert_eq!(
            replay(&format!("{head}]")),
            Err(rule::Error::Ledger(r::Failure::Missing(11)))
        );
    });
}

struct Pending;
impl Read for Pending {
    fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
        Err(io::ErrorKind::WouldBlock.into())
    }
}

#[test]
fn exact_capture_eof_and_both_limits_are_independent() {
    let p = [0x53; 32];
    let raw = packet(p, RECORDS);
    let pin = blake3::hash(raw.as_bytes()).into();
    let parse =
        |bytes: &[u8]| with_ledger(bytes, p, blake3::hash(bytes).into(), |e| e.records.len());
    fn refuse(_: r::Evidence<'_>) {
        panic!("unexpected ledger")
    }
    assert!(matches!(
        with_ledger(raw.as_bytes().chain(Pending), p, pin, refuse),
        Err(Reject::Io)
    ));
    assert!(matches!(
        with_ledger(raw.as_bytes(), [0; 32], pin, refuse),
        Err(Reject::ApprovalMismatch)
    ));
    assert!(matches!(
        with_ledger(format!("{raw} ").as_bytes(), p, pin, refuse),
        Err(Reject::ApprovalMismatch)
    ));
    assert!(matches!(
        parse(raw.replace(rule::PROFILE, stable::PROFILE).as_bytes()),
        Err(Reject::ProfileMismatch)
    ));
    assert!(matches!(
        parse(raw.replace("true", "false").as_bytes()),
        Err(Reject::Incomplete)
    ));
    for bad in [
        raw.replace(r#""window":2"#, r#""window":2,"window":2"#),
        raw.replace(r#""closed":true"#, r#""closed":true,"extra":0"#),
        format!("{raw}{{}}"),
    ] {
        assert!(matches!(parse(bad.as_bytes()), Err(Reject::Malformed)));
    }
    let row = RECORDS.lines().nth(1).unwrap();
    for n in [4096, 4097] {
        let records = format!("[{}]", row.repeat(n).trim_end_matches(','));
        let result = parse(packet(p, &records).as_bytes());
        if n == 4096 {
            assert_eq!(result.unwrap(), n);
        } else {
            assert!(matches!(result, Err(Reject::ResourceExhausted)));
        }
    }
    let mut frame = raw.as_bytes().to_vec();
    frame.resize(verum_proof::admission::MAX_BYTES, b' ');
    assert_eq!(parse(&frame).unwrap(), 12);
    frame.push(b' ');
    assert!(matches!(parse(&frame), Err(Reject::ResourceExhausted)));
}

#[test]
fn release_only_after_two_complete_streams_for_the_same_choice() {
    use rule::receipt::{Error as ReceiptError, MAX_BYTES};
    use stable_rule_wire::{PairError, Replay};

    fn refuse(_: rule::Checked<'_>) {
        panic!("released an unconfirmed replay")
    }
    with_stable_lesson(|entries, original, item, e| {
        // Equal copies and identical programs at distinct registry positions.
        let pins = [equal::pin(entries[1].pair.pin().unwrap()); 2];
        let lessons = [entries[1]; 2];
        let g = goal(original);
        let begin = |pair| {
            let roster = stable::Registry {
                pair,
                ..registry(&pins)
            };
            let r = roster.pin().unwrap();
            let link = approve(r, g);
            let approved = rule::pin(link);
            Replay {
                frozen: rule::freeze(r, approved, roster, &lessons, g).unwrap(),
                approved,
                item,
                proof: proof_for(link, g, e.joint),
            }
        };
        // Producer uses its typed ledger. Receiver independently decodes
        // the external capture and never deserializes an asserted result.
        let sender = begin(0);
        let p = sender.approved;
        let expected = sender
            .frozen
            .verify_with_receipt(item, sender.proof, r::Evidence { pin: p, ..e.ledger })
            .unwrap();
        let bytes = expected.as_bytes();
        let raw = packet(p, RECORDS);
        let input = raw.as_bytes();
        let file = blake3::hash(input).into();
        let checked = begin(0)
            .confirm(input, file, bytes, |c| {
                assert_eq!(c.copies, [e.ledger.records[3], e.ledger.records[11]]);
                c.pin
            })
            .unwrap();
        assert_eq!(checked, p);

        let open = raw.replace(r#""closed":true"#, r#""closed":false"#);
        let fresh = blake3::hash(open.as_bytes()).into();
        assert!(matches!(
            begin(0).confirm(open.as_bytes(), fresh, Pending, refuse),
            Err(PairError::Ledger(Reject::Incomplete))
        ));
        assert!(matches!(
            begin(0).confirm(input.chain(Pending), file, bytes, refuse),
            Err(PairError::Ledger(Reject::Io))
        ));
        assert!(matches!(
            begin(0).confirm(input, file, bytes.chain(Pending), refuse),
            Err(PairError::ReceiptIo)
        ));
        let extra = [bytes, b"\n"].concat();
        for damaged in [&bytes[..bytes.len() - 1], &extra[..]] {
            assert!(matches!(
                begin(0).confirm(input, file, damaged, refuse),
                Err(PairError::Receipt(ReceiptError::Mismatch))
            ));
        }
        assert!(matches!(
            begin(0).confirm(
                input,
                file,
                io::repeat(b' ').take(MAX_BYTES as u64 + 1).chain(Pending),
                refuse
            ),
            Err(PairError::Receipt(ReceiptError::Limit))
        ));

        // A fresh byte digest alone cannot authorize a partial ledger.
        let partial = packet(p, &format!("{}]", RECORDS.rsplit_once(",\n").unwrap().0));
        let short = partial.as_bytes();
        assert!(matches!(
            begin(0).confirm(short, blake3::hash(short).into(), Pending, refuse),
            Err(PairError::Receipt(ReceiptError::Rule(rule::Error::Ledger(
                r::Failure::Missing(11)
            ))))
        ));

        let other = begin(1);
        assert_ne!(other.approved, p);
        let changed = packet(other.approved, RECORDS);
        let digest = blake3::hash(changed.as_bytes()).into();
        assert!(matches!(
            begin(0).confirm(changed.as_bytes(), digest, Pending, refuse),
            Err(PairError::Ledger(Reject::ApprovalMismatch))
        ));
        // Even the second valid goal and its newly approved capture
        // cannot reuse the first receipt.
        assert!(matches!(
            other.confirm(changed.as_bytes(), digest, bytes, refuse),
            Err(PairError::Receipt(ReceiptError::Mismatch))
        ));
    });
}
