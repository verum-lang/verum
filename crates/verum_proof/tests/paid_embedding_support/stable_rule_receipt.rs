use super::*;
use rule::receipt::Error as ReceiptError;
use serde_json::{Value, json};

#[test]
fn equal_copies_do_not_authorize_a_different_registered_choice() {
    with_stable_lesson(|entries, original, item, e| {
        // Two independently addressable slots have identical lesson bytes.
        // A change in the preapproved pair changes R and P, but not the copies.
        let pins = [equal::pin(entries[1].pair.pin().unwrap()); 2];
        let lessons = [entries[1]; 2];
        let g = goal(original);
        let replay = |pair| {
            let roster = stable::Registry {
                pair,
                ..registry(&pins)
            };
            let r = roster.pin().unwrap();
            let lp = approve(r, g);
            let pin = blake3::derive_key(rule::PROFILE, &lp);
            let token = rule::freeze(r, pin, roster, &lessons, g).unwrap();
            let evidence = proof_for(lp, g, e.joint);
            let ledger = r::Evidence { pin, ..e.ledger };
            token.verify_with_receipt(item, evidence, ledger).unwrap()
        };
        let first = replay(0);
        let bytes = first.as_bytes();
        assert_eq!(bytes.last(), Some(&b'\n'));
        let mut got: Value = serde_json::from_slice(bytes).unwrap();
        let checked = replay(0).confirm(bytes).unwrap();
        let hex = |x| blake3::Hash::from_bytes(x).to_hex().to_string();
        assert_eq!(got["rule_pin"], hex(checked.pin));
        assert_eq!(got["link_pin"], hex(checked.link.pin));
        assert_eq!(got["registry_pin"], hex(registry(&pins).pin().unwrap()));
        assert_eq!(got["outcome"], "checked_rule_copies");
        assert_eq!(got["embedding"], json!([0, 1, 4]));
        assert_eq!(
            got["copies"][1],
            json!({
                "window":3,"owner":"long","row":0,"event":[0,18],"program":"first",
                "slot":4,"mask_rank":3,"contact":7,"query":[17,20],"anchor":[15,18],
                "source":[0,1],"value":"b"
            })
        );
        let other = replay(1);
        let target: Value = serde_json::from_slice(other.as_bytes()).unwrap();
        assert_eq!(got["copies"], target["copies"]);
        assert_ne!(got["rule_pin"], target["rule_pin"]);
        assert_eq!(other.confirm(bytes), Err(ReceiptError::Mismatch));
        got["copies"][1]["row"] = json!(1);
        got.sort_all_objects();
        let mut moved = serde_json::to_vec(&got).unwrap();
        moved.push(b'\n');
        assert_eq!(replay(0).confirm(&moved), Err(ReceiptError::Mismatch));
        assert_eq!(
            replay(0).confirm(&bytes[..bytes.len() - 1]),
            Err(ReceiptError::Mismatch)
        );
        let mut extra = bytes.to_vec();
        extra.push(b'\n');
        assert_eq!(replay(0).confirm(&extra), Err(ReceiptError::Mismatch));
        extra.resize(rule::receipt::MAX_BYTES + 1, 0);
        assert_eq!(replay(0).confirm(&extra), Err(ReceiptError::Limit));

        // A valid registration cannot authorize an incomplete rule ledger.
        let roster = registry(&pins);
        let r = roster.pin().unwrap();
        let lp = approve(r, g);
        let pin = rule::pin(lp);
        let token = rule::freeze(r, pin, roster, &lessons, g).unwrap();
        let short = r::Evidence {
            pin,
            records: &e.ledger.records[..11],
            closed: true,
        };
        assert_eq!(
            token
                .verify_with_receipt(item, proof_for(lp, g, e.joint), short)
                .unwrap_err(),
            ReceiptError::Rule(rule::Error::Ledger(r::Failure::Missing(11)))
        );
    });
}

#[test]
fn two_identical_rows_never_issue_one_rule_receipt() {
    with_stable_lesson(|entries, original, item, e| {
        let pins = [equal::pin(entries[1].pair.pin().unwrap())];
        let roster = registry(&pins);
        let r = roster.pin().unwrap();
        let mut g = goal(original);
        let text = "B tags red red lid. B tags red red lid.";
        g.facts.sources[1].facts = text;
        let lp = approve(r, g);
        let pin = rule::pin(lp);
        let admit = || rule::freeze(r, pin, roster, &entries[1..], g).unwrap();
        let frozen = admit();
        // Equal text on both rows. Keep all query/mention pairs, ordered
        // by query position, then row and byte address.
        let c = |p, q, row, m| hit(1, p, q, row, m);
        let contacts = [
            ALL[0],
            ALL[1],
            ALL[2],
            c(1, s(4, 8), 1, s(22, 26)),
            ALL[3],
            ALL[4],
            c(2, s(9, 12), 1, s(27, 30)),
            c(2, s(9, 12), 1, s(31, 34)),
            ALL[5],
            ALL[6],
            c(3, s(13, 16), 1, s(27, 30)),
            c(3, s(13, 16), 1, s(31, 34)),
            ALL[7],
            c(4, s(17, 20), 1, s(35, 38)),
        ];
        let rows = [
            e.joint.rows[0],
            rows::Row {
                indices: &[2, 4, 9, 12],
                ..e.joint.rows[1]
            },
            rows::Row {
                side: 1,
                row: 1,
                event: s(20, 38),
                indices: &[3, 6, 11, 13],
            },
        ];
        let mut proof = proof_for(lp, g, e.joint);
        proof.joint.facts.contacts = &contacts;
        proof.joint.rows = &rows;
        let events = ledger(2, g.facts.sources[0].facts, item.plan.left.text, 0, "a")
            .chain(ledger(3, text, item.plan.right.text, 0, "b"))
            .collect::<Box<[_]>>();
        let log = r::Evidence {
            pin,
            records: &events,
            closed: true,
        };
        let refusal = |reason| ReceiptError::Rule(rule::Error::Link(reason));
        assert_eq!(
            frozen.verify_with_receipt(item, proof, log).unwrap_err(),
            refusal(Failure::AmbiguousPivot { mentions: [1, 2] })
        );
        proof.joint.rows = &rows[..2];
        assert_eq!(
            admit().verify_with_receipt(item, proof, log).unwrap_err(),
            refusal(Failure::Joint(rows::Error::Missing { side: 1, row: 1 }))
        );
    });
}
