//! A pre-ACK admission includes the entire original request. No callback is
//! needed here. All hashes in this test are produced from fresh bytes.
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use verum_proof::{
    paid_admission::{self as a, Failure::*, Inputs, Pins},
    paid_attempts, paid_domain, paid_provenance,
    paid_suffix::Span,
};

const CHECKERS: a::Checkers<'static> = a::Checkers {
    admission: "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
    domain: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
    provenance: "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
    attempts: "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee",
};

#[derive(Clone)]
struct Trial {
    request: Value,
    d: Value,
    p: Value,
    rules: Value,
    registry: Value,
    attempts: Value,
}
struct Bytes([Box<[u8]>; 6]);
impl Bytes {
    fn input(&self) -> Inputs<'_> {
        let [request, d, p, rules, registry, attempts] = &self.0;
        Inputs {
            request,
            d,
            p,
            rules,
            registry,
            attempts,
        }
    }
    fn pins(&self) -> Pins {
        let [request, d, p, rules, registry, attempts] = &self.0;
        Pins {
            request_sha256: Sha256::digest(request).into(),
            d_blake3: *blake3::hash(d).as_bytes(),
            p_blake3: *blake3::hash(p).as_bytes(),
            rules_blake3: *blake3::hash(rules).as_bytes(),
            registry_blake3: *blake3::hash(registry).as_bytes(),
            attempts_blake3: *blake3::hash(attempts).as_bytes(),
        }
    }
    fn freeze(&self) -> Result<a::Frozen, a::Failure> {
        a::freeze(CHECKERS, self.pins(), self.input())
    }
}
impl Trial {
    fn encode(&self) -> Bytes {
        Bytes(
            [
                &self.request,
                &self.d,
                &self.p,
                &self.rules,
                &self.registry,
                &self.attempts,
            ]
            .map(|v| serde_json::to_vec(v).unwrap().into_boxed_slice()),
        )
    }
    fn denied(&self, e: a::Failure) {
        assert_eq!(self.encode().freeze().unwrap_err(), e);
    }
}
fn trial() -> Trial {
    let fact = "Lo Lo Vi wrote.";
    let question = "Which wrote?";
    let expected = json!({"before":"Note. ","after":"."});
    let signal = r#"["lo"]"#;
    let domain_checker = "a".repeat(64);
    let provenance_checker = "b".repeat(64);
    let pin = "c".repeat(64);
    let q = fact.len() + 1;
    let request = json!({
       "history":[{"owner":"h","text":"Me wrote. Which wrote? Me."}],
       "target":{"owner":"target","text":"Bo Bo wrote.","question":question},
       "session":{"offers":[{"id":"probe","owner":"offer","cost":3,"available":true,
                             "text":fact,"question":question}],"budget":3,"journal":[]},
       "synthesize":true,
       "frames":[{"probe":"probe","owner":"offer","prefix":format!("{fact} {question}"),
                 "questionStart":q,"expected":expected,"tail":"exact"}],
    });
    // Two distinct physical target paths through one rule. Both cite
    // only the first Lo in the offer, even though both Lo are eligible.
    let ids = ["[0,0,0]", "[0,0,1]"];
    let support = ids.map(|id| json!({"id":id,"sites":[{"start":0,"end":2}]}));
    let predictions = ids.map(|id| json!({"id":id,"signal":signal}));
    let d = json!({
       "profile":paid_domain::PROFILE,"checker":domain_checker,
       "context":{"owner":"offer","probe":"probe","pin":pin,"fact":fact,"question":question,
                  "question_start":q,"synthesize":true},
       "prefix_end":fact.len(),"expected":expected,
       "copies":[{"address":{"start":0,"end":2},"signal":signal},
                 {"address":{"start":3,"end":5},"signal":signal},
                 {"address":{"start":6,"end":8},"signal":r#"["vi"]"#}],
       "predictions":predictions,"support":support,
    });
    let mut p = d.clone();
    p["profile"] = json!(paid_provenance::PROFILE);
    p["checker"] = json!(provenance_checker);
    let mut rules = p.clone();
    rules.as_object_mut().unwrap().remove("support");
    rules["programs"] = json!(ids.map(|id| json!({
       "id":id,"cue":r#"["?","which",1]"#,
       "rule_json":r#"{"pivot":0,"offset":0,"width":1,"via":null,"edge":0}"#,
    })));
    let published = ids.map(|world| json!({"world":world,"observation":signal,"decision":world}));
    let attempts = json!({"profile":paid_attempts::PROFILE,"checker":"e".repeat(64),
        "run":{"sender":"unit","instance":"g"},
        "attempts":[{"key":"one","cost":3,"context":d["context"]},
                    {"key":"two","cost":3,"context":d["context"]}]});
    let registry = json!({
        "profile":a::PROFILE,"domain_checker":domain_checker,"provenance_checker":provenance_checker,
        "status":"complete","checker":"f".repeat(64),"attempts_checker":attempts["checker"],
        "publication":{"session":"d".repeat(64),"pin":pin,"probe":"probe","cost":3,"predictions":published},
    });
    Trial {
        request,
        d,
        p,
        rules,
        registry,
        attempts,
    }
}

#[test]
fn declared_tail_is_bound_even_with_identical_forecasts_and_raw_reply() {
    let mut t = trial();
    let exact = t.encode();
    let admitted = exact.freeze().unwrap();
    let raw = "Note. Lo. ";
    assert_eq!(admitted.selected(), 0);
    assert!(admitted.keys().eq(["one", "two"]));
    assert!(
        admitted
            .targets()
            .eq([("[0,0,0]", "[0,0,0]"), ("[0,0,1]", "[0,0,1]")])
    );
    assert_eq!(admitted.slot(raw), Ok(None));
    assert_eq!(
        admitted.slot("Note. Lo."),
        Ok(Some(Span { start: 6, end: 8 }))
    );
    let approved = exact.pins();
    let independent = [
        approved.request_sha256,
        approved.d_blake3,
        approved.p_blake3,
        approved.rules_blake3,
        approved.registry_blake3,
        approved.attempts_blake3,
    ]
    .concat();
    assert_eq!(
        admitted.receipt(),
        blake3::derive_key(a::PROFILE, &independent)
    );
    t.request["frames"][0]["tail"] = json!("optional_ascii_space");
    let optional = t.encode();
    assert_eq!(exact.0[1..], optional.0[1..]);
    assert_eq!(
        a::freeze(CHECKERS, approved, optional.input()).unwrap_err(),
        RequestPin
    );
    let accepted = optional.freeze().unwrap();
    assert_ne!(admitted.receipt(), accepted.receipt());
    assert_eq!(accepted.slot(raw), Ok(Some(Span { start: 6, end: 8 })));
    for invalid in [
        "Note. Lo.  ",
        "Note. Lo.\t",
        "Note. Lo.\u{a0}",
        "Note. .",
        "note. Lo. ",
    ] {
        assert_eq!(accepted.slot(invalid), Ok(None));
    }
}

#[test]
fn identical_signal_does_not_authorize_a_different_physical_source() {
    let mut t = trial();
    let old = t.encode().pins();
    t.p["support"][0]["sites"][0] = json!({"start":3,"end":5});
    assert_eq!(
        a::freeze(CHECKERS, old, t.encode().input()).unwrap_err(),
        PriorPin
    );
    t.denied(DomainMismatch);
    // Even when BOTH domains have been re-approved, replay the external rule.
    t.d["support"] = t.p["support"].clone();
    t.denied(Origin(paid_provenance::Failure::Source(0)));
    let mut t = trial();
    t.registry["publication"]["predictions"]
        .as_array_mut()
        .unwrap()
        .pop();
    t.denied(Publication);
    let mut t = trial();
    t.registry["publication"]["predictions"]
        .as_array_mut()
        .unwrap()
        .reverse();
    t.denied(Target(0));
    let mut t = trial();
    let first = t.encode().freeze().unwrap();
    t.registry["publication"]["predictions"][1]["decision"] = json!("another-target");
    let second = t.encode().freeze().unwrap();
    assert_ne!(first.receipt(), second.receipt());
}

#[test]
fn exhaustion_incomplete_registration_or_cost_mismatch_cannot_admit() {
    let mut t = trial();
    t.registry["status"] = json!("exhausted");
    t.denied(Exhausted);
    t.registry["status"] = json!("budget");
    t.denied(Exhausted);
    t.registry["status"] = json!("open");
    t.denied(Open);
    let mut t = trial();
    t.attempts["attempts"][1]["key"] = json!("one");
    t.denied(Inventory(paid_attempts::Failure::DuplicateKey(1)));
    let mut t = trial();
    t.attempts["attempts"][1]["cost"] = json!(2);
    t.denied(Attempt(1));
    let mut t = trial();
    t.registry["publication"]["cost"] = json!(2);
    t.denied(Price);
    let mut t = trial();
    t.request["session"]["budget"] = json!(2);
    t.denied(Price);
    let mut t = trial();
    t.request["frames"][0]["prefix"] = json!("Lo Lo Vi wrote.  Which wrote?");
    t.denied(Context);
    let mut t = trial();
    t.request["frames"][0]["expected"]["before"] = json!("Now. ");
    t.denied(Frame);
    let mut t = trial();
    t.request["frames"][0]["tail"] = json!("optional_space");
    t.denied(Unsupported);
    let mut t = trial();
    t.request["session"]["journal"] = json!([null]);
    t.denied(Malformed);
}

#[test]
fn entire_source_and_each_external_identity_are_required_before_admission() {
    let t = trial();
    let approved = t.encode().pins();
    for (i, error) in [
        RequestPin,
        DomainPin,
        PriorPin,
        RulesPin,
        RegistryPin,
        AttemptsPin,
    ]
    .into_iter()
    .enumerate()
    {
        let mut b = t.encode();
        b.0[i] = b.0[i].iter().copied().chain([b' ']).collect();
        assert_eq!(a::freeze(CHECKERS, approved, b.input()).unwrap_err(), error);
        assert_ne!(
            b.freeze().unwrap().receipt(),
            t.encode().freeze().unwrap().receipt()
        );
    }
    let mut t = trial();
    t.rules["checker"] = json!("e".repeat(64));
    t.denied(Checker);
    let mut t = trial();
    t.request["frames"][0]["surplus"] = json!(true);
    t.denied(Malformed);
    let mut bytes = trial().encode();
    let text = std::str::from_utf8(&bytes.0[0]).unwrap();
    let duplicate = text.replace(r#""tail":"exact""#, r#""tail":"exact","tail":"exact""#);
    assert_ne!(text, duplicate);
    bytes.0[0] = duplicate.into_bytes().into_boxed_slice();
    assert_eq!(bytes.freeze().unwrap_err(), Malformed);
}

#[test]
fn unchanged_registered_attempts_format_can_only_name_the_admitted_context() {
    let mut t = trial();
    let before = t.encode().freeze().unwrap().receipt();
    t.attempts["attempts"][1]["context"]["fact"] = json!("Lo Lo Vi wrote!");
    t.denied(Attempt(1));
    let mut t = trial();
    t.attempts["run"]["instance"] = json!("replacement");
    assert_ne!(before, t.encode().freeze().unwrap().receipt());
    t.attempts["attempts"][0]["probe"] = json!("probe");
    t.denied(Malformed);
}
