//! The first offer selects worlds 0,2,3. Equal readings and decisions in the
//! last two rows do not identify either a physical copy or an original program.
use serde_json::json;
use verum_proof::{
    paid_admission as admission, paid_attempts,
    paid_chain::{self as chain, Entry, Forecast, Plan, Probe, Published, World},
    paid_continuation::{Failure, Frozen, Prefix, freeze},
    paid_domain,
    paid_provenance::{self as provenance, Program},
};

const CHECKERS: admission::Checkers<'static> = admission::Checkers {
    admission: "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
    domain: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
    provenance: "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
    attempts: "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee",
};
const SESSION: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
const IDS: [&str; 4] = ["[0,0,0]", "[0,1,0]", "[0,2,0]", "[0,3,0]"];
const D: &str = r#"["d"]"#;
const E: &str = r#"["e"]"#;
const T: &str = r#"["t"]"#;
const R: &str = r#"["r"]"#;
const CUE: &str = r#"["?","which",1]"#;
const LAST: &str = r#"{"pivot":0,"offset":-1,"width":1,"via":null}"#;
const EDGE_ONE: &str = r#"{"pivot":0,"offset":0,"width":1,"via":null,"edge":1}"#;
const EDGE_ZERO: &str = r#"{"pivot":0,"offset":0,"width":1,"via":null,"edge":0}"#;
const THIRD: &str = r#"{"pivot":0,"offset":-3,"width":1,"via":null}"#;

// External SHA-256 vectors. Before the first offer the two worst cells each
// contain two decisions, so the cheaper offer wins. After D the worst is one.
// The commitment is JSON.stringify([JSON.stringify([plan,choice]),receipts]).
const FIRST: &str = "26e76eb06438ec89f8ab398016a216d42dca01e5cec0a2842370fe9041212004";
const OBSERVED: &str = "96e8d7441fb5d91d54e27706a7f8cc2535d56c057ff15d74bcde81a3ac907d4e";
const SECOND: &str = "f000a7ae115c3914c544f4bf399912d5007f02cedaf38c4e745f7c63deb96496";
const LOWER_OBSERVED: &str = "6ed5e4a582eaee632fa953c4d61713aa374e17ee5ffd89228f289404aaa5a663";
const LOWER_SECOND: &str = "4afc6f826c62e62bb768423d3ce7eac5ff6a534ebd595d667aa76370166e4d0f";

fn measured<'a>(reply: &'a str, observed: &'a str, survivors: &'a [usize]) -> Entry<'a> {
    Entry::Measured {
        reply,
        observed,
        signal: D,
        survivors,
    }
}

fn prefix() -> Prefix<'static> {
    Prefix {
        plan: Plan {
            session: SESSION,
            budget: 3,
            probes: &[
                Probe {
                    id: "a",
                    cost: 1,
                    available: Some(true),
                },
                Probe {
                    id: "b",
                    cost: 2,
                    available: Some(true),
                },
            ],
            worlds: &[
                World {
                    id: IDS[0],
                    decision: "C",
                    predictions: &[Some(D), Some(T)],
                },
                World {
                    id: IDS[1],
                    decision: "B",
                    predictions: &[Some(E), Some(R)],
                },
                World {
                    id: IDS[2],
                    decision: "A",
                    predictions: &[Some(D), Some(R)],
                },
                World {
                    id: IDS[3],
                    decision: "A",
                    predictions: &[Some(D), Some(R)],
                },
            ],
        },
        programs: &[
            Program {
                id: IDS[0],
                cue: CUE,
                rule_json: LAST,
            },
            Program {
                id: IDS[1],
                cue: CUE,
                rule_json: EDGE_ONE,
            },
            Program {
                id: IDS[2],
                cue: CUE,
                rule_json: EDGE_ZERO,
            },
            Program {
                id: IDS[3],
                cue: CUE,
                rule_json: THIRD,
            },
        ],
        first: Forecast {
            session: SESSION,
            pin: FIRST,
            probe: "a",
            cost: 1,
            predictions: &[
                Published {
                    world: IDS[0],
                    decision: "C",
                    observation: D,
                },
                Published {
                    world: IDS[1],
                    decision: "B",
                    observation: E,
                },
                Published {
                    world: IDS[2],
                    decision: "A",
                    observation: D,
                },
                Published {
                    world: IDS[3],
                    decision: "A",
                    observation: D,
                },
            ],
        },
        entry: measured("Note. D.", OBSERVED, &[0, 2, 3]),
    }
}

#[derive(Clone, Copy)]
struct Row {
    world: &'static str,
    decision: &'static str,
    signal: &'static str,
    start: usize,
    rule: &'static str,
}
const LIVE: [Row; 3] = [
    Row {
        world: IDS[0],
        decision: "C",
        signal: T,
        start: 4,
        rule: LAST,
    },
    Row {
        world: IDS[2],
        decision: "A",
        signal: R,
        start: 0,
        rule: EDGE_ZERO,
    },
    Row {
        world: IDS[3],
        decision: "A",
        signal: R,
        start: 0,
        rule: THIRD,
    },
];

fn second<const N: usize>(first: Prefix<'_>, pin: &str, rows: [Row; N]) -> Result<Frozen, Failure> {
    let a = "D E D D D fit here.";
    let b = "R R T fit here.";
    let question = "Which fit?";
    let expected = json!({"before":"Note. ","after":"."});
    let offers = [("a", a, 1), ("b", b, 2)];
    let request = json!({
        "history":[], "target":{"owner":"target","text":"A B C fit here.","question":question},
        "session":{"budget":3,"journal":[],"offers":offers.map(|(id,text,cost)| json!({
            "id":id,"owner":id,"text":text,"question":question,"cost":cost,"available":true
        }))},
        "synthesize":true, "frames":offers.map(|(id,text,_)| json!({
            "probe":id,"owner":id,"prefix":format!("{text} {question}"),
            "questionStart":text.len()+1,"expected":expected,"tail":"exact"
        }))
    });
    let context = json!({"owner":"b","probe":"b","pin":pin,"fact":b,"question":question,
                         "question_start":b.len()+1,"synthesize":true});
    // "fit" is in the question and excluded. "here" remains measurable.
    let copies = [(0, 1, R), (2, 3, R), (4, 5, T), (10, 14, r#"["here"]"#)];
    let support = rows.map(|r| json!({"id":r.world,"sites":[{"start":r.start,"end":r.start+1}]}));
    let predictions = rows.map(|r| json!({"id":r.world,"signal":r.signal}));
    let mut rules = json!({
        "profile":provenance::PROFILE,"checker":CHECKERS.provenance,"context":context,
        "prefix_end":b.len(),"expected":expected,"predictions":predictions.as_slice(),
        "copies":copies.map(|(start,end,signal)| json!({
            "address":{"start":start,"end":end},"signal":signal
        }))
    });
    let mut p = rules.clone();
    p["support"] = json!(support.as_slice());
    let mut d = p.clone();
    d["profile"] = json!(paid_domain::PROFILE);
    d["checker"] = json!(CHECKERS.domain);
    let programs = rows.map(|r| json!({"id":r.world,"cue":CUE,"rule_json":r.rule}));
    rules["programs"] = json!(programs.as_slice());
    let published =
        rows.map(|r| json!({"world":r.world,"decision":r.decision,"observation":r.signal}));
    let registry = json!({
        "profile":admission::PROFILE,"checker":CHECKERS.admission,"status":"complete",
        "domain_checker":CHECKERS.domain,"provenance_checker":CHECKERS.provenance,
        "attempts_checker":CHECKERS.attempts,"publication":{
            "session":SESSION,"probe":"b","pin":pin,"cost":2,"predictions":published.as_slice()
        }
    });
    let attempts = json!({
        "profile":paid_attempts::PROFILE,"checker":CHECKERS.attempts,
        "run":{"sender":"reader","instance":"unit"},
        "attempts":[{"key":"next","cost":2,"context":context}]
    });
    let [request, d, p, rules, registry, attempts] =
        [request, d, p, rules, registry, attempts].map(|v| serde_json::to_vec(&v).unwrap());
    let input = admission::Inputs {
        request: &request,
        d: &d,
        p: &p,
        rules: &rules,
        registry: &registry,
        attempts: &attempts,
    };
    // Each mutation has fresh, consistent second-stage pins. The original
    // plan, programs and first record remain an independent authority.
    freeze(first, CHECKERS, admission::pins(input).unwrap(), input)
}

#[test]
fn live_rows_keep_original_ids_and_only_the_first_cost_is_debited() {
    let frozen = second(prefix(), SECOND, LIVE).unwrap();
    assert_eq!(&*frozen.original, &[0, 2, 3]);
    assert_eq!(frozen.remaining, 2);
    assert_eq!(frozen.admission.publication(), (SECOND, "b"));
    assert_eq!(frozen.admission.selected(), 1);
    assert!(
        frozen
            .admission
            .targets()
            .eq([(IDS[0], "C"), (IDS[2], "A"), (IDS[3], "A")])
    );
    assert!(frozen.admission.keys().eq(["next"]));
}

#[test]
fn equal_signal_does_not_substitute_a_second_address_or_a_new_rule() {
    let mut rows = LIVE;
    rows[1].start = 2;
    assert_eq!(
        second(prefix(), SECOND, rows).unwrap_err(),
        Failure::Admission(admission::Failure::Origin(provenance::Failure::Source(1)))
    );
    // Both direct rules now genuinely reach [2,3). Their local provenance
    // succeeds but neither is the approved program for original world 2.
    for rule in [EDGE_ONE, r#"{"pivot":0,"offset":-2,"width":1,"via":null}"#] {
        rows[1].rule = rule;
        assert_eq!(
            second(prefix(), SECOND, rows).unwrap_err(),
            Failure::Program {
                local: 1,
                original: 2
            }
        );
    }
}

#[test]
fn no_renumbering_or_coalescing_equal_decisions() {
    let mut rows = LIVE;
    rows.swap(1, 2);
    assert_eq!(
        second(prefix(), SECOND, rows).unwrap_err(),
        Failure::Admission(admission::Failure::Target(2))
    );
    assert_eq!(
        second(prefix(), SECOND, [LIVE[0], LIVE[2]]).unwrap_err(),
        Failure::Chain(chain::Failure::Roster(1))
    );
    let mut first = prefix();
    first.entry = measured("Note. D.", OBSERVED, &[0, 1, 2]);
    assert_eq!(
        second(first, SECOND, LIVE).unwrap_err(),
        Failure::Chain(chain::Failure::Survivors(0))
    );
}

#[test]
fn interrupted_or_replaced_prefix_cannot_authorize_the_old_publication() {
    let mut first = prefix();
    first.entry = Entry::Interrupted;
    assert_eq!(
        second(first, SECOND, LIVE).unwrap_err(),
        Failure::Chain(chain::Failure::InterruptedPrefix)
    );
    first.entry = measured("Note. d.", OBSERVED, &[0, 2, 3]);
    assert_eq!(
        second(first, SECOND, LIVE).unwrap_err(),
        Failure::Chain(chain::Failure::Receipt(0))
    );
    first.entry = measured("Note. d.", LOWER_OBSERVED, &[0, 2, 3]);
    assert_eq!(
        second(first, SECOND, LIVE).unwrap_err(),
        Failure::Chain(chain::Failure::Pin(1))
    );
    let changed = second(first, LOWER_SECOND, LIVE).unwrap();
    assert_eq!(&*changed.original, &[0, 2, 3]);
    assert_eq!(changed.remaining, 2);
    assert_eq!(changed.admission.publication(), (LOWER_SECOND, "b"));
}
