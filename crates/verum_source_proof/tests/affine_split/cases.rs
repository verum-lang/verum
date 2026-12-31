use super::*;
use Arm::{Else, Then};
use Query::{Domain, Inactive, Violation};
use verum_proof::difference::{
    Evidence::{self, Cycle, Model},
    Step::Forward as F,
};
use verum_source_proof::guard_intent::plan::build_integer;

const NAME: &str = "sum_or_zero";
const SOURCE: &str = r#"@verify(formal)
fn sum_or_zero(b: Bool, x: Int, y: Int) -> Int
    requires x >= 0
    ensures b -> result == x + y
    ensures !b -> result == 0
{
    if b { x + y } else { 0 }
}
"#;
const AT: &str = "[1,1,2]";
const POINT: [i64; 3] = [1, 1, 2];

fn pin(source: &str) -> Text {
    let mut bytes = serde_json::to_vec(&build_integer(source, NAME).unwrap()).unwrap();
    bytes.push(b'\n');
    sha256(&bytes).into()
}

fn inspect(source: &str, scope: &str) -> Value {
    let (status, bytes) = run(
        &["--statement-all", NAME, pin(source).as_str(), scope],
        source,
        never,
    )
    .unwrap();
    assert_eq!(status, 0);
    serde_json::from_slice(bytes.as_slice()).unwrap()
}

fn never(_: &str) -> Result<List<u8>> {
    panic!("opened a packet before validating the plan")
}

type Packet = Box<[u8]>;
fn issue(s: &Split<'_>, ordinal: usize, q: Query, evidence: &[Evidence<'_>]) -> Packet {
    let cases: Box<[_]> = evidence
        .iter()
        .enumerate()
        .map(|(index, &evidence)| branch::Case { index, evidence })
        .collect();
    s.with_request(ordinal, q, |req| {
        serde_json::to_vec(&wire::packet(req, &cases))
            .unwrap()
            .into_boxed_slice()
    })
    .unwrap()
}

fn check(src: &str, scope: &str, packets: &[Packet]) -> Result<(u8, Value)> {
    let mut stream = List::new();
    for item in packets {
        stream.extend_from_slice(item);
        stream.push(b'\n');
    }
    let (status, bytes) = run(
        &["--replay-all", NAME, pin(src).as_str(), scope, "packets"],
        src,
        |_| Ok(stream),
    )?;
    Ok((status, serde_json::from_slice(bytes.as_slice())?))
}

#[test]
fn separate_inactive_and_violation_bindings_before_proofs() {
    let statement = inspect(SOURCE, "all");
    assert_eq!(statement["scope"], "All");
    assert!(statement.get("outcome").is_none());
    let labels = [
        ["Domain", "ViolationThen", "InactiveElse"],
        ["Domain", "InactiveThen", "ViolationElse"],
    ];
    for (i, expected) in labels.iter().enumerate() {
        for (j, label) in expected.iter().enumerate() {
            let target = &statement["selectors"][i]["requests"][j];
            assert_eq!(target["label"], *label);
            let (_, req) = run(
                &[
                    "--request",
                    label,
                    NAME,
                    pin(SOURCE).as_str(),
                    "all",
                    &i.to_string(),
                    "0",
                ],
                SOURCE,
                never,
            )
            .unwrap();
            assert_eq!(target["sha256"], sha256(req.as_slice()));
        }
    }
    assert!(
        run(
            &[
                "--request",
                "ViolationElse",
                NAME,
                pin(SOURCE).as_str(),
                "all",
                "0",
                "0"
            ],
            SOURCE,
            never
        )
        .is_err()
    );
    let point = inspect(SOURCE, AT);
    assert_eq!(point["scope"], json!({"Point":POINT}));
    assert_eq!(
        point["selectors"][0]["requests"][2]["label"],
        "ViolationElse"
    );
    let file = FilePlan::prepare(SOURCE, Only(&[NAME])).unwrap();
    let s = Split::from_selection(file.selections().next().unwrap(), Scope::All).unwrap();
    let d = |i| issue(&s, i, Domain, &[Model(&POINT)]);
    let mut rows = [
        d(0),
        issue(&s, 0, Violation(Then), &[Cycle(&[F(5)]); 2]),
        issue(&s, 0, Inactive(Else), &[Cycle(&[F(3), F(4)])]),
        d(1),
        issue(&s, 1, Inactive(Then), &[Cycle(&[F(3), F(4)])]),
        issue(&s, 1, Violation(Else), &[Cycle(&[F(5)]); 2]),
    ];
    let (status, reply) = check(SOURCE, "all", &rows).unwrap();
    assert_eq!(status, 0);
    assert_eq!(reply["outcome"], "NoViolationInDomain");
    assert_eq!(reply["selectors"], statement["selectors"]);
    assert_eq!(
        check(SOURCE, AT, &rows).unwrap_err().response()["code"],
        "wrong_input_or_encoding"
    );
    assert_eq!(
        check(SOURCE, "all", &rows[..5]).unwrap_err().response()["code"],
        "incomplete_inventory"
    );
    rows.swap(1, 2);
    assert_eq!(
        check(SOURCE, "all", &rows).unwrap_err().response()["code"],
        "wrong_input_or_encoding"
    );
}

#[test]
fn point_and_counterexample_are_checked_through_the_last_packet() {
    for mutant in [false, true] {
        let changed = SOURCE.replace("if b { x + y }", "if b { x + y + 1 }");
        let source = if mutant { changed.as_str() } else { SOURCE };
        let file = FilePlan::prepare(source, Only(&[NAME])).unwrap();
        let s =
            Split::from_selection(file.selections().next().unwrap(), Scope::Point(&POINT)).unwrap();
        let domain = |i| issue(&s, i, Domain, &[Model(&POINT)]);
        let conflict = [Cycle(&[F(6), F(7)]); 2];
        let mut rows = [
            domain(0),
            issue(
                &s,
                0,
                Violation(Then),
                &[
                    Cycle(&[F(8)]),
                    if mutant {
                        Model(&POINT)
                    } else {
                        Cycle(&[F(8)])
                    },
                ],
            ),
            issue(&s, 0, Violation(Else), &conflict),
            domain(1),
            issue(&s, 1, Violation(Then), &conflict),
            issue(&s, 1, Violation(Else), &[Cycle(&[F(8)]); 2]),
        ];
        let (status, report) = check(source, AT, &rows).unwrap();
        assert_eq!(status, u8::from(mutant));
        if mutant {
            assert_eq!(
                report["outcome"],
                json!({"Counterexample":{"slot":0,"component":0,"arm":"Then","point_result":"4"}})
            );
        } else {
            assert_eq!(report["outcome"], "NoViolationAtPoint");
        }
        rows[5] = issue(&s, 1, Violation(Else), &[Cycle(&[F(8)])]);
        let err = check(source, AT, &rows).unwrap_err().response();
        assert_eq!(err["code"], "coverage");
        assert_eq!(err["address"]["slot"], 1);
    }
}

#[test]
fn outside_domain_requires_all_bound_domains() {
    let file = FilePlan::prepare(SOURCE, Only(&[NAME])).unwrap();
    let s = Split::from_selection(file.selections().next().unwrap(), Scope::Point(&[1, -1, 2]))
        .unwrap();
    let packets = [0, 1].map(|i| issue(&s, i, Domain, &[Cycle(&[F(2), F(4)])]));
    let (rc, report) = check(SOURCE, "[1,-1,2]", &packets).unwrap();
    assert_eq!(rc, 1);
    assert_eq!(report["outcome"], "OutsideDomain");
    assert!(check(SOURCE, "[1,-1,2]", &packets[..1]).is_err());
    assert!(check(SOURCE, "all", &packets).is_err());
}

#[test]
fn pins_only_and_no_implicit_point_or_widening() {
    let p = pin(SOURCE);
    let args = ["--replay-all", NAME, p.as_str(), "all", "unread"];
    let other = SOURCE.replace("x >= 0", "x >= 1");
    assert_eq!(
        run(&args, &other, never).unwrap_err().response()["code"],
        "plan_mismatch"
    );
    for scope in ["", "[1,2]", "[true,1,2]", "[2,1,2]", "[1, 1,2]"] {
        assert!(
            run(
                &["--replay-all", NAME, p.as_str(), scope, "unread"],
                SOURCE,
                never
            )
            .is_err()
        );
    }
}

#[test]
fn active_unsupported_residual_never_recognized_as_a_witness() {
    let source = SOURCE.replace("ensures b ->", "ensures !b ->");
    let file = FilePlan::prepare(&source, Only(&[NAME])).unwrap();
    let s = Split::from_selection(file.selections().next().unwrap(), Scope::All).unwrap();
    let d = |i| issue(&s, i, Domain, &[Model(&POINT)]);
    let rows = [
        d(0),
        issue(&s, 0, Violation(Then), &[Cycle(&[F(5)]); 2]),
        issue(&s, 0, Inactive(Else), &[Model(&[0, 1, 2])]),
        d(1),
        issue(&s, 1, Inactive(Then), &[Cycle(&[F(3), F(4)])]),
        issue(&s, 1, Violation(Else), &[Cycle(&[F(5)]); 2]),
    ];
    let err = check(&source, "all", &rows).unwrap_err().response();
    assert_eq!(err["outcome"], "unsupported");
    assert_eq!(err["code"], "active_non_difference");
    assert_eq!(err["address"]["ordinal"], 0);
}
