//! Exercise the CLI's receiver against real canonical packets in memory.
use super::*;
use verum_proof::{
    difference::{
        Evidence::{self, Cycle, Model},
        Step::{Forward as F, Reverse as R},
    },
    difference_branch::Case,
};

const SOURCE: &str = r#"@verify(formal)
fn cap(ttl: Int, remaining: Int) -> Int
requires ttl > 0 && remaining >= 0
ensures result <= ttl && result <= remaining
ensures result == ttl || result == remaining
{ if ttl < remaining { ttl } else { remaining } }
"#;

fn check(error: Diagnostic, code: &str) -> Value {
    let report = error.response();
    assert_eq!(report["outcome"], "unknown");
    assert_eq!(report["reason"], code);
    assert_eq!(report["code"], code);
    report["address"].clone()
}

#[test]
fn exact_lf_pin_and_error_boundaries() {
    let p = build_integer(SOURCE, "cap").unwrap();
    let mut bytes = serde_json::to_vec(&p).unwrap();
    let wrong = sha256(&bytes);
    bytes.push(b'\n');
    let pin = sha256(&bytes);
    let args = |pin: &str| run(&["--statement-all", "cap", pin], SOURCE);
    assert_eq!(args(&pin).unwrap().0, 0);
    let address = check(args(&wrong).unwrap_err(), "plan_mismatch");
    assert_eq!(
        address,
        json!({"ordinal":null,"slot":null,"component":null,"branch":null,"row":null})
    );
    let error = run(&["--replay", "cap", &pin, "0", "1"], SOURCE).unwrap_err();
    assert_eq!(
        check(error, "missing_domain"),
        json!({"ordinal":1,"slot":0,"component":1,"branch":null,"row":null})
    );
    let error = run(&["--request", "Direct", "cap", &pin, "0", "1"], SOURCE).unwrap_err();
    assert_eq!(check(error, "invalid_arm")["ordinal"], 1);
    let mut left = 1;
    check(read(&b"ab"[..], &mut left).unwrap_err(), "byte_limit");
    let unsupported = SOURCE.replace("result == remaining", "result == remaining + ttl");
    let plan = build_integer(&unsupported, "cap").unwrap();
    let mut bytes = serde_json::to_vec(&plan).unwrap();
    bytes.push(b'\n');
    let error = run(&["--statement-all", "cap", &sha256(&bytes)], &unsupported).unwrap_err();
    assert_eq!(error.response()["outcome"], "unsupported");
    assert_eq!(error.response()["code"], "unsupported_projection");
}

type Packet = Box<[u8]>;

fn packet(scope: &Complete<'_>, ordinal: usize, query: Query, proofs: &[Evidence<'_>]) -> Packet {
    let selector = scope.selectors().nth(ordinal).unwrap();
    let cases: Box<[_]> = proofs
        .iter()
        .enumerate()
        .map(|(index, &evidence)| Case { index, evidence })
        .collect();
    scope
        .with_request(selector, query, |req| {
            let mut bytes = serde_json::to_vec(&wire::packet(req, &cases)).unwrap();
            bytes.push(b'\n');
            bytes.into_boxed_slice()
        })
        .unwrap()
}

#[test]
fn expected_occurrence_and_exact_checker_case() {
    use Query::{Domain, Violation};
    let plan = build_integer(SOURCE, "cap").unwrap();
    let scope = Complete::prepare(SOURCE, &plan, &plan).unwrap();
    let selectors: Box<[_]> = scope.selectors().collect();
    let inspect = |bytes: &[u8]| replay_inventory(&scope, &selectors, bytes);
    let then = Violation(Arm::Then);
    let otherwise = Violation(Arm::Else);
    let domain = |i| packet(&scope, i, Domain, &[Model(&[1, 0, -71])]);
    let direct = Cycle(&[F(2), F(4)]);
    let guarded = Cycle(&[F(2), F(4), F(3)]);
    let a = Cycle(&[F(4), R(2)]);
    let b = Cycle(&[F(4), F(2)]);
    let c = Cycle(&[F(5), R(2)]);
    let d = Cycle(&[F(5), F(2)]);
    let rows = [
        domain(0),
        packet(&scope, 0, then, &[direct]),
        packet(&scope, 0, otherwise, &[guarded]),
        domain(1),
        packet(&scope, 1, then, &[guarded]),
        packet(&scope, 1, otherwise, &[direct]),
        domain(2),
        packet(&scope, 2, then, &[a, b, a, b]),
        packet(&scope, 2, otherwise, &[c, c, d, d]),
    ];
    let bytes = rows.concat();
    assert_eq!(
        inspect(&bytes).unwrap(),
        (CompleteOutcome::NoViolationInDomain, 3)
    );
    let refuse = |i: usize, replacement: Packet, code: &str| {
        let mut changed = rows.clone();
        changed[i] = replacement;
        check(inspect(&changed.concat()).unwrap_err(), code)
    };
    // Branch 2 is independently checked in the second ensures. A broken
    // cycle carries no row index. The client must not invent one.
    let broken = packet(&scope, 2, then, &[a, b, Cycle(&[F(2)]), b]);
    assert_eq!(
        refuse(7, broken, "broken_cycle"),
        json!({"ordinal":2,"slot":1,"component":0,"branch":2,"row":null})
    );
    let bad = packet(&scope, 1, Domain, &[Model(&[0, 0, 0])]);
    assert_eq!(
        refuse(3, bad, "false_row"),
        json!({"ordinal":1,"slot":0,"component":1,"branch":0,"row":0})
    );
    assert_eq!(
        refuse(3, domain(0), "wrong_input_or_encoding"),
        json!({"ordinal":1,"slot":0,"component":1,"branch":null,"row":null})
    );
    // The wire depth budget is distinct from the input byte limit.
    let deep: Packet = std::iter::repeat_n(b'[', verum_proof::admission::MAX_DEPTH + 1)
        .chain([b'\n'])
        .collect();
    assert_eq!(refuse(6, deep, "resource_exhausted")["ordinal"], 2);
    let domains = [domain(0), domain(1), domain(2)].concat();
    assert_eq!(
        check(inspect(&domains).unwrap_err(), "missing_arm")["ordinal"],
        0
    );
    let short = inspect(&rows[..8].concat()).unwrap_err();
    assert_eq!(check(short, "incomplete_inventory")["ordinal"], Value::Null);
    check(
        inspect(&bytes[..bytes.len() - 1]).unwrap_err(),
        "truncated_packet",
    );
}

const GUARD: &str = r#"@verify(formal)
fn permit_flag(a: Bool, x: Int, y: Int) -> Bool
requires x >= 0
ensures (!a) -> !result
{ a && x < y }
"#;

fn guard_plan(source: &str) -> (FilePlan, Text) {
    let file = FilePlan::prepare(source, Scope::Only(&["permit_flag"])).unwrap();
    let mut bytes = serde_json::to_vec(&file).unwrap();
    bytes.push(b'\n');
    (file, sha256(&bytes).into())
}

#[test]
fn guard_requires_full_source_and_supported_tail_before_reading_evidence() {
    let (file, pin) = guard_plan(GUARD);
    let show = ["--guard", "--statement-all", "permit_flag", pin.as_str()];
    let (rc, bytes) = run(&show, GUARD).unwrap();
    assert_eq!(rc, 0);
    let statement: Value = serde_json::from_slice(bytes.as_slice()).unwrap();
    assert_eq!(statement["claim"], "all_symbolic_bool_components");
    assert_eq!(statement["arms"], json!(["Then", "Else"]));
    assert!(statement.get("outcome").is_none());
    check(
        run(&show, &format!("{GUARD}\n")).unwrap_err(),
        "plan_mismatch",
    );

    let scope = Complete::guard_from_selection(file.selections().next().unwrap()).unwrap();
    let key = scope.selectors().next().unwrap();
    let request = |label: &str| {
        run(
            &[
                "--guard",
                "--request",
                label,
                "permit_flag",
                pin.as_str(),
                "0",
                "0",
            ],
            GUARD,
        )
    };
    for (label, query) in [
        ("Domain", Query::Domain),
        ("Then", Query::Violation(Arm::Then)),
        ("Else", Query::Violation(Arm::Else)),
    ] {
        let expected = scope
            .with_request(key, query, |q| serde_json::to_vec(&q).unwrap())
            .unwrap();
        assert_eq!(request(label).unwrap().1.as_slice(), expected.as_slice());
    }
    assert_eq!(
        check(request("Direct").unwrap_err(), "invalid_arm")["ordinal"],
        0
    );

    // A forged use of an Int as the Boolean body fails in source planning.
    let wrong = GUARD.replace("a && x < y", "x");
    check(run(&show, &wrong).unwrap_err(), "wrong_type");
    for extra in ["(a && (x < y || !a)) -> result", "!(a && result)"] {
        let mixed = GUARD.replace("\n{", &format!("\nensures {extra}\n{{"));
        let (_, pin) = guard_plan(&mixed);
        for args in [
            &["--guard", "--replay-all", "permit_flag", pin.as_str(), ""][..],
            &[
                "--guard",
                "--request",
                "Domain",
                "permit_flag",
                pin.as_str(),
                "0",
                "0",
            ][..],
        ] {
            let error = run(args, &mixed).unwrap_err().response();
            assert_eq!(error["outcome"], "unsupported");
            assert_eq!(error["code"], "unsupported_projection");
        }
    }
}

#[test]
fn guard_result_lower_bound_and_empty_domain_are_not_successes() {
    use Query::{Domain, Violation};
    let (file, _) = guard_plan(GUARD);
    let scope = Complete::guard_from_selection(file.selections().next().unwrap()).unwrap();
    let keys: Box<[_]> = scope.selectors().collect();
    let inspect = |raw: &[u8]| replay_inventory(&scope, &keys, raw);
    // Domain has four sort bounds and x >= 0. Then contradicts !a.
    // Else returns 0, contradicting both cases of the denied condition.
    let cases = [
        packet(&scope, 0, Domain, &[Model(&[1, 0, 1, 1])]),
        packet(&scope, 0, Violation(Arm::Then), &[Cycle(&[F(6), F(8)])]),
        packet(&scope, 0, Violation(Arm::Else), &[Cycle(&[F(5), F(8)]); 2]),
    ];
    assert_eq!(
        inspect(&cases.concat()).unwrap(),
        (CompleteOutcome::NoViolationInDomain, 3)
    );
    let mut bad = cases;
    bad[0] = packet(&scope, 0, Domain, &[Model(&[1, 0, 1, -1])]);
    assert_eq!(
        check(inspect(&bad.concat()).unwrap_err(), "false_row")["row"],
        2
    );

    let (empty, _) = guard_plan(&GUARD.replace("x >= 0", "x < x"));
    let vacuous = Complete::guard_from_selection(empty.selections().next().unwrap()).unwrap();
    let keys: Box<[_]> = vacuous.selectors().collect();
    let domain = packet(&vacuous, 0, Domain, &[Cycle(&[F(4)])]);
    assert_eq!(
        replay_inventory(&vacuous, &keys, &domain).unwrap(),
        (CompleteOutcome::EmptyDomain, 1)
    );
    check(inspect(&domain).unwrap_err(), "wrong_input_or_encoding");
}
