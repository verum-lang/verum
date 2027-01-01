use super::*;
use verum_source_proof::guard_intent::plan::build_integer;

const NAME: &str = "xylem_delta";
const SOURCE: &str = r"@verify(formal)
fn xylem_delta(p: Int) -> Int
    requires p >= 0 && p <= 1000000
    ensures result + 240 + 344 * p == 324 + 148 * p
    ensures (p == 0) -> result == 84
    ensures (p == 1) -> result + 112 == 0
    ensures (p >= 1) -> result < 0
{
    84 - 196 * p
}
";

fn unopened(_: &str) -> Result<List<u8>> {
    panic!("evidence opened before approval")
}

#[test]
fn each_pin_covers_the_trailing_lf_and_precedes_evidence() {
    let mut plan = serde_json::to_vec(&build_integer(SOURCE, NAME).unwrap()).unwrap();
    let no_lf = sha256(&plan);
    plan.push(b'\n');
    let pin = sha256(&plan);
    let (code, statement) = run(&["--statement-all", NAME, &pin], SOURCE, unopened).unwrap();
    assert_eq!(code, 0);
    let bytes = statement.as_slice();
    let approved = sha256(bytes);
    let truncated = sha256(bytes.strip_suffix(b"\n").unwrap());
    let changed = SOURCE.replace("84 - 196 * p", "196 * p - 84");
    for (src, p, s, cause) in [
        (SOURCE, &no_lf, &approved, "plan_mismatch"),
        (changed.as_str(), &pin, &approved, "plan_mismatch"),
        (SOURCE, &pin, &truncated, "statement_mismatch"),
    ] {
        let args = ["--replay-all", NAME, p.as_str(), s.as_str(), "never"];
        let err = run(&args, src, unopened).unwrap_err().response();
        assert_eq!(err["outcome"], "unknown");
        assert_eq!(err["code"], cause);
    }
    let args = [
        "--replay-all",
        NAME,
        pin.as_str(),
        approved.as_str(),
        "fixture",
    ];
    let err = run(&args, SOURCE, |path| {
        assert_eq!(path, "fixture");
        Err(invalid("opened_fixture"))
    })
    .unwrap_err();
    assert_eq!(err.response()["code"], "opened_fixture");
}

#[test]
fn malformed_modes_and_extra_arguments_cannot_open_evidence() {
    for args in [
        &["--statement-all", NAME, "p", "extra"][..],
        &["--statement-all", "--only", "p"],
        &["--replay-all", NAME, "p", "file"],
        &["--replay-all", NAME, "p", "s", ""],
        &["--replay", NAME, "p", "s", "file"],
    ] {
        let err = run(args, SOURCE, unopened).unwrap_err();
        assert_eq!(err.response()["code"], "invalid_arguments");
    }
}

#[test]
fn the_conditional_mode_and_both_pins_precede_loading_any_proof() {
    let source = SOURCE.replace("84 - 196 * p", "if p > 0 { 84 - 196 * p } else { 84 }");
    let pin = sha256(
        line(&build_integer(&source, NAME).unwrap())
            .unwrap()
            .as_slice(),
    );
    let (_, statement) = run(&["--statement-if", NAME, &pin], &source, unopened).unwrap();
    let approved = sha256(statement.as_slice());
    for (mode, p, s, cause) in [
        ("--replay-if", "other", approved.as_str(), "plan_mismatch"),
        ("--replay-if", pin.as_str(), "other", "statement_mismatch"),
        (
            "--replay-all",
            pin.as_str(),
            approved.as_str(),
            "unsupported",
        ),
    ] {
        let error = run(&[mode, NAME, p, s, "never"], &source, unopened).unwrap_err();
        assert_eq!(error.response()["code"], cause);
    }
}

#[test]
fn only_the_final_path_is_active_and_the_paths_cli_checks_its_pin_first() {
    // Both earlier leaves contradict x >= 0. The last one must supply the
    // component witness even when the first pair has been discharged.
    let source = r"@verify(formal)
fn pick(x: Int) -> Int
    requires x >= 0
    ensures result >= 0
{ if x < 0 { 0 } else { if x < 0 { 1 } else { x } } }";
    let plan = build_integer(source, "pick").unwrap();
    let p = sha256(line(&plan).unwrap().as_slice());
    let (_, statement) = run(&["--statement-paths", "pick", &p], source, unopened).unwrap();
    let s = sha256(statement.as_slice());
    let args = ["--replay-paths", "pick", &p, &s, "packet"];
    let mut wrong = args;
    wrong[3] = "wrong";
    assert_eq!(
        run(&wrong, source, unopened).unwrap_err().response()["code"],
        "statement_mismatch"
    );
    let id = &plan.ensures[0].conjuncts[0].id;
    let data = json!({"statement_sha256":s,"domain_inputs":[0],"records":[
        {"id":id,"arm":"10:then","proof":{"kind":"unreachable","weights":[1,1]}},
        {"id":id,"arm":"10:else/9:then","proof":{"kind":"unreachable","weights":[1,0,1]}},
        {"id":id,"arm":"10:else/9:else","proof":{"kind":"prove","inputs":[0],"weights":[[0,0,1]]}}
    ]});
    let (code, bytes) = run(&args, source, |_| line(&data)).unwrap();
    assert_eq!(code, 0);
    let out: Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(out["profile"], entailment::branches::PATH_PROFILE);
    assert_eq!(out["records"][2]["outcome"], "proved");
}
