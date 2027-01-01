use super::*;
use verum_source_proof::guard_intent::plan::file::{FilePlan, Scope};

const SOURCE: &str = r"@verify(formal)
fn keep(x: Int) -> Int
    requires x >= 0
    ensures result >= x
{ x }
@verify(formal)
fn floor_at_zero(x: Int) -> Int
    ensures result >= 0
{ if x < 0 { 0 } else { x } }
";

fn no_io(args: &[&str], src: &str) -> Result<(u8, List<u8>)> {
    run::<io::Empty>(
        args,
        src,
        |_| panic!("stat before approval"),
        |_| panic!("open before approval"),
    )
}

fn pin(value: &impl Serialize) -> Text {
    let mut bytes = serde_json::to_vec(value).unwrap();
    bytes.push(b'\n');
    sha256(&bytes).into()
}

struct Case {
    src: Text,
    whole: Text,
    targets: [Text; 2],
    approval: Text,
    packets: [Value; 2],
}

impl Case {
    fn new(bad: bool) -> Self {
        Self::from_source(SOURCE, bad)
    }

    fn from_source(source: &str, bad: bool) -> Self {
        let src: Text = if bad {
            source.replacen("{ x }", "{ 0 }", 1).into()
        } else {
            source.into()
        };
        let whole = FilePlan::prepare(&src, Scope::WholeFile).unwrap();
        let mut selections = whole.selections();
        let first = direct::statement(selections.next().unwrap()).unwrap();
        let last = branches::statement(selections.next().unwrap()).unwrap();
        let p = pin(&whole);
        let targets = [pin(&first), pin(&last)];
        let args = [
            "--approve",
            p.as_str(),
            "keep",
            direct::PROFILE,
            targets[0].as_str(),
            "floor_at_zero",
            branches::PROFILE,
            targets[1].as_str(),
        ];
        let (code, bytes) = no_io(&args, &src).unwrap();
        assert_eq!(code, 0);
        let out: Value = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(out["stage"], "targets_only");
        assert!(out.get("outcome").is_none());
        assert_eq!(out["targets"][1]["statement_sha256"], targets[1].as_str());
        assert_eq!(bytes.last(), Some(&b'\n'));
        let approval = sha256(&bytes).into();
        let proof = if bad { Value::Null } else { json!([[0]]) };
        let packets = [
            json!({"statement_sha256":targets[0],"records":[
                {"id":first["goals"][0]["id"],"inputs":[1],"proof":proof}
            ]}),
            json!({"statement_sha256":targets[1],"domain_inputs":[0],"records":[
                {"id":last["goals"][0]["id"],"arm":"then",
                 "proof":{"kind":"prove","inputs":[-1],"weights":[[0]]}},
                {"id":last["goals"][1]["id"],"arm":"else",
                 "proof":{"kind":"prove","inputs":[0],"weights":[[1]]}}
            ]}),
        ];
        Self {
            src,
            whole: p,
            targets,
            approval,
            packets,
        }
    }

    fn args(&self) -> [&str; 11] {
        [
            "--replay",
            &self.whole,
            &self.approval,
            "keep",
            direct::PROFILE,
            &self.targets[0],
            "first",
            "floor_at_zero",
            branches::PROFILE,
            &self.targets[1],
            "last",
        ]
    }

    fn detailed(&self) -> Result<(u8, List<u8>)> {
        let mut args = self.args();
        args[0] = "--replay-detailed";
        self.execute(&args)
    }

    fn execute(&self, args: &[&str]) -> Result<(u8, List<u8>)> {
        let files = self
            .packets
            .each_ref()
            .map(|x| serde_json::to_vec(x).unwrap());
        let get = |name: &str| files[usize::from(name == "last")].as_slice();
        run(
            args,
            &self.src,
            |name| Ok(get(name).len() as u64),
            |name| Ok(get(name)),
        )
    }
}

#[test]
fn every_receiver_pin_precedes_stat_and_open() {
    let c = Case::new(false);
    for (index, bad, code) in [
        (1, "other", "file_plan_mismatch"),
        (2, "other", "approval_mismatch"),
        (5, "other", "statement_mismatch"),
        (7, "keep", "declaration_order"),
        (8, "other", "unsupported_profile"),
        (9, "other", "statement_mismatch"),
    ] {
        let mut args = c.args();
        args[index] = bad;
        let error = no_io(&args, &c.src).unwrap_err();
        args[0] = "--replay-detailed";
        assert_eq!(no_io(&args, &c.src).unwrap_err(), error);
        assert_eq!(error["code"], code);
        if index == 9 {
            assert_eq!(error["address"]["function"], 1);
        }
    }
    let args = c.args();
    assert_eq!(no_io(&args[..7], &c.src).unwrap_err()["code"], "count");
    assert_eq!(
        no_io(&args[..10], &c.src).unwrap_err()["code"],
        "invalid_arguments"
    );
    assert_eq!(
        no_io(&args, &format!("{}\n", c.src)).unwrap_err()["code"],
        "file_plan_mismatch"
    );
}

#[test]
fn counterexample_requires_a_fully_verified_tail() {
    for bad in [false, true] {
        let mut c = Case::new(bad);
        let ordinary = c.execute(&c.args()).unwrap();
        assert_eq!(c.detailed().unwrap(), ordinary);
        let (code, out) = ordinary;
        assert_eq!(code, u8::from(bad));
        let value: Value = serde_json::from_slice(&out).unwrap();
        assert_eq!(value["outcome"], if bad { "refuted" } else { "proved" });
        assert_eq!(value["approval_sha256"], c.approval.as_str());
        assert_eq!(
            value["functions"][1]["receipt"]["records"][1]["arm"],
            "else"
        );
        if bad {
            let model = &value["functions"][0]["receipt"]["records"][0];
            assert_eq!(model["inputs"], json!([1]));
            assert_eq!(model["result_decimal"], "0");
        }
        c.packets[1]["records"][1]["proof"]["inputs"] = json!([-1]);
        let err = c.execute(&c.args()).unwrap_err();
        assert_eq!(err["outcome"], "unknown");
        assert_eq!(err["code"], "outside_premises");
        assert_eq!(err["address"]["function"], 1);
        assert_eq!(err["address"]["record"], 1);
        assert!(err.get("functions").is_none());
        c.packets[1]["records"][1]["arm"] = json!("then");
        let err = c.execute(&c.args()).unwrap_err();
        assert_eq!(err["code"], "selector_mismatch");
        assert_eq!(err["address"]["function"], 1);
        assert_eq!(err["address"]["record"], 1);
    }
}

#[test]
fn missing_first_or_last_goal_keeps_both_cli_outcomes_unknown() {
    for bad in [false, true] {
        let mut c = Case::new(bad);
        let other = Case::new(!bad);
        let owner = Approved::whole(&c.src, &c.whole).unwrap();
        let review = owner
            .prepare_entailment(&[
                Required {
                    declaration: "keep",
                    profile: direct::PROFILE,
                    statement_sha256: &c.targets[0],
                },
                Required {
                    declaration: "floor_at_zero",
                    profile: branches::PROFILE,
                    statement_sha256: &c.targets[1],
                },
            ])
            .unwrap();
        let inspect = |case: &Case| {
            let bytes = case
                .packets
                .each_ref()
                .map(|x| serde_json::to_vec(x).unwrap());
            let submitted = [0usize, 1].map(|i| Submission {
                target_sha256: &case.targets[i],
                evidence: Some(&bytes[i]),
            });
            review.replay_detailed(&submitted)
        };
        assert_eq!(
            inspect(&c).unwrap().outcome,
            if bad {
                Outcome::Refuted
            } else {
                Outcome::Proved
            }
        );

        // Dropping the last row leaves a genuine counterexample in the
        // first function of the bad file. Neither file can yield a receipt.
        for (i, ordinal, arm) in [(0usize, 0usize, None), (1, 1, Some("else"))] {
            let saved = c.packets[i].clone();
            let removed = c.packets[i]["records"]
                .as_array_mut()
                .unwrap()
                .remove(ordinal);
            let error = inspect(&c).unwrap_err();
            assert_eq!(error.rejection, Rejection::BranchCount(i));
            let gap = error.first_missing.unwrap();
            assert_eq!((gap.function, gap.ordinal, gap.arm), (i, ordinal, arm));
            assert_eq!(removed["id"], gap.id);

            let cli = c.execute(&c.args()).unwrap_err();
            assert_eq!(cli, reject(error.rejection));
            assert_eq!(cli["outcome"], "unknown");
            assert_eq!(cli["code"], "coverage");
            assert!(cli.get("functions").is_none());

            let mut detailed = c.detailed().unwrap_err();
            let missing = detailed
                .as_object_mut()
                .unwrap()
                .remove("first_missing")
                .unwrap();
            assert_eq!(detailed, cli);
            let args = c.args();
            assert_eq!(
                missing,
                json!({
                    "profile": "verum-int-affine-missing-record/1",
                    "source_sha256": sha256(c.src.as_bytes()),
                    "file_plan_sha256": c.whole,
                    "approval_sha256": c.approval,
                    "target": {
                        "declaration": args[3 + 4 * i],
                        "profile": args[4 + 4 * i],
                        "statement_sha256": c.targets[i]
                    },
                    "evidence_sha256": sha256(&serde_json::to_vec(&c.packets[i]).unwrap()),
                    "address": gap,
                })
            );

            // A real statement for the other file takes precedence over
            // the tempting gap, even when the second function is unchanged.
            assert_ne!(c.targets[i], other.targets[i]);
            c.packets[i]["statement_sha256"] = json!(other.targets[i]);
            let mismatch = inspect(&c).unwrap_err();
            assert_eq!(mismatch.rejection, Rejection::Coverage(Failure::Target(i)));
            assert_eq!(mismatch.first_missing, None);
            let cli = c.execute(&c.args()).unwrap_err();
            assert_eq!(cli, reject(mismatch.rejection));
            assert_eq!(c.detailed().unwrap_err(), cli);
            assert_eq!(cli["outcome"], "unknown");
            assert_eq!(cli["code"], "statement_mismatch");
            assert!(cli.get("functions").is_none());
            c.packets[i] = saved;
        }
    }
}

#[test]
fn only_a_strict_ordered_subset_can_name_a_repeated_component() {
    let formula = "result >= 0";
    let source = SOURCE.replace(formula, "result >= 0 && result >= 0");
    let mut c = Case::from_source(&source, false);
    let file = FilePlan::prepare(&source, Scope::WholeFile).unwrap();
    let second = &file.plans()[1].ensures[0].conjuncts[1];
    let rows = c.packets[1]["records"].as_array_mut().unwrap();
    rows.extend_from_within(..);
    for row in &mut rows[2..] {
        row["id"] = json!(second.id);
    }
    let rows = rows.clone();
    assert_eq!(c.detailed().unwrap().0, 0);

    // Both occurrences have identical arithmetic. Omit the second then arm
    // while preserving the final else arm, including its original selector.
    c.packets[1]["records"] = json!([rows[0], rows[1], rows[3]]);
    let error = c.detailed().unwrap_err();
    assert_eq!(error["outcome"], "unknown");
    assert_eq!(error["code"], "coverage");
    assert!(error.get("functions").is_none());
    let start = source.rfind(formula).unwrap();
    assert_eq!(
        error["first_missing"]["address"],
        json!({
            "function":1, "ordinal":2, "slot":0, "component":1, "arm":"then", "id":second.id,
            "span":{"start":start,"end":start+formula.len(),"sha256":sha256(formula.as_bytes())}
        })
    );

    let mut foreign = rows[3].clone();
    foreign["id"] = c.packets[0]["records"][0]["id"].clone();
    let altered = [
        (json!([rows[0], rows[2], rows[2]]), "coverage"),
        (json!([rows[0], rows[3], rows[2]]), "coverage"),
        (json!([rows[0], rows[1], foreign]), "coverage"),
        (
            json!([rows[0], rows[1], rows[3], rows[2]]),
            "selector_mismatch",
        ),
    ];
    for (input, code) in altered {
        c.packets[1]["records"] = input;
        let failure = c.detailed().unwrap_err();
        assert_eq!(failure, c.execute(&c.args()).unwrap_err());
        assert_eq!(failure["outcome"], "unknown");
        assert_eq!(failure["code"], code);
        assert!(failure.get("first_missing").is_none());
        assert!(failure.get("functions").is_none());
    }
}

#[test]
fn first_missing_binds_the_exact_failing_stream_without_normalizing_json() {
    let mut c = Case::new(false);
    c.packets[1]["records"].as_array_mut().unwrap().remove(0);
    let mut expected = c.detailed().unwrap_err();
    let first = serde_json::to_vec(&c.packets[0]).unwrap();
    let raw = c.packets[1].to_string();
    let inspect = |tail: &[u8]| {
        let mut args = c.args();
        args[0] = "--replay-detailed";
        let file = |name: &str| {
            if name == "first" {
                first.as_slice()
            } else {
                tail
            }
        };
        run(&args, &c.src, |n| Ok(file(n).len() as u64), |n| Ok(file(n))).unwrap_err()
    };
    let padded = format!("{raw}\n");
    let digest = sha256(padded.as_bytes());
    assert_ne!(
        expected["first_missing"]["evidence_sha256"],
        digest.as_str()
    );
    expected["first_missing"]["evidence_sha256"] = json!(digest);
    assert_eq!(inspect(padded.as_bytes()), expected);

    // A last-wins decoder would see the same remaining selector.
    let duplicate = raw.replacen("\"arm\":", r#""a\u0072m":"then","arm":"#, 1);
    assert_eq!(
        serde_json::from_str::<Value>(&duplicate).unwrap(),
        c.packets[1]
    );
    let error = inspect(duplicate.as_bytes());
    assert_eq!(error["outcome"], "unknown");
    assert_eq!(error["code"], "malformed");
    assert!(error.get("first_missing").is_none());
}

#[test]
fn evidence_addresses_distinguish_models_from_packet_errors() {
    for bad in [false, true] {
        let mut c = Case::new(bad);
        c.packets[0]["records"][0]["inputs"] = json!([-1]);
        let err = c.execute(&c.args()).unwrap_err();
        assert_eq!(err["code"], "outside_premises");
        assert_eq!(err["outcome"], "unknown");
        assert_eq!(err["address"]["function"], 0);
        assert_eq!(err["address"]["record"], 0);
        // A producer cannot supply its own ordinal, even on a failing model.
        c.packets[0]["records"][0]["record"] = json!(77);
        let err = c.execute(&c.args()).unwrap_err();
        assert_eq!(err["code"], "malformed");
        assert_eq!(err["address"]["function"], 0);
        assert!(err["address"]["record"].is_null());
        c.packets[0]["records"][0]
            .as_object_mut()
            .unwrap()
            .remove("record");
        // Typed decoding and the function-level witness precede row checking.
        c.packets[0]["records"][0]["inputs"] = json!([1]);
        c.packets[1]["domain_inputs"] = json!([]);
        c.packets[1]["records"][1]["proof"]["inputs"] = json!([]);
        let err = c.execute(&c.args()).unwrap_err();
        assert_eq!(err["code"], "model_width");
        assert_eq!(err["address"]["function"], 1);
        assert!(err["address"]["record"].is_null());
        c.packets[1]["domain_inputs"] = json!([0]);
        let err = c.execute(&c.args()).unwrap_err();
        assert_eq!(err["code"], "model_width");
        assert_eq!(err["address"]["function"], 1);
        assert_eq!(err["address"]["record"], 1);
    }
}

#[test]
fn shared_local_zero_requires_the_correct_function_and_complete_tail() {
    let mut c = Case::new(false);
    let (code, bytes) = c.execute(&c.args()).unwrap();
    assert_eq!(code, 0);
    let report: Value = serde_json::from_slice(&bytes).unwrap();
    let first = &report["functions"][0]["receipt"]["records"][0];
    let second = &report["functions"][1]["receipt"]["records"][0];
    for row in [first, second] {
        assert_eq!(row["slot"], 0);
        assert_eq!(row["component"], 0);
    }
    assert_ne!(first["id"], second["id"]);

    let reject = |case: &Case, cause: &str, record: Value| {
        let error = case.execute(&case.args()).unwrap_err();
        assert_eq!(error["outcome"], "unknown");
        assert_eq!(error["code"], cause);
        assert_eq!(error["address"]["function"], 1);
        assert_eq!(error["address"].get("record"), Some(&record));
        assert!(error.get("functions").is_none());
    };
    // Only the proof changes. Zero is in the domain but outside the then arm.
    c.packets[1]["records"][0]["proof"]["inputs"] = json!([0]);
    reject(&c, "outside_premises", json!(0));
    let mut reordered = c.args();
    reordered[3..].rotate_left(4);
    let error = no_io(&reordered, &c.src).unwrap_err();
    assert_eq!(error["code"], "declaration_order");
    c.packets[1]["records"].as_array_mut().unwrap().swap(0, 1);
    reject(&c, "selector_mismatch", json!(0));
    c.packets[1]["records"].as_array_mut().unwrap().swap(0, 1);

    // Keep the invalid witness in place. The later selector and then the
    // missing suffix must each take precedence over its arithmetic error.
    c.packets[1]["records"][1]["id"] = first["id"].clone();
    reject(&c, "selector_mismatch", json!(1));
    c.packets[1]["records"].as_array_mut().unwrap().pop();
    reject(&c, "coverage", Value::Null);
}

#[test]
fn a_bad_last_path_never_reads_the_first_file() {
    let c = Case::new(false);
    for (path, length, code) in [
        ("-", 1, "missing_evidence"),
        ("last", 0, "empty_evidence"),
        ("last", MAX_BYTES as u64 + 1, "byte_limit"),
    ] {
        let mut args = c.args();
        args[10] = path;
        let err = run::<io::Empty>(
            &args,
            &c.src,
            |name| Ok(if name == "last" { length } else { 1 }),
            |_| panic!("read before sizes"),
        )
        .unwrap_err();
        assert_eq!(err["code"], code);
        assert_eq!(err["address"]["function"], 1);
    }
}

#[test]
fn changed_stream_length_is_not_trusted() {
    let c = Case::new(false);
    for (data, code) in [(&b"ab"[..], "truncated"), (&b"abcdef"[..], "byte_limit")] {
        let err = run(
            &c.args(),
            &c.src,
            |_| Ok(3),
            |name| {
                assert_eq!(name, "first");
                Ok(data)
            },
        )
        .unwrap_err();
        assert_eq!(err["code"], code);
        assert_eq!(err["address"]["function"], 0);
    }
}

#[test]
fn aggregate_limit_is_checked_before_reading_any_evidence() {
    let mut src = Text::new();
    for i in 0..17 {
        src.push_str(
            &SOURCE
                .split_once("\n@")
                .unwrap()
                .0
                .replace("fn keep", &format!("fn keep_{i}")),
        );
        src.push_str("\n");
    }
    let file = FilePlan::prepare(&src, Scope::WholeFile).unwrap();
    let whole = pin(&file);
    let pins: List<_> = file
        .selections()
        .map(|s| pin(&direct::statement(s).unwrap()))
        .collect();
    let mut args = List::from(["--approve", whole.as_str()].as_slice());
    for (s, p) in file.selections().zip(&pins) {
        args.push(s.plan().context.owner.declaration.as_str());
        args.push(direct::PROFILE);
        args.push(p.as_str());
    }
    let (_, out) = no_io(args.as_slice(), &src).unwrap();
    let approval = sha256(&out);
    let mut full = List::from(["--replay", whole.as_str(), approval.as_str()].as_slice());
    for triple in args.as_slice()[2..].chunks_exact(3) {
        full.extend(triple.iter().copied());
        full.push("ignored");
    }
    let error = run::<io::Empty>(
        full.as_slice(),
        &src,
        |_| Ok(MAX_BYTES as u64),
        |_| panic!("opened before aggregate budget"),
    )
    .unwrap_err();
    assert_eq!(error["code"], "byte_limit");
    assert_eq!(error["address"]["function"], 16);
}

#[test]
fn a_mixed_file_binds_the_same_source_to_distinct_if_profiles() {
    let mut case = Case::new(false);
    let file = FilePlan::prepare(&case.src, Scope::WholeFile).unwrap();
    let target = branches::path_statement(file.selections().nth(1).unwrap()).unwrap();
    let s = pin(&target);
    let mut args = case.args();
    args[8] = branches::PATH_PROFILE;
    assert_eq!(
        no_io(&args, &case.src).unwrap_err()["code"],
        "statement_mismatch"
    );
    args[9] = &s;
    assert_eq!(
        no_io(&args, &case.src).unwrap_err()["code"],
        "approval_mismatch"
    );
    let (_, bytes) = no_io(
        &[
            "--approve",
            &case.whole,
            "keep",
            direct::PROFILE,
            &case.targets[0],
            "floor_at_zero",
            branches::PATH_PROFILE,
            &s,
        ],
        &case.src,
    )
    .unwrap();
    case.approval = sha256(&bytes).into();
    case.targets[1] = s;
    case.packets[1]["statement_sha256"] = json!(case.targets[1]);
    let run_paths = |case: &Case| {
        let mut args = case.args();
        args[0] = "--replay-detailed";
        args[8] = branches::PATH_PROFILE;
        case.execute(&args)
    };
    assert_eq!(run_paths(&case).unwrap_err()["code"], "selector_mismatch");
    case.packets[1]["records"][0]["arm"] = json!("5:then");
    case.packets[1]["records"][1]["arm"] = json!("5:else");
    assert_eq!(run_paths(&case).unwrap().0, 0);
    case.packets[1]["records"].as_array_mut().unwrap().pop();
    let error = run_paths(&case).unwrap_err();
    assert_eq!(error["first_missing"]["address"]["arm"], "5:else");
    assert!(error.get("functions").is_none());
}

#[test]
fn detailed_path_gaps_distinguish_identical_then_leaves_at_different_depths() {
    let source = r"// x ≤ y
@verify(formal)
fn lesser(x: Int, y: Int) -> Int
    ensures result <= x && result <= y
{ if x < y { x } else { if x <= y { x } else { y } } }";
    let file = FilePlan::prepare(source, Scope::WholeFile).unwrap();
    let whole = pin(&file);
    let plan = &file.plans()[0];
    let leaves = &plan.ensures[0].conjuncts;

    // Independently pin all six goals before producing evidence. The outer
    // then and inner then both return x, respectively on x < y and x = y.
    let row = |a: i64, b: i64, c: i64| json!({"coefficients":[a,b,0],"constant":c});
    let (x, y, zero) = (row(1, 0, 0), row(0, 1, 0), row(0, 0, 0));
    let (lt, ge, le, gt) = (row(1, -1, 1), row(-1, 1, 0), row(1, -1, 0), row(-1, 1, 1));
    let names = ["10:then", "10:else/9:then", "10:else/9:else"];
    let right = json!({"select":10,"arm":"else","guard":ge});
    let arms = json!([
        {"name":names[0],"steps":[{"select":10,"arm":"then","guard":lt}],"definition":x},
        {"name":names[1],"steps":[right,{"select":9,"arm":"then","guard":le}],"definition":x},
        {"name":names[2],"steps":[right,{"select":9,"arm":"else","guard":gt}],"definition":y}
    ]);
    let premises = [json!([lt]), json!([ge, le]), json!([ge, gt])];
    let targets = [[&zero, &zero, &ge], [&le, &le, &zero]];
    let goals: [Value; 6] = std::array::from_fn(|i| {
        let (c, p) = (i / 3, i % 3);
        json!({"arm":names[p],"slot":0,"component":c,"id":leaves[c].id,
            "premises":premises[p],"targets":[targets[c][p]]})
    });
    let profile = branches::PATH_PROFILE;
    let statement = pin(&json!({"profile":profile,"plan_sha256":pin(plan),
        "arithmetic":"mathematical_int","machine_arithmetic":"not_checked",
        "parameters":[["x","Int"],["y","Int"]],"domain":[],"arms":arms,"goals":goals}));
    let (_, approval) = no_io(
        &["--approve", &whole, "lesser", profile, &statement],
        source,
    )
    .unwrap();
    let approved = sha256(&approval);
    let replay = |records: &Value| {
        let packet = json!({"statement_sha256":statement,"domain_inputs":[0,0],"records":records});
        let bytes = serde_json::to_vec(&packet).unwrap();
        run(
            &[
                "--replay-detailed",
                &whole,
                &approved,
                "lesser",
                profile,
                &statement,
                "paths",
            ],
            source,
            |_| Ok(bytes.len() as u64),
            |_| Ok(bytes.as_slice()),
        )
    };
    let proofs = json!([[0], [0, 0], [0, 1], [1], [0, 1], [0, 0]]);
    let records: [Value; 6] = std::array::from_fn(|i| {
        let inputs = [[1, 2], [2, 2], [2, 1]][i % 3];
        json!({"id":leaves[i/3].id,"arm":names[i%3],
            "proof":{"kind":"prove","inputs":inputs,"weights":[proofs[i]]}})
    });
    assert_eq!(replay(&json!(records)).unwrap().0, 0);

    let check_gap = |short: &Value, ordinal: usize| {
        let component = ordinal / 3;
        let formula = ["result <= x", "result <= y"][component];
        let start = source.find(formula).unwrap();
        let error = replay(short).unwrap_err();
        assert_eq!(error["outcome"], "unknown");
        assert_eq!(error["code"], "coverage");
        assert!(error.get("functions").is_none());
        assert_eq!(
            error["first_missing"]["address"],
            json!({
                "function":0,"ordinal":ordinal,"slot":0,"component":component,"id":leaves[component].id,
                "arm":names[ordinal%3],
                "span":{"start":start,"end":start+formula.len(),"sha256":sha256(formula.as_bytes())}
            })
        );
    };

    // Same three paths, in order, in every packet. Only component IDs
    // locate the gap. At either endpoint an entire component is absent.
    for split in 0..=3 {
        let kept = [0usize, 1, 2].map(|p| &records[if p < split { p } else { p + 3 }]);
        check_gap(&json!(kept), split);
    }
    // The same three paths cease to form a subsequence when their IDs
    // switch back to the first component, even without duplicate selectors.
    let crossed = json!([records[0], records[4], records[2]]);
    let error = replay(&crossed).unwrap_err();
    assert_eq!(error["code"], "coverage");
    assert!(error.get("first_missing").is_none());

    for ordinal in [3usize, 4] {
        let mut short = json!(records);
        short.as_array_mut().unwrap().remove(ordinal);
        check_gap(&short, ordinal);

        // A plausible gap followed by a broken parent chain is not a subsequence.
        short[4]["arm"] = json!("10:then/9:else");
        let error = replay(&short).unwrap_err();
        assert_eq!(error["code"], "coverage");
        assert!(error.get("first_missing").is_none());
    }
    // The outer witness satisfies the inner comparison x <= y, but not
    // the required prefix y <= x. This is a row failure, not a missing path.
    let mut crossed = json!(records);
    crossed[4]["proof"]["inputs"] = json!([1, 2]);
    let error = replay(&crossed).unwrap_err();
    assert_eq!(error["code"], "outside_premises");
    assert_eq!(error["address"]["record"], 4);
    assert!(error.get("first_missing").is_none());
}
