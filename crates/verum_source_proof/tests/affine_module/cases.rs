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
        let src: Text = if bad {
            SOURCE.replacen("{ x }", "{ 0 }", 1).into()
        } else {
            SOURCE.into()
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
        let (code, out) = c.execute(&c.args()).unwrap();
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

            // A real statement for the other file takes precedence over
            // the tempting gap, even when the second function is unchanged.
            assert_ne!(c.targets[i], other.targets[i]);
            c.packets[i]["statement_sha256"] = json!(other.targets[i]);
            let mismatch = inspect(&c).unwrap_err();
            assert_eq!(mismatch.rejection, Rejection::Coverage(Failure::Target(i)));
            assert_eq!(mismatch.first_missing, None);
            let cli = c.execute(&c.args()).unwrap_err();
            assert_eq!(cli, reject(mismatch.rejection));
            assert_eq!(cli["outcome"], "unknown");
            assert_eq!(cli["code"], "statement_mismatch");
            assert!(cli.get("functions").is_none());
            c.packets[i] = saved;
        }
    }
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
