use super::{FilePlan, PROFILE, Refusal, SCORE, Scope, one, packet, sha256, statement};
use serde::Serialize;
use serde_json::{Value, json};
use verum_common::{List, Text};
use verum_proof::admission::MAX_BYTES;
use verum_source_proof::guard_intent::plan::{
    coverage::{
        Approved, Failure, Submission,
        entailment::{Outcome, Receipt, Rejection, Required},
    },
    difference::affine::entailment::branches,
};

const FLOOR: &str = r"@verify(formal)
fn floor_at_zero(x: Int) -> Int
    requires x >= 0
    ensures result >= 0
{ if x < 0 { 0 } else { x } }";

fn pin(value: &impl Serialize) -> Text {
    let mut bytes = serde_json::to_vec(value).unwrap();
    bytes.push(b'\n');
    sha256(&bytes).into()
}

struct Case {
    approved: Approved,
    pins: [Text; 2],
    packets: [Value; 2],
}

impl Case {
    fn new(refuted: bool) -> Self {
        Self::with_floor(refuted, FLOOR)
    }

    fn with_floor(refuted: bool, floor: &str) -> Self {
        let mut source = format!("{SCORE}\n{floor}");
        if refuted {
            source = source.replace("3 * p + p * 2", "0");
        }
        // The consumer derives the full file plan and both targets before
        // constructing evidence. No packet field supplies a receiver pin.
        let file = FilePlan::prepare(&source, Scope::WholeFile).unwrap();
        let approved = Approved::whole(&source, pin(&file).as_str()).unwrap();
        let first = statement(one(&file)).unwrap();
        let second = branches::statement(file.selections().nth(1).unwrap()).unwrap();
        let pins = [pin(&first), pin(&second)];
        let direct = if refuted {
            packet(&first, &[(1, Value::Null), (2, Value::Null)])
        } else {
            packet(&first, &[(1, json!([[5]])), (2, json!([[0], [0]]))])
        };
        let conditional = json!({
            "statement_sha256": pins[1], "domain_inputs":[0],
            "records":[
                {"id":second["goals"][0]["id"],"arm":"then",
                 "proof":{"kind":"unreachable","weights":[1,1]}},
                {"id":second["goals"][1]["id"],"arm":"else",
                 "proof":{"kind":"prove","inputs":[0],"weights":[[1,0]]}}
            ]
        });
        Self {
            approved,
            pins,
            packets: [direct, conditional],
        }
    }

    fn targets(&self) -> [Required<'_>; 2] {
        [
            Required {
                declaration: "score",
                profile: PROFILE,
                statement_sha256: self.pins[0].as_str(),
            },
            Required {
                declaration: "floor_at_zero",
                profile: branches::PROFILE,
                statement_sha256: self.pins[1].as_str(),
            },
        ]
    }

    fn replay(&self) -> Result<Receipt<'_>, Rejection> {
        let review = self.approved.prepare_entailment(&self.targets())?;
        self.submit(|streams| review.replay(streams))
    }

    fn submit<T>(&self, check: impl FnOnce(&[Submission<'_>]) -> T) -> T {
        let bytes = self
            .packets
            .each_ref()
            .map(|p| serde_json::to_vec(p).unwrap());
        check(&[
            Submission {
                target_sha256: self.pins[0].as_str(),
                evidence: Some(&bytes[0]),
            },
            Submission {
                target_sha256: self.pins[1].as_str(),
                evidence: Some(&bytes[1]),
            },
        ])
    }
}

#[test]
fn all_components_and_arms_are_checked_even_after_refutation() {
    for bad in [false, true] {
        let case = Case::new(bad);
        let result = case.replay().unwrap();
        assert_eq!(
            result.outcome,
            if bad {
                Outcome::Refuted
            } else {
                Outcome::Proved
            }
        );
        assert_eq!(result.functions.len(), 2);
        assert_eq!(result.functions[0].declaration, "score");
        assert_eq!(result.functions[1].declaration, "floor_at_zero");
        let first = &result.functions[0].receipt["records"];
        assert_eq!(first[1]["component"], 1);
        assert_eq!(first[1]["outcome"], if bad { "refuted" } else { "proved" });
        let later = &result.functions[1].receipt["records"];
        assert_eq!(later[0]["outcome"], "unreachable");
        assert_eq!(later[1]["outcome"], "proved");
    }
}

#[test]
fn a_nested_minimum_cannot_borrow_the_two_arm_target_even_on_ties() {
    use verum_source_proof::guard_intent::plan::{IntOp, Op};

    let src = r"@verify(formal)
fn lesser(x: Int, y: Int) -> Int
    requires x >= 0
    ensures result <= x && result <= y
    ensures result == x || result == y
{ if x < y { x } else { y } }";
    let file = FilePlan::prepare(src, Scope::WholeFile).unwrap();
    let target = pin(&branches::statement(one(&file)).unwrap());
    let expected = [Required {
        declaration: "lesser",
        profile: branches::PROFILE,
        statement_sha256: target.as_str(),
    }];
    let approved = Approved::whole(src, pin(&file).as_str()).unwrap();
    approved.prepare_entailment(&expected).unwrap();

    // Only the else/else leaf distinguishes these bodies. At x = y = 0
    // it returns 0 or 1. The latter violates all three components.
    for tie in ["y", "y + 1"] {
        let body = format!("else {{ if y < x {{ y }} else {{ {tie} }} }}");
        let nested = src.replace("else { y }", &body);
        let full = FilePlan::prepare(&nested, Scope::WholeFile).unwrap();
        let plan = one(&full).plan();
        assert_eq!(plan.input_domain, one(&file).plan().input_domain);
        let ops = &plan.context.result_equals.postfix;
        assert_eq!(
            ops.iter()
                .filter(|&&op| op == Op::Integer(IntOp::Select))
                .count(),
            2
        );
        let approved = Approved::whole(&nested, pin(&full).as_str()).unwrap();
        assert_eq!(
            approved.prepare_entailment(&expected).err().unwrap(),
            Rejection::Projection(0, Refusal("unsupported"))
        );
    }
}

#[test]
fn only_the_exact_file_and_external_target_order_are_eligible() {
    let src = format!("{SCORE}\n{FLOOR}");
    let selected = FilePlan::prepare(&src, Scope::Only(&["score", "floor_at_zero"])).unwrap();
    assert!(matches!(
        Approved::whole(&src, pin(&selected).as_str()),
        Err(Failure::FilePin)
    ));
    let full = FilePlan::prepare(&src, Scope::WholeFile).unwrap();
    assert!(matches!(
        Approved::whole(&format!("{src}\n"), pin(&full).as_str()),
        Err(Failure::FilePin)
    ));
    let case = Case::new(false);
    let mut required = case.targets();
    let reject = |items: &[Required<'_>]| case.approved.prepare_entailment(items).err().unwrap();
    assert_eq!(reject(&required[..1]), Rejection::Coverage(Failure::Count));
    required.swap(0, 1);
    assert_eq!(
        reject(&required),
        Rejection::Coverage(Failure::DeclarationOrder)
    );
    required.swap(0, 1);
    required[1].declaration = "score";
    assert_eq!(
        reject(&required),
        Rejection::Coverage(Failure::DeclarationOrder)
    );
    let mut required = case.targets();
    required[1].statement_sha256 = case.pins[0].as_str();
    assert_eq!(reject(&required), Rejection::Coverage(Failure::Target(1)));
    let mut required = case.targets();
    required[0].profile = branches::PROFILE;
    assert!(matches!(reject(&required), Rejection::Projection(0, _)));
}

#[test]
fn complete_address_preflight_precedes_the_first_witness() {
    let mut case = Case::new(false);
    case.packets[0]["records"][0]["inputs"] = json!([0]);
    assert_eq!(
        case.replay().unwrap_err(),
        Rejection::Record {
            function: 0,
            ordinal: 0,
            cause: Refusal("outside_premises")
        }
    );
    let rows = case.packets[1]["records"].as_array_mut().unwrap();
    rows.swap(0, 1);
    assert_eq!(
        case.replay().unwrap_err(),
        Rejection::Selector {
            function: 1,
            ordinal: 0
        }
    );
    case.packets[1]["records"][0]["arm"] = json!("then");
    assert_eq!(
        case.replay().unwrap_err(),
        Rejection::Selector {
            function: 1,
            ordinal: 1
        }
    );
    case.packets[1]["records"].as_array_mut().unwrap().pop();
    assert_eq!(case.replay().unwrap_err(), Rejection::BranchCount(1));
}

#[test]
fn the_record_is_derived_from_checked_order_only() {
    for refuted in [false, true] {
        let mut case = Case::new(refuted);
        // An invalid domain witness belongs to the entire function. A bad
        // model on the last branch has the same code but a precise address.
        case.packets[1]["domain_inputs"] = json!([-1]);
        case.packets[1]["records"][1]["proof"] = json!({"kind":"refute","inputs":[-1]});
        assert_eq!(
            case.replay().unwrap_err(),
            Rejection::Replay(1, Refusal("outside_premises"))
        );
        case.packets[1]["domain_inputs"] = json!([0]);
        assert_eq!(
            case.replay().unwrap_err(),
            Rejection::Record {
                function: 1,
                ordinal: 1,
                cause: Refusal("outside_premises")
            }
        );
        // Both a proof and a claimed counterexample in the direct profile
        // must fail at their own model before entering the next function.
        case.packets[0]["records"][1]["inputs"] = json!([0]);
        assert_eq!(
            case.replay().unwrap_err(),
            Rejection::Record {
                function: 0,
                ordinal: 1,
                cause: Refusal("outside_premises")
            }
        );
    }
}

#[test]
fn equal_affine_goals_require_both_source_occurrences_on_each_arm() {
    const FORMULA: &str = "result >= 0";
    for (separator, second) in [(" && ", (0, 1)), ("\n    ensures ", (1, 0))] {
        let floor = FLOOR.replace(FORMULA, &format!("{FORMULA}{separator}{FORMULA}"));
        let source = format!("{SCORE}\n{floor}");
        let file = FilePlan::prepare(&source, Scope::WholeFile).unwrap();
        let selection = file.selections().nth(1).unwrap();
        let plan = selection.plan();
        let statement = branches::statement(selection).unwrap();
        let goals = statement["goals"].as_array().unwrap();
        assert_eq!(goals.len(), 4);
        assert_ne!(goals[0]["id"], goals[2]["id"]);
        for arm in 0..2 {
            assert_eq!(goals[arm]["premises"], goals[arm + 2]["premises"]);
            assert_eq!(goals[arm]["targets"], goals[arm + 2]["targets"]);
        }

        // The same proof works twice. Only the source occurrence changes.
        let mut case = Case::with_floor(false, &floor);
        let packet = case.packets[1]["records"].as_array_mut().unwrap();
        packet.extend_from_within(..);
        for row in &mut packet[2..] {
            row["id"] = goals[2]["id"].clone();
        }
        let complete = packet.clone();
        let review = case.approved.prepare_entailment(&case.targets()).unwrap();
        let result = case.submit(|s| review.replay_detailed(s)).unwrap();
        assert_eq!(
            serde_json::to_value(&result).unwrap(),
            serde_json::to_value(case.replay().unwrap()).unwrap()
        );
        assert_eq!(result.outcome, Outcome::Proved);
        let rows = result.functions[1].receipt["records"].as_array().unwrap();
        assert_eq!(rows.len(), 4);
        let mut starts = source.match_indices(FORMULA);
        for (i, (slot, component)) in [(0usize, 0usize), second].into_iter().enumerate() {
            let leaf = &plan.ensures[slot].conjuncts[component];
            let start = starts.next().unwrap().0;
            assert_eq!(leaf.formula.span.start as usize, start);
            assert_eq!(leaf.formula.span.end as usize, start + FORMULA.len());
            for j in [2 * i, 2 * i + 1] {
                assert_eq!(rows[j]["outcome"], ["unreachable", "proved"][j % 2]);
                for row in [&goals[j], &rows[j]] {
                    assert_eq!(row["slot"], slot);
                    assert_eq!(row["component"], component);
                    assert_eq!(row["id"], leaf.id.as_str());
                    assert_eq!(row["arm"], ["then", "else"][j % 2]);
                }
            }
        }

        // Every proper subset, including empty. The first omitted position
        // is the first zero bit of the mask in source order.
        for mask in 0u8..15 {
            let kept: List<_> = (0usize..4)
                .filter(|i| mask & (1 << i) != 0)
                .map(|i| &complete[i])
                .collect();
            case.packets[1]["records"] = json!(kept);
            let error = case.submit(|s| review.replay_detailed(s)).unwrap_err();
            assert_eq!(error.rejection, Rejection::BranchCount(1));
            let gap = error.first_missing.unwrap();
            let ordinal = mask.trailing_ones() as usize;
            let (slot, component) = [(0, 0), second][ordinal / 2];
            let leaf = &plan.ensures[slot].conjuncts[component];
            assert_eq!((gap.function, gap.ordinal), (1, ordinal));
            assert_eq!((gap.slot, gap.component), (slot, component));
            assert_eq!(gap.id, leaf.id.as_str());
            assert_eq!(gap.span, &leaf.formula.span);
            assert_eq!(gap.arm, Some(["then", "else"][ordinal % 2]));
        }

        // The apparent gap after row zero is ambiguous if the rest of the
        // submitted selectors are reordered, repeated or foreign.
        for tail in [
            json!([complete[0], complete[3], complete[2]]),
            json!([complete[0], complete[2], complete[2]]),
            json!([complete[0], complete[2], {"id":"other","arm":"else"}]),
        ] {
            case.packets[1]["records"] = tail;
            let error = case.submit(|s| review.replay_detailed(s)).unwrap_err();
            assert_eq!(error.rejection, Rejection::BranchCount(1));
            assert_eq!(error.first_missing, None);
        }

        for (ordinal, other) in [(0, &complete[2..]), (2, &complete[..2])] {
            // Losing a whole pair is a coverage failure. Replacing it with
            // the other pair preserves the count but fails at the first ID.
            case.packets[1]["records"] = json!(other);
            assert_eq!(case.replay().unwrap_err(), Rejection::BranchCount(1));
            case.packets[1]["records"] = json!([other[0], other[1], other[0], other[1]]);
            assert_eq!(
                case.replay().unwrap_err(),
                Rejection::Selector {
                    function: 1,
                    ordinal,
                }
            );
        }
    }
}

#[test]
fn only_a_pinned_ordered_subset_can_identify_a_missing_direct_row() {
    let mut case = Case::new(false);
    let review = case.approved.prepare_entailment(&case.targets()).unwrap();
    let rows = case.packets[0]["records"].clone();
    case.packets[0]["records"] = json!([rows[1]]);
    let error = case.submit(|s| review.replay_detailed(s)).unwrap_err();
    assert_eq!(error.rejection, Rejection::BranchCount(0));
    let gap = error.first_missing.unwrap();
    assert_eq!((gap.function, gap.ordinal), (0, 0));
    assert_eq!((gap.slot, gap.component), (0, 0));
    assert_eq!(gap.arm, None);
    assert_eq!(rows[0]["id"], gap.id);

    for (input, rejection) in [
        (
            json!([rows[1], rows[0]]),
            Rejection::Selector {
                function: 0,
                ordinal: 0,
            },
        ),
        (
            json!([rows[0], rows[1], rows[1]]),
            Rejection::BranchCount(0),
        ),
    ] {
        case.packets[0]["records"] = input;
        let error = case.submit(|s| review.replay_detailed(s)).unwrap_err();
        assert_eq!(error.rejection, rejection);
        assert_eq!(error.first_missing, None);
    }
    case.packets[0]["records"] = json!([rows[1]]);
    case.packets[0]["statement_sha256"] = json!("other");
    let error = case.submit(|s| review.replay_detailed(s)).unwrap_err();
    assert_eq!(error.rejection, Rejection::Coverage(Failure::Target(0)));
    assert_eq!(error.first_missing, None);
}

#[test]
fn a_short_stream_never_outranks_pins_duplicate_selectors_or_byte_limits() {
    let mut case = Case::new(false);
    // Address preflight must still precede the first arithmetic witness.
    case.packets[0]["records"][0]["inputs"] = json!([0]);
    case.packets[1]["records"].as_array_mut().unwrap().remove(0);
    let review = case.approved.prepare_entailment(&case.targets()).unwrap();
    let first = serde_json::to_vec(&case.packets[0]).unwrap();
    let inspect = |target: &str, tail: &[u8]| {
        review
            .replay_detailed(&[
                Submission {
                    target_sha256: case.pins[0].as_str(),
                    evidence: Some(&first),
                },
                Submission {
                    target_sha256: target,
                    evidence: Some(tail),
                },
            ])
            .unwrap_err()
    };
    let target = case.pins[1].as_str();
    let packet = &case.packets[1];
    let raw = packet.to_string();
    for (key, duplicate) in [
        (r#""records":"#, r#""record\u0073":[],"records":"#),
        (r#""id":"#, r#""\u0069d":"other","id":"#),
        (r#""arm":"#, r#""a\u0072m":"then","arm":"#),
        (
            r#""statement_sha256":"#,
            r#""statement_sha25\u0036":"other","statement_sha256":"#,
        ),
    ] {
        let changed = raw.replacen(key, duplicate, 1);
        assert_ne!(changed, raw);
        assert_eq!(&serde_json::from_str::<Value>(&changed).unwrap(), packet);
        let error = inspect(target, changed.as_bytes());
        assert_eq!(error.rejection, Rejection::Malformed(1));
        assert_eq!(error.first_missing, None);
    }

    let mut changed = packet.clone();
    changed["records"][0]["id"] = case.packets[0]["records"][0]["id"].clone();
    for external in [true, false] {
        let other = case.pins[0].as_str();
        if !external {
            changed["statement_sha256"] = json!(other);
        }
        let error = inspect(
            if external { other } else { target },
            &serde_json::to_vec(&changed).unwrap(),
        );
        assert_eq!(error.rejection, Rejection::Coverage(Failure::Target(1)));
        assert_eq!(error.first_missing, None);
    }

    let mut bytes = raw.into_bytes();
    bytes.resize(MAX_BYTES, b' ');
    let error = inspect(target, &bytes);
    assert_eq!(error.rejection, Rejection::BranchCount(1));
    assert_eq!(error.first_missing.unwrap().arm, Some("then"));
    bytes.push(b' ');
    let error = inspect(target, &bytes);
    assert_eq!(error.rejection, Rejection::Coverage(Failure::Limit));
    assert_eq!(error.first_missing, None);
}

#[test]
fn choices_and_contradictions_keep_their_own_checked_addresses() {
    let floor = FLOOR.replace("result >= 0", "result == 0 || result == x");
    let mut case = Case::with_floor(false, &floor);
    case.packets[1]["records"][1]["proof"] = json!({
        "kind":"choose","inputs":[0],"alternative":1,"weights":[[0,0],[0,0]]
    });
    assert_eq!(case.replay().unwrap().outcome, Outcome::Proved);
    case.packets[1]["records"][1]["proof"]["inputs"] = json!([-1]);
    assert_eq!(
        case.replay().unwrap_err(),
        Rejection::Record {
            function: 1,
            ordinal: 1,
            cause: Refusal("outside_premises")
        }
    );
    case.packets[1]["records"][0]["proof"]["weights"] = json!([0, 0]);
    assert_eq!(
        case.replay().unwrap_err(),
        Rejection::Record {
            function: 1,
            ordinal: 0,
            cause: Refusal("invalid_contradiction")
        }
    );
}

#[test]
fn equal_values_in_two_declarations_cannot_exchange_choice_proofs() {
    let source = r"@verify(formal)
fn clamp_left(x: Int) -> Int
    ensures result == 0 || result == x
{ if x < 0 { 0 } else { x } }

@verify(formal)
fn clamp_right(x: Int) -> Int
    ensures result == x || result == 0
{ if x < 0 { 0 } else { x } }";
    let file = FilePlan::prepare(source, Scope::WholeFile).unwrap();
    let owner = Approved::whole(source, pin(&file).as_str()).unwrap();
    let pins: List<_> = file
        .selections()
        .map(|s| pin(&branches::statement(s).unwrap()))
        .collect();
    let targets = [0usize, 1].map(|i| Required {
        declaration: ["clamp_left", "clamp_right"][i],
        profile: branches::PROFILE,
        statement_sha256: pins[i].as_str(),
    });
    let review = owner.prepare_entailment(&targets).unwrap();
    let [left, right] = [0usize, 1].map(|i| {
        let id = &file.plans()[i].ensures[0].conjuncts[0].id;
        let choose = |x: i64, alternative: usize| {
            json!({
                "kind":"choose", "inputs":[x], "alternative":alternative, "weights":[[0],[0]]
            })
        };
        json!({"statement_sha256":pins[i],"domain_inputs":[0],"records":[
            {"id":id,"arm":"then","proof":choose(-1, i)},
            {"id":id,"arm":"else","proof":choose(0, 1-i)}
        ]})
    });
    let replay = |tail: &Value| {
        let bytes = [&left, tail].map(|packet| serde_json::to_vec(packet).unwrap());
        review.replay_detailed(&[0usize, 1].map(|i| Submission {
            target_sha256: &pins[i],
            evidence: Some(&bytes[i]),
        }))
    };
    let result = replay(&right).unwrap();
    assert_eq!(result.outcome, Outcome::Proved);
    let [a, b] = [0usize, 1].map(|i| &result.functions[i].receipt["records"]);
    for j in 0usize..2 {
        assert_ne!(a[j]["id"], b[j]["id"]);
        assert_eq!(a[j]["result_decimal"], "0");
        assert_eq!(a[j]["result_decimal"], b[j]["result_decimal"]);
        assert_eq!(a[j]["alternative"], j);
        assert_eq!(b[j]["alternative"], 1 - j);
    }

    // First replace the packet, then restore just the receiver's statement.
    let reject = |tail: &Value, cause: Rejection| {
        let error = replay(tail).unwrap_err();
        assert_eq!(error.rejection, cause);
        assert_eq!(error.first_missing, None);
    };
    reject(&left, Rejection::Coverage(Failure::Target(1)));
    let mut moved = left.clone();
    moved["statement_sha256"] = right["statement_sha256"].clone();
    reject(
        &moved,
        Rejection::Selector {
            function: 1,
            ordinal: 0,
        },
    );

    // With both IDs restored, the wrong equality still holds at the supplied
    // x = 0. It fails elsewhere on the same arm, for example at x = 1.
    let mut wrong = right.clone();
    wrong["records"][1]["proof"] = left["records"][1]["proof"].clone();
    reject(
        &wrong,
        Rejection::Record {
            function: 1,
            ordinal: 1,
            cause: Refusal("invalid_combination"),
        },
    );
    assert_eq!(
        serde_json::to_value(replay(&right).unwrap()).unwrap(),
        serde_json::to_value(result).unwrap()
    );
}

#[test]
fn partial_mixed_or_failed_packets_never_issue_a_file_result() {
    let mut case = Case::new(true);
    let other = Case::new(false);
    // The unchanged second function belongs to a different complete source.
    let saved = std::mem::replace(&mut case.packets[1], other.packets[1].clone());
    assert_eq!(
        case.replay().unwrap_err(),
        Rejection::Coverage(Failure::Target(1))
    );
    case.packets[1] = saved;
    case.packets[1]["records"][1]["proof"]["inputs"] = json!([-1]);
    assert_eq!(
        case.replay().unwrap_err(),
        Rejection::Record {
            function: 1,
            ordinal: 1,
            cause: Refusal("outside_premises")
        }
    );
    let review = case.approved.prepare_entailment(&case.targets()).unwrap();
    let first = serde_json::to_vec(&case.packets[0]).unwrap();
    let mut input = [
        Submission {
            target_sha256: case.pins[0].as_str(),
            evidence: Some(&first),
        },
        Submission {
            target_sha256: case.pins[1].as_str(),
            evidence: None,
        },
    ];
    assert_eq!(
        review.replay(&input[..1]).unwrap_err(),
        Rejection::Coverage(Failure::Count)
    );
    assert_eq!(review.replay(&input).unwrap_err(), Rejection::Missing(1));
    input[1].target_sha256 = case.pins[0].as_str();
    assert_eq!(
        review.replay(&input).unwrap_err(),
        Rejection::Coverage(Failure::Target(1))
    );
}

#[test]
fn preflight_never_normalizes_duplicate_evidence_keys() {
    let case = Case::new(false);
    let review = case.approved.prepare_entailment(&case.targets()).unwrap();
    let first = serde_json::to_vec(&case.packets[0]).unwrap();
    let tail = case.packets[1].to_string().replacen(
        "\"domain_inputs\":[0]",
        "\"domain_inputs\":[1],\"domain_inputs\":[0]",
        1,
    );
    let result = review.replay(&[
        Submission {
            target_sha256: case.pins[0].as_str(),
            evidence: Some(&first),
        },
        Submission {
            target_sha256: case.pins[1].as_str(),
            evidence: Some(tail.as_bytes()),
        },
    ]);
    assert_eq!(
        result.unwrap_err(),
        Rejection::Replay(1, Refusal("malformed"))
    );
}

#[test]
fn positional_headers_and_addresses_never_reach_arithmetic() {
    let mut case = Case::new(false);
    // An input satisfying p >= 1 but a zero weight cannot prove 5*p > 0.
    case.packets[0]["records"][0]["proof"] = json!([[0]]);
    assert_eq!(
        case.replay().unwrap_err(),
        Rejection::Record {
            function: 0,
            ordinal: 0,
            cause: Refusal("invalid_combination")
        }
    );
    let tail = case.packets[1].clone();
    // Exact field order and valid selectors would pass a positional
    // deserialization of the projected Header and Address structs.
    case.packets[1] = json!([tail["statement_sha256"], tail["records"]]);
    assert_eq!(case.replay().unwrap_err(), Rejection::Malformed(1));
    for i in 0usize..2 {
        let row = &tail["records"][i];
        case.packets[1] = tail.clone();
        case.packets[1]["records"][i] = json!([row["id"], row["arm"]]);
        assert_eq!(case.replay().unwrap_err(), Rejection::Malformed(1));
    }
    case.packets[1] = tail;
    let id = case.packets[0]["records"][1]["id"].clone();
    case.packets[0]["records"][1] = json!([id]);
    assert_eq!(case.replay().unwrap_err(), Rejection::Malformed(0));
}

#[test]
fn duplicate_escaped_selectors_are_visible_before_the_first_witness() {
    let mut case = Case::new(false);
    case.packets[0]["records"][0]["proof"] = json!([[0]]);
    let review = case.approved.prepare_entailment(&case.targets()).unwrap();
    let first = serde_json::to_vec(&case.packets[0]).unwrap();
    let tail = case.packets[1].to_string();
    for changed in [
        tail.replacen("\"records\":", r#""record\u0073":[],"records":"#, 1),
        tail.replacen("\"id\":", r#""i\u0064":"old","id":"#, 1),
    ] {
        // Passing through a JSON value would silently erase this duplicate.
        assert_eq!(
            serde_json::from_str::<Value>(&changed).unwrap(),
            case.packets[1]
        );
        let submitted = [
            Submission {
                target_sha256: case.pins[0].as_str(),
                evidence: Some(&first),
            },
            Submission {
                target_sha256: case.pins[1].as_str(),
                evidence: Some(changed.as_bytes()),
            },
        ];
        assert_eq!(
            review.replay(&submitted).unwrap_err(),
            Rejection::Malformed(1)
        );
    }
}

#[test]
fn omitted_direct_arm_is_distinct_from_null_and_a_missing_conditional_arm() {
    let mut case = Case::new(false);
    case.replay().unwrap();
    case.packets[0]["records"][0]["arm"] = Value::Null;
    assert_eq!(case.replay().unwrap_err(), Rejection::Malformed(0));
    case.packets[0]["records"][0]
        .as_object_mut()
        .unwrap()
        .remove("arm");
    // A bad witness in function 0 would be reached before either error if
    // the structural pass skipped the second function.
    case.packets[0]["records"][0]["inputs"] = json!([0]);
    case.packets[1]["records"][1]["arm"] = Value::Null;
    assert_eq!(case.replay().unwrap_err(), Rejection::Malformed(1));
    case.packets[1]["records"][1]
        .as_object_mut()
        .unwrap()
        .remove("arm");
    assert_eq!(
        case.replay().unwrap_err(),
        Rejection::Selector {
            function: 1,
            ordinal: 1
        }
    );
}

#[test]
fn no_empty_or_partial_inventory_returns_a_receipt() {
    for refuted in [false, true] {
        let case = Case::new(refuted);
        assert!(matches!(
            case.approved.prepare_entailment(&[]),
            Err(Rejection::Coverage(Failure::Count))
        ));
        let review = case.approved.prepare_entailment(&case.targets()).unwrap();
        assert_eq!(
            review.replay(&[]).unwrap_err(),
            Rejection::Coverage(Failure::Count)
        );
        let bytes = case
            .packets
            .each_ref()
            .map(|p| serde_json::to_vec(p).unwrap());
        for mask in 0u8..4 {
            let submitted = [0, 1].map(|i| Submission {
                target_sha256: case.pins[i].as_str(),
                evidence: (mask & (1 << i) != 0).then_some(bytes[i].as_slice()),
            });
            match mask {
                0 | 2 => assert_eq!(
                    review.replay(&submitted).unwrap_err(),
                    Rejection::Missing(0)
                ),
                1 => assert_eq!(
                    review.replay(&submitted).unwrap_err(),
                    Rejection::Missing(1)
                ),
                _ => assert_eq!(review.replay(&submitted).unwrap().functions.len(), 2),
            }
        }
    }
    // Every strict subset of the four evidence rows, including no rows.
    for refuted in [false, true] {
        let mut case = Case::new(refuted);
        let complete = case.packets.clone();
        for mask in 0u8..15 {
            for (i, original) in complete.iter().enumerate() {
                let kept: List<_> = (0usize..2)
                    .filter(|&j| mask & (1 << (2 * i + j)) != 0)
                    .map(|j| &original["records"][j])
                    .collect();
                case.packets[i]["records"] = json!(kept);
            }
            let first_gap = if mask & 3 == 3 { 1 } else { 0 };
            assert_eq!(
                case.replay().unwrap_err(),
                Rejection::BranchCount(first_gap)
            );
        }
    }
}

#[test]
fn a_full_but_vacuous_tail_cannot_complete_an_earlier_refutation() {
    let floor = FLOOR.replace("ensures result", "ensures (x < 0) -> result");
    let mut case = Case::with_floor(true, &floor);
    // Domain x >= 0. The guard x < 0 is impossible on then. On else
    // the local hypothesis x < 0 contradicts the domain independently.
    for (i, weights) in [[1, 1, 0], [1, 0, 1]].into_iter().enumerate() {
        case.packets[1]["records"][i]["proof"] = json!({"kind":"unreachable","weights":weights});
    }
    assert_eq!(
        case.replay().unwrap_err(),
        Rejection::Replay(1, Refusal("empty_antecedent"))
    );
}

#[test]
fn exact_input_budget_counts_raw_bytes_and_checks_the_tail_first() {
    let case = Case::new(false);
    let review = case.approved.prepare_entailment(&case.targets()).unwrap();
    let first = serde_json::to_vec(&case.packets[0]).unwrap();
    let mut second = serde_json::to_vec(&case.packets[1]).unwrap();
    second.resize(MAX_BYTES, b' ');
    let submit = |second: &[u8]| {
        review.replay(&[
            Submission {
                target_sha256: case.pins[0].as_str(),
                evidence: Some(&first),
            },
            Submission {
                target_sha256: case.pins[1].as_str(),
                evidence: Some(second),
            },
        ])
    };
    let result = submit(&second).unwrap();
    assert_eq!(
        result.functions[1].receipt["evidence_sha256"],
        sha256(&second)
    );
    second.push(b' ');
    assert_eq!(
        submit(&second).unwrap_err(),
        Rejection::Coverage(Failure::Limit)
    );
}

#[test]
fn aggregate_bytes_are_charged_before_any_packet_is_decoded() {
    let mut source = Text::new();
    for i in 0..17 {
        source.push_str(&SCORE.replace("fn score", &format!("fn score_{i}")));
        source.push_str("\n");
    }
    let plan = FilePlan::prepare(&source, Scope::WholeFile).unwrap();
    let approved = Approved::whole(&source, pin(&plan).as_str()).unwrap();
    let pins: List<_> = plan
        .selections()
        .map(|s| pin(&statement(s).unwrap()))
        .collect();
    let required: List<_> = plan
        .selections()
        .zip(pins.iter())
        .map(|(s, p)| Required {
            declaration: &s.plan().context.owner.declaration,
            profile: PROFILE,
            statement_sha256: p.as_str(),
        })
        .collect();
    let review = approved.prepare_entailment(required.as_slice()).unwrap();
    // One shared block avoids allocating 17 MiB in the test itself.
    let mut block = List::new();
    block.resize(MAX_BYTES, b' ');
    let mut submitted: List<_> = pins
        .iter()
        .map(|p| Submission {
            target_sha256: p.as_str(),
            evidence: Some(block.as_slice()),
        })
        .collect();
    submitted[16].evidence = Some(&block.as_slice()[..1]);
    assert_eq!(
        review.replay(submitted.as_slice()).unwrap_err(),
        Rejection::Coverage(Failure::Limit)
    );
    submitted[16].evidence = Some(&[]);
    assert_eq!(
        review.replay(submitted.as_slice()).unwrap_err(),
        Rejection::Malformed(0)
    );
}

#[test]
fn complete_receipt_reproduces_both_profiles_and_all_ordered_rows() {
    let src = format!("{SCORE}\n{FLOOR}");
    let file = FilePlan::prepare(&src, Scope::WholeFile).unwrap();
    let case = Case::new(false);
    let result = case.replay().unwrap();
    assert_eq!(
        result.profile,
        verum_source_proof::guard_intent::plan::coverage::entailment::PROFILE
    );
    assert_eq!(result.source_sha256, sha256(src.as_bytes()));
    assert_eq!(result.file_plan_sha256, pin(&file).as_str());
    assert_eq!(result.arithmetic, "mathematical_int");
    assert_eq!(result.machine_arithmetic, "not_checked");
    assert_eq!(result.functions.len(), file.plans().len());
    for (i, (selection, func)) in file.selections().zip(result.functions.iter()).enumerate() {
        let plan = selection.plan();
        let original = serde_json::to_vec(&case.packets[i]).unwrap();
        let single = if i == 0 {
            super::replay(selection, &original)
        } else {
            branches::replay(selection, &original)
        }
        .unwrap();
        assert_eq!(func.declaration, plan.context.owner.declaration.as_str());
        assert_eq!(func.plan_sha256, pin(plan));
        assert_eq!(func.domain_id, plan.input_domain.id.as_str());
        assert_eq!(func.receipt, single);
        assert_eq!(func.receipt["profile"], case.targets()[i].profile);
        assert_eq!(func.receipt["statement_sha256"], case.pins[i].as_str());
        assert_eq!(func.receipt["arithmetic"], result.arithmetic);
        assert_eq!(
            func.receipt["machine_arithmetic"],
            result.machine_arithmetic
        );
        let rows = func.receipt["records"].as_array().unwrap();
        assert_eq!(rows.len(), 2);
        for (j, row) in rows.iter().enumerate() {
            let component = if i == 0 { j } else { 0 };
            assert_eq!(row["slot"], 0);
            assert_eq!(row["component"], component);
            assert_eq!(row["id"], plan.ensures[0].conjuncts[component].id.as_str());
            if i == 0 {
                assert!(row.get("arm").is_none());
            } else {
                assert_eq!(row["arm"], ["then", "else"][j]);
            }
        }
    }
}
