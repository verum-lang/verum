//! Independent maps and witnesses for a six-component, two-arm contract.
use super::{Refusal, one};
use serde_json::{Value, json};
use verum_source_proof::{
    guard_intent::plan::{
        difference::affine::entailment::{
            self,
            branches::{self, PROFILE},
        },
        file::{FilePlan, Scope},
    },
    sha256,
};

const SOURCE: &str = r"@verify(formal)
fn contact_residual(need: Int, n: Int, remaining: Int) -> Int
    requires need >= 0 && need <= 1000000 && n >= 0 && n <= 1000000
    requires remaining >= 0 && remaining <= 1000000
    ensures result >= 0 && result <= need
    ensures (need <= n) -> result == 0
    ensures (need > n) -> result + n == need
    ensures (result <= remaining) -> need <= n + remaining
    ensures (need <= n + remaining) -> result <= remaining
{
    if need > n {
        need - n
    } else {
        0
    }
}";

fn plan(source: &str) -> FilePlan {
    FilePlan::prepare(source, Scope::WholeFile).unwrap()
}

fn pin(goal: &Value) -> Value {
    let mut raw = serde_json::to_vec(goal).unwrap();
    raw.push(b'\n');
    json!(sha256(&raw))
}

fn check(file: &FilePlan, packet: &Value) -> Result<Value, Refusal> {
    branches::replay(one(file), &serde_json::to_vec(packet).unwrap())
}

fn certificates(mutant: bool) -> (FilePlan, Value) {
    let file = if mutant {
        plan(&SOURCE.replace("need - n", "need - n - 1"))
    } else {
        plan(SOURCE)
    };
    let goal = branches::statement(one(&file)).unwrap();
    assert_eq!(goal["profile"], PROFILE);
    assert_eq!(goal["domain"].as_array().unwrap().len(), 6);
    assert_eq!(goal["goals"].as_array().unwrap().len(), 12);
    assert_eq!(
        goal["arms"][0]["guard"],
        json!({"coefficients":[-1,1,0,0],"constant":1})
    );
    assert_eq!(
        goal["arms"][1]["guard"],
        json!({"coefficients":[1,-1,0,0],"constant":0})
    );
    let def = if mutant { -1 } else { 0 };
    // Antecedent refers to result, so it changes before checking the target.
    assert_eq!(
        goal["goals"][8]["premises"][7],
        json!({"coefficients":[1,-1,-1,0],"constant":def})
    );

    let mut packet = json!({
        "statement_sha256":pin(&goal),"domain_inputs":[0,0,0],"records":[]
    });
    let prove = |inputs: [i64; 3], weights: Value| json!({"kind":"prove","inputs":inputs,"weights":weights});
    let zero = [0, 0, 0, 0, 0, 0, 0, 0];
    let inactive = json!({"kind":"unreachable","weights":[0,0,0,0,0,0,1,1]});
    let refute = json!({"kind":"refute","inputs":[1,0,0]});
    // Premises are three lower/upper pairs, the arm, then any antecedent.
    let proofs = [
        prove([1, 0, 0], json!([[0, 0, 0, 0, 0, 0, 1]])),
        prove([0, 0, 0], json!([[0, 0, 0, 0, 0, 0, 0]])),
        prove([1, 0, 0], json!([[0, 0, 1, 0, 0, 0, 0]])),
        prove([0, 0, 0], json!([[1, 0, 0, 0, 0, 0, 0]])),
        inactive.clone(),
        prove([0, 0, 0], json!([zero, zero])),
        if mutant {
            refute.clone()
        } else {
            prove([1, 0, 0], json!([zero, zero]))
        },
        inactive,
        if mutant {
            refute
        } else {
            prove([1, 0, 1], json!([[0, 0, 0, 0, 0, 0, 0, 1]]))
        },
        prove([0, 0, 0], json!([[0, 0, 0, 0, 1, 0, 1, 0]])),
        prove([1, 0, 1], json!([[0, 0, 0, 0, 0, 0, 0, 1]])),
        prove([0, 0, 0], json!([[0, 0, 0, 0, 1, 0, 0, 0]])),
    ];
    let order = [(0usize, 0usize), (0, 1), (1, 0), (2, 0), (3, 0), (4, 0)];
    for (i, proof) in proofs.into_iter().enumerate() {
        let (slot, component) = order[i / 2];
        let arm = ["then", "else"][i % 2];
        let id = &one(&file).plan().ensures[slot].conjuncts[component].id;
        let row = &goal["goals"][i];
        assert_eq!(row["slot"], slot);
        assert_eq!(row["component"], component);
        assert_eq!(row["arm"], arm);
        assert_eq!(row["id"], id.as_str());
        packet["records"].as_array_mut().unwrap().push(json!({
            "id":id, "arm":arm, "proof":proof
        }));
    }
    (file, packet)
}

#[test]
fn both_branches_and_the_last_component_replay_even_on_failure() {
    let (file, ok) = certificates(false);
    let (changed, bad) = certificates(true);
    let result = check(&file, &ok).unwrap();
    assert_eq!(result["outcome"], "proved");
    assert_eq!(result["records"][0]["result_decimal"], "1");
    for i in [4usize, 7] {
        assert_eq!(result["records"][i]["outcome"], "unreachable");
        assert!(result["records"][i].get("inputs").is_none());
        assert!(result["records"][i].get("result_decimal").is_none());
    }
    let result = check(&changed, &bad).unwrap();
    assert_eq!(result["outcome"], "refuted");
    for (i, row) in result["records"].as_array().unwrap().iter().enumerate() {
        match i {
            4 | 7 => assert_eq!(row["outcome"], "unreachable"),
            6 | 8 => {
                assert_eq!(row["outcome"], "refuted");
                assert_eq!(row["inputs"], json!([1, 0, 0]));
                assert_eq!(row["result_decimal"], "0");
            }
            _ => assert_eq!(row["outcome"], "proved"),
        }
    }
    assert_eq!(check(&changed, &ok), Err(Refusal("statement_mismatch")));
    let mut short = bad;
    short["records"].as_array_mut().unwrap().pop();
    assert_eq!(check(&changed, &short), Err(Refusal("coverage")));
}

#[test]
fn an_arm_id_or_unchecked_reachability_flag_cannot_establish_the_goal() {
    let (file, ok) = certificates(false);
    let mut moved = ok.clone();
    moved["records"].as_array_mut().unwrap().swap(0, 1);
    assert_eq!(check(&file, &moved), Err(Refusal("selector_mismatch")));
    for (path, value, code) in [
        ("/domain_inputs", json!([0, 0, -1]), "outside_premises"),
        (
            "/records/0/proof/inputs",
            json!([0, 0, 0]),
            "outside_premises",
        ),
        (
            "/records/4/proof/weights/6",
            json!(0),
            "invalid_contradiction",
        ),
        (
            "/records/4/proof/weights",
            json!([0, 0, 0, 0, 0, 0, 0, 0]),
            "invalid_contradiction",
        ),
        (
            "/records/4/proof",
            json!({"kind":"unreachable"}),
            "malformed",
        ),
        (
            "/records/4/proof",
            json!(["unreachable", [0, 0, 0, 0, 0, 0, 1, 1]]),
            "malformed",
        ),
        (
            "/records/0/proof",
            json!({"kind":"refute","inputs":[1,0,0]}),
            "not_a_counterexample",
        ),
        (
            "/records/8/proof/inputs",
            json!([1, 0, 0]),
            "outside_premises",
        ),
        (
            "/records/11/proof/weights/0/4",
            json!(0),
            "invalid_combination",
        ),
    ] {
        let mut p = ok.clone();
        *p.pointer_mut(path).unwrap() = value;
        assert_eq!(check(&file, &p), Err(Refusal(code)), "{path}");
    }
}

#[test]
fn disproving_both_antecedents_does_not_credit_a_vacuous_implication() {
    let file = plan(
        "@verify(formal) fn score(p: Int) -> Int requires p >= 0 \
                    ensures (p < 0) -> result == p { if p > 0 { p } else { 0 } }",
    );
    let goal = branches::statement(one(&file)).unwrap();
    let id = &goal["goals"][0]["id"];
    let dead = json!({"kind":"unreachable","weights":[1,0,1]});
    let p = json!({"statement_sha256":pin(&goal),"domain_inputs":[0],"records":[
        {"id":id,"arm":"then","proof":dead},
        {"id":id,"arm":"else","proof":dead}
    ]});
    assert_eq!(check(&file, &p), Err(Refusal("empty_antecedent")));
}

#[test]
fn direct_and_conditional_profiles_do_not_interpret_each_others_bodies() {
    let conditional = plan(SOURCE);
    assert_eq!(
        entailment::statement(one(&conditional)),
        Err(Refusal("unsupported"))
    );
    let direct = plan(super::SCORE);
    assert_eq!(
        branches::statement(one(&direct)),
        Err(Refusal("unsupported_body"))
    );
    for cmp in ["==", "!="] {
        let f = plan(&SOURCE.replace("if need > n", &format!("if need {cmp} n")));
        assert_eq!(
            branches::statement(one(&f)),
            Err(Refusal("unsupported_guard"))
        );
    }
    let non_affine = plan(&SOURCE.replace("need - n", "need * n"));
    assert_eq!(
        branches::statement(one(&non_affine)),
        Err(Refusal("unsupported"))
    );
}

const CHOICE: &str = r"@verify(formal)
fn score(p: Int) -> Int
    requires p >= 0
    ensures result == 0 || result == p
    ensures (p <= 4) -> (result >= 0 && result >= p && result <= p)
{
    if p > 0 { p } else { 0 }
}";

fn choice(mutant: bool) -> (FilePlan, Value) {
    let file = if mutant {
        plan(&CHOICE.replace("{ p }", "{ p + 1 }"))
    } else {
        plan(CHOICE)
    };
    let goal = branches::statement(one(&file)).unwrap();
    let rows = goal["goals"].as_array().unwrap();
    assert_eq!(rows.len(), 4);
    for row in &rows[..2] {
        assert!(row.get("targets").is_none());
        assert_eq!(row["alternatives"].as_array().unwrap().len(), 2);
        for i in 0usize..2 {
            assert_eq!(row["alternatives"][i].as_array().unwrap().len(), 2);
        }
    }
    for row in &rows[2..] {
        assert!(row.get("alternatives").is_none());
        assert_eq!(row["premises"].as_array().unwrap().len(), 3);
        assert_eq!(row["targets"].as_array().unwrap().len(), 3);
    }
    let choose = |p: i64, index: usize| {
        json!({
            "kind":"choose","inputs":[p],"alternative":index,"weights":[[0,0],[0,0]]
        })
    };
    let bad = json!({"kind":"refute","inputs":[1]});
    let proofs = [
        if mutant { bad.clone() } else { choose(1, 1) },
        choose(0, 0),
        if mutant {
            bad
        } else {
            json!({"kind":"prove","inputs":[1],"weights":[[1,0,0],[0,0,0],[0,0,0]]})
        },
        json!({"kind":"prove","inputs":[0],"weights":[[0,0,0],[0,1,0],[1,0,0]]}),
    ];
    let mut packet = json!({"statement_sha256":pin(&goal),"domain_inputs":[0],"records":[]});
    for (row, proof) in rows.iter().zip(proofs) {
        packet["records"].as_array_mut().unwrap().push(json!({
            "id":row["id"], "arm":row["arm"], "proof":proof
        }));
    }
    (file, packet)
}

#[test]
fn one_whole_disjunct_or_one_joint_counterexample_and_every_conjunct() {
    let (file, ok) = choice(false);
    let result = check(&file, &ok).unwrap();
    assert_eq!(result["outcome"], "proved");
    assert_eq!(result["records"][0]["alternative"], 1);
    assert_eq!(result["records"][1]["alternative"], 0);
    for (path, value, code) in [
        (
            "/records/0/proof/alternative",
            json!(0),
            "invalid_combination",
        ),
        (
            "/records/0/proof/alternative",
            json!(2),
            "invalid_alternative",
        ),
        ("/records/0/proof/weights", json!([[0, 0]]), "target_count"),
        (
            "/records/0/proof",
            json!({"kind":"prove","inputs":[1],"weights":[]}),
            "missing_alternative",
        ),
        // p = 1 falsifies the first equality only.
        (
            "/records/0/proof",
            json!({"kind":"refute","inputs":[1]}),
            "not_a_counterexample",
        ),
        (
            "/records/2/proof/weights",
            json!([[1, 0, 0], [0, 0, 0]]),
            "target_count",
        ),
        ("/records/2/proof/inputs", json!([5]), "outside_premises"),
        (
            "/records/3/proof/weights/1/1",
            json!(0),
            "invalid_combination",
        ),
    ] {
        let mut changed = ok.clone();
        *changed.pointer_mut(path).unwrap() = value;
        assert_eq!(check(&file, &changed), Err(Refusal(code)), "{path}");
    }
    let (changed, bad) = choice(true);
    let report = check(&changed, &bad).unwrap();
    assert_eq!(report["outcome"], "refuted");
    for i in [0usize, 2] {
        assert_eq!(report["records"][i]["outcome"], "refuted");
        assert_eq!(report["records"][i]["result_decimal"], "2");
    }
}

#[test]
fn mixed_outputs_and_disjunctive_hypotheses_are_not_distributed() {
    for source in [
        CHOICE.replace("result == p", "(result == p && p > 0)"),
        CHOICE.replace("(p <= 4)", "(p <= 4 || p > 8)"),
    ] {
        let file = plan(&source);
        assert_eq!(branches::statement(one(&file)), Err(Refusal("unsupported")));
    }
    let direct = plan(&CHOICE.replace("if p > 0 { p } else { 0 }", "p"));
    assert_eq!(
        entailment::statement(one(&direct)),
        Err(Refusal("unsupported"))
    );
}

#[test]
fn contradictions_are_local_to_the_arm_and_the_specialized_antecedent() {
    let file = plan(
        r"@verify(formal)
        fn score(p: Int) -> Int
            requires p >= 0
            ensures (result > 0) -> (result == p || result == 2)
            ensures (result <= 0) -> (result == 1 || result == 2)
        { if p > 0 { p } else { 0 } }",
    );
    let statement = branches::statement(one(&file)).unwrap();
    let plan = one(&file).plan();
    let first = &plan.ensures[0].conjuncts[0].id;
    let second = &plan.ensures[1].conjuncts[0].id;
    // In the first else arm, result > 0 is itself impossible. In the
    // second then arm, only the sum of guard and antecedent contradicts.
    let packet = json!({"statement_sha256":pin(&statement),"domain_inputs":[0],"records":[
        {"id":first,"arm":"then","proof":{"kind":"choose","inputs":[1],
            "alternative":0,"weights":[[0,0,0],[0,0,0]]}},
        {"id":first,"arm":"else","proof":{"kind":"unreachable","weights":[0,0,1]}},
        {"id":second,"arm":"then","proof":{"kind":"unreachable","weights":[0,1,1]}},
        {"id":second,"arm":"else","proof":{"kind":"refute","inputs":[0]}}
    ]});
    let result = check(&file, &packet).unwrap();
    assert_eq!(result["outcome"], "refuted");
    assert_eq!(result["records"][3]["result_decimal"], "0");
    // Keep the destination address and width. Neither certificate can
    // erase the sole counterexample, even under the same ID or same arm.
    for source in [1usize, 2] {
        let mut changed = packet.clone();
        changed["records"][3]["proof"] = packet["records"][source]["proof"].clone();
        assert_eq!(
            check(&file, &changed),
            Err(Refusal("invalid_contradiction"))
        );
    }
    let mut changed = packet.clone();
    changed["records"][3]["id"] = json!(first);
    assert_eq!(check(&file, &changed), Err(Refusal("selector_mismatch")));
    // p = 0 falsifies both comparisons of the second then arm but
    // belongs to the else arm. A refutation must pass its own guard.
    changed = packet.clone();
    changed["records"][2]["proof"] = packet["records"][3]["proof"].clone();
    assert_eq!(check(&file, &changed), Err(Refusal("outside_premises")));
}

#[test]
fn a_choice_cannot_hide_an_unsupported_or_overflowing_sibling() {
    for (source, reason) in [
        (
            CHOICE.replace("result == p", "result != p"),
            "unsupported_comparison",
        ),
        (
            CHOICE.replace("result == p", "result == p * p"),
            "unsupported",
        ),
        // The first equality holds on the then branch. The second
        // disjunct still needs the unrepresentable strict offset.
        (
            CHOICE.replace(
                "result == 0 || result == p",
                "result == p || result > 9223372036854775807",
            ),
            "arithmetic_range",
        ),
        // p - MAX fits, but 1 - (p - MAX) overflows in the else guard.
        (
            CHOICE.replace("if p > 0", "if p <= 9223372036854775807"),
            "arithmetic_range",
        ),
    ] {
        let file = plan(&source);
        assert_eq!(branches::statement(one(&file)), Err(Refusal(reason)));
        assert_eq!(branches::replay(one(&file), b"{}"), Err(Refusal(reason)));
    }
}

#[test]
fn ambiguous_or_excessive_choice_evidence_is_never_credited() {
    let (file, packet) = choice(false);
    let raw = serde_json::to_string(&packet).unwrap();
    for (key, duplicate) in [
        (r#""arm":"then""#, r#""arm":"else","arm":"then""#),
        (r#""alternative":1"#, r#""alternative":0,"alternative":1"#),
    ] {
        let changed = raw.replacen(key, duplicate, 1);
        assert_ne!(raw, changed);
        assert_eq!(
            branches::replay(one(&file), changed.as_bytes()),
            Err(Refusal("malformed"))
        );
    }
    let mut changed = packet.clone();
    changed["records"][0]["proof"]["weights"][0] = json!([i64::MAX, 2]);
    assert_eq!(check(&file, &changed), Err(Refusal("arithmetic_range")));
    let (file, mut refutation) = choice(true);
    refutation["records"][0]["proof"]["alternative"] = json!(0);
    assert_eq!(check(&file, &refutation), Err(Refusal("malformed")));
}

#[test]
fn source_order_precedes_equality_expansion_and_weight_indices() {
    use verum_source_proof::guard_intent::plan::{IntOp, Op};

    let file = plan(
        r"@verify(formal)
        fn score(p: Int) -> Int
            requires p >= 0 && p <= 3
            ensures result == 0 || result >= 2 || result == 1
            ensures (p >= 2 && p < 3) -> (result >= 2 && result < 3)
        { if p > 1 { p } else { 0 } }",
    );
    let plan = one(&file).plan();
    let disjunction = &plan.ensures[0].conjuncts[0];
    let implication = &plan.ensures[1].conjuncts[0];
    // Ignore the tree's association while keeping the physical operator order.
    let ops = disjunction
        .formula
        .postfix
        .iter()
        .filter_map(|&op| match op {
            Op::Integer(IntOp::Constant(_)) => None,
            Op::Integer(cmp) => Some(cmp),
            _ => None,
        });
    assert!(ops.eq([IntOp::Eq, IntOp::Ge, IntOp::Eq]));
    let statement = branches::statement(one(&file)).unwrap();
    let goals = &statement["goals"];
    let row = |a: i64, c: i64| json!({"coefficients":[a,0], "constant":c});
    assert_eq!(
        goals[0]["alternatives"],
        json!([
            [row(1, 0), row(-1, 0)],
            [row(-1, 2)],
            [row(1, -1), row(-1, 1)]
        ])
    );
    assert_eq!(
        goals[2]["premises"],
        json!([row(-1, 0), row(1, -3), row(-1, 2), row(-1, 2), row(1, -2)])
    );
    assert_eq!(goals[2]["targets"], json!([row(-1, 2), row(1, -2)]));
    let packet = json!({"statement_sha256":pin(&statement),"domain_inputs":[0],"records":[
        {"id":disjunction.id,"arm":"then","proof":{"kind":"choose","inputs":[3],
            "alternative":1,"weights":[[0,0,1]]}},
        {"id":disjunction.id,"arm":"else","proof":{"kind":"choose","inputs":[0],
            "alternative":0,"weights":[[0,0,0],[0,0,0]]}},
        {"id":implication.id,"arm":"then","proof":{"kind":"prove","inputs":[2],
            "weights":[[0,0,0,1,0],[0,0,0,0,1]]}},
        {"id":implication.id,"arm":"else","proof":{"kind":"unreachable","weights":[0,0,1,1,0]}}
    ]});
    assert_eq!(check(&file, &packet).unwrap()["outcome"], "proved");
    let mut changed = packet.clone();
    changed["records"][2]["proof"]["weights"]
        .as_array_mut()
        .unwrap()
        .swap(0, 1);
    assert_eq!(check(&file, &changed), Err(Refusal("invalid_combination")));
    // Same coefficient as p < 3, but the domain row p <= 3 is too weak.
    changed = packet;
    changed["records"][2]["proof"]["weights"][1] = json!([0, 1, 0, 0, 0]);
    assert_eq!(check(&file, &changed), Err(Refusal("invalid_combination")));
}

#[test]
fn the_six_residual_components_keep_their_proofs_under_explicit_path_addresses() {
    for (mutated, select) in [(false, 7), (true, 9)] {
        let (file, mut packet) = certificates(mutated);
        let binary = check(&file, &packet).unwrap();
        let statement = branches::path_statement(one(&file)).unwrap();
        packet["statement_sha256"] = pin(&statement);
        for (i, record) in packet["records"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .enumerate()
        {
            let arm = ["then", "else"][i % 2];
            record["arm"] = json!(format!("{select}:{arm}"));
        }
        let result =
            branches::replay_paths(one(&file), &serde_json::to_vec(&packet).unwrap()).unwrap();
        assert_eq!(result["profile"], branches::PATH_PROFILE);
        assert_eq!(
            result["outcome"],
            if mutated { "refuted" } else { "proved" }
        );
        assert_eq!(result["records"].as_array().unwrap().len(), 12);
        for i in 0usize..12 {
            let mut expected = binary["records"][i].clone();
            expected["arm"] = packet["records"][i]["arm"].clone();
            assert_eq!(result["records"][i], expected);
        }
    }
}
