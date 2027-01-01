//! Whole-domain entailment is checked separately from plan construction.
#[path = "affine_entailment/branches.rs"]
mod branches;
#[path = "affine_entailment/module.rs"]
mod module;
#[path = "affine_entailment/paths.rs"]
mod paths;

use serde_json::{Value, json};
use verum_source_proof::{
    guard_intent::plan::{
        difference::affine::entailment::{PROFILE, Refusal, replay, statement},
        file::{FilePlan, Scope, Selection},
    },
    sha256,
};

const SCORE: &str = r"@verify(formal)
fn score(p: Int) -> Int
    requires p >= 1
    ensures result > 0 && result == 5 * p
{
    3 * p + p * 2
}";

fn selected(source: &str) -> FilePlan {
    FilePlan::prepare(source, Scope::Only(&["score"])).unwrap()
}

fn one(file: &FilePlan) -> Selection<'_> {
    file.selections().next().unwrap()
}

fn packet(goal: &Value, rows: &[(i64, Value)]) -> Value {
    let mut bytes = serde_json::to_vec(goal).unwrap();
    bytes.push(b'\n');
    let mut out = json!({"statement_sha256":sha256(&bytes), "records":[]});
    let goals = goal["goals"].as_array().unwrap();
    assert_eq!(goals.len(), rows.len());
    for (target, (x, proof)) in goals.iter().zip(rows) {
        out["records"].as_array_mut().unwrap().push(json!({
            "id":target["id"], "inputs":[x], "proof":proof
        }));
    }
    out
}

fn check(file: &FilePlan, value: &Value) -> Result<Value, Refusal> {
    replay(one(file), &serde_json::to_vec(value).unwrap())
}

#[test]
fn either_side_may_be_constant_and_both_equality_rows_must_hold() {
    let file = selected(SCORE);
    let goal = statement(one(&file)).unwrap();
    assert_eq!(goal["profile"], PROFILE);
    assert_eq!(goal["arithmetic"], "mathematical_int");
    assert_eq!(goal["machine_arithmetic"], "not_checked");
    assert_eq!(
        goal["definition"],
        json!({"coefficients":[5,0],"constant":0})
    );
    let first = &goal["goals"][0];
    assert_eq!(
        first["premises"],
        json!([{"coefficients":[-1,0],"constant":1}])
    );
    assert_eq!(
        first["targets"],
        json!([{"coefficients":[-5,0],"constant":1}])
    );
    assert_eq!(goal["goals"][1]["component"], 1);
    assert_eq!(goal["goals"][1]["targets"].as_array().unwrap().len(), 2);

    // 5 * (1 - p) <= 0 entails 1 - 5p <= 0. Equality reduces to two zeros.
    let p = packet(&goal, &[(1, json!([[5]])), (2, json!([[0], [0]]))]);
    let report = check(&file, &p).unwrap();
    assert_eq!(report["outcome"], "proved");
    assert_eq!(report["records"][1]["result_decimal"], "10");
    for (index, proof, code) in [
        (0usize, json!([[4]]), "invalid_combination"),
        (0, json!([[]]), "weight_count"),
        (0, json!([[-1]]), "malformed"),
        (0, Value::Null, "not_a_counterexample"),
        (1, json!([[0]]), "target_count"),
        (1, json!([[0], [1]]), "invalid_combination"),
    ] {
        let mut changed = p.clone();
        changed["records"][index]["proof"] = proof;
        assert_eq!(check(&file, &changed), Err(Refusal(code)));
    }
}

#[test]
fn a_weaker_constant_cannot_prove_a_stronger_bound_or_skip_a_later_goal() {
    let source = SCORE.replace("result > 0", "result >= 6");
    let file = selected(&source);
    let goal = statement(one(&file)).unwrap();
    let mut p = packet(&goal, &[(1, json!([[5]])), (1, json!([[0], [0]]))]);
    // Same coefficients, but the weighted constant is 5 and the target needs 6.
    assert_eq!(check(&file, &p), Err(Refusal("invalid_combination")));
    p["records"][0]["proof"] = Value::Null;
    let report = check(&file, &p).unwrap();
    assert_eq!(report["outcome"], "refuted");
    assert_eq!(report["records"][0]["outcome"], "refuted");
    assert_eq!(report["records"][0]["result_decimal"], "5");
    assert_eq!(report["records"][1]["outcome"], "proved");

    let mut no_proof = p.clone();
    no_proof["records"][0]
        .as_object_mut()
        .unwrap()
        .remove("proof");
    assert_eq!(check(&file, &no_proof), Err(Refusal("malformed")));
    p["records"][1]["proof"] = json!([[0], [1]]);
    assert_eq!(check(&file, &p), Err(Refusal("invalid_combination")));
    p["records"].as_array_mut().unwrap().pop();
    assert_eq!(check(&file, &p), Err(Refusal("coverage")));
}

#[test]
fn a_large_magnitude_cannot_manufacture_a_domain_witness() {
    use verum_source_proof::guard_intent::{Error, plan::build_integer};

    const SOURCE: &str = r"@verify(formal)
fn score(p: Int) -> Int
    requires p >= 0 - 1 && p <= 0
    ensures result == p
{ p }";
    // The real negative lower bound admits zero, even with a zero-weight proof.
    let file = selected(SOURCE);
    let goal = statement(one(&file)).unwrap();
    let proof = packet(&goal, &[(0, json!([[0, 0], [0, 0]]))]);
    assert_eq!(check(&file, &proof).unwrap()["outcome"], "proved");

    // Both magnitudes have the bits of -1 in the parser's i128 field.
    // Accepting that value would silently turn an empty interval into [-1, 0].
    for magnitude in [
        "340282366920938463463374607431768211455",
        "0xffffffffffffffffffffffffffffffff",
    ] {
        for source in [
            SOURCE.replace("0 - 1", magnitude),
            SOURCE.replace("result == p", &format!("result >= {magnitude}")),
            SOURCE.replace("{ p }", &format!("{{ p * {magnitude} }}")),
            // In the body, the same mistake could prove a false inequality.
            SOURCE
                .replace("result == p", "result <= 0")
                .replace("{ p }", &format!("{{ {magnitude} }}")),
        ] {
            assert_eq!(build_integer(&source, "score"), Err(Error::Unsupported));
            assert!(matches!(
                FilePlan::prepare(&source, Scope::WholeFile),
                Err(Error::Unsupported)
            ));
        }
    }
}

#[test]
fn each_implication_needs_a_witness_even_when_its_target_is_an_identity() {
    for clauses in [
        "requires p >= 1 && p <= 0 ensures result == p",
        "requires p >= 1 ensures (p < 1) -> result == p",
    ] {
        let source = format!("@verify(formal) fn score(p: Int) -> Int {clauses} {{ p }}");
        let file = selected(&source);
        let goal = statement(one(&file)).unwrap();
        assert_eq!(goal["goals"][0]["premises"].as_array().unwrap().len(), 2);
        for proof in [json!([[0, 0], [0, 0]]), Value::Null] {
            let p = packet(&goal, &[(1, proof)]);
            assert_eq!(check(&file, &p), Err(Refusal("outside_premises")));
        }
    }
}

#[test]
fn nonlinear_products_refuse_even_under_a_singleton_domain() {
    for source in [
        SCORE.replace("3 * p + p * 2", "p * p"),
        SCORE.replace("5 * p", "result * p"),
    ] {
        let file = selected(&source.replace("requires p >= 1", "requires p == 1"));
        assert_eq!(statement(one(&file)), Err(Refusal("unsupported")));
        assert_eq!(replay(one(&file), b"{}"), Err(Refusal("unsupported")));
    }
}

#[test]
fn coefficient_and_certificate_limits_never_wrap() {
    let large = SCORE.replace("3 * p + p * 2", "4000000000 * (4000000000 * p)");
    let file = selected(&large);
    assert_eq!(statement(one(&file)), Err(Refusal("arithmetic_range")));

    let file = selected(&SCORE.replace("requires p >= 1", "requires p >= 2"));
    let goal = statement(one(&file)).unwrap();
    // The first weight fits i64 but overflows the product with constant 2.
    // The second cannot be represented by the signed accumulator at all.
    for proof in [json!([[i64::MAX]]), json!([[u64::MAX]])] {
        let p = packet(&goal, &[(2, proof), (2, json!([[0], [0]]))]);
        assert_eq!(check(&file, &p), Err(Refusal("arithmetic_range")));
    }
}

#[test]
fn positional_arrays_cannot_stand_in_for_an_object_with_explicit_proof() {
    let file = selected(&SCORE.replace("result > 0", "result >= 6"));
    let goal = statement(one(&file)).unwrap();
    let p = packet(&goal, &[(1, Value::Null), (1, json!([[0], [0]]))]);
    assert_eq!(check(&file, &p).unwrap()["outcome"], "refuted");
    let raw = serde_json::to_string(&p).unwrap();
    let duplicate = raw.replacen(r#""proof":null"#, r#""proof":null,"proof":null"#, 1);
    assert_ne!(raw, duplicate);
    assert_eq!(
        replay(one(&file), duplicate.as_bytes()),
        Err(Refusal("malformed"))
    );
    let positional_packet = json!([p["statement_sha256"], p["records"]]);
    assert_eq!(check(&file, &positional_packet), Err(Refusal("malformed")));
    let mut changed = p.clone();
    let entry = &p["records"][0];
    changed["records"][0] = json!([entry["id"], entry["inputs"], entry["proof"]]);
    assert_eq!(check(&file, &changed), Err(Refusal("malformed")));
}

#[test]
fn direct_affine_premises_preserve_argument_and_weight_order() {
    let source = r"@verify(formal)
    fn score(a: Int, b: Int, c: Int, d: Int) -> Int
        requires d >= 0 && d <= 2 * c
        requires 2 * c - d <= a - b
        ensures result >= 0 && result <= a - b
    { (a - 2 * c) - (b - d) }";
    let file = selected(source);
    let goal = statement(one(&file)).unwrap();
    let row = |a: [i64; 5]| json!({"coefficients":a,"constant":0});
    let domain = json!([
        row([0, 0, 0, -1, 0]),
        row([0, 0, -2, 1, 0]),
        row([-1, 1, 2, -1, 0])
    ]);
    assert_eq!(goal["definition"], row([1, -1, -2, 1, 0]));
    for i in 0usize..2 {
        assert_eq!(goal["goals"][i]["premises"], domain);
        assert_eq!(goal["goals"][i]["targets"], json!([domain[2 - i]]));
    }
    let ids = &one(&file).plan().ensures[0].conjuncts;
    let mut line = serde_json::to_vec(&goal).unwrap();
    line.push(b'\n');
    let packet = json!({"statement_sha256":sha256(&line),"records":[
        {"id":ids[0].id,"inputs":[3,0,1,0],"proof":[[0,0,1]]},
        {"id":ids[1].id,"inputs":[3,0,2,1],"proof":[[0,1,0]]}
    ]});
    let result = check(&file, &packet).unwrap();
    assert_eq!(result["outcome"], "proved");
    assert_eq!(result["records"][0]["result_decimal"], "1");
    assert_eq!(result["records"][1]["result_decimal"], "0");
    for (path, value, code) in [
        ("/records/0/inputs", json!([3, 0, 1]), "model_width"),
        ("/records/0/inputs", json!([3, 0, 1, 0, 1]), "model_width"),
        ("/records/0/inputs", json!([3, 0, 0, 1]), "outside_premises"),
        ("/records/1/inputs", json!([3, 0, 2, 0]), "outside_premises"),
        (
            "/records/0/proof/0",
            json!([0, 1, 0]),
            "invalid_combination",
        ),
        ("/records/1/proof/0", json!([0, 1]), "weight_count"),
        ("/records/1/proof/0", json!([0, 1, 0, 0]), "weight_count"),
    ] {
        let mut changed = packet.clone();
        *changed.pointer_mut(path).unwrap() = value;
        assert_eq!(check(&file, &changed), Err(Refusal(code)), "{path}");
    }
    let nonlinear = selected(&source.replace("2 * c - d", "a * c - d"));
    assert_eq!(statement(one(&nonlinear)), Err(Refusal("unsupported")));
}
