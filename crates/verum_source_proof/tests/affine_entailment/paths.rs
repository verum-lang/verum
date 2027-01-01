//! An external path plan, complete positive and negative packets, and
//! whole-file discrimination between a real refutation and missing evidence.
use super::{FilePlan, Refusal, Scope, one, sha256};
use serde::Serialize;
use serde_json::{Value, json};
use verum_common::{List, Text};
use verum_source_proof::guard_intent::plan::{
    coverage::{
        Approved, Failure, Submission,
        entailment::{Outcome, Rejection, Required},
    },
    difference::affine::entailment::branches::{self, PATH_PROFILE, path_statement, replay_paths},
};

const BODY: &str = "if x < y { x } else { if y < x { y } else { y } }";
const SOURCE: &str = r"@verify(formal)
fn lesser(x: Int, y: Int) -> Int
    requires x >= 0
    ensures result <= x && result <= y
    ensures result == x || result == y
{ if x < y { x } else { if y < x { y } else { y } } }";

fn pin(value: &impl Serialize) -> Text {
    let mut bytes = serde_json::to_vec(value).unwrap();
    bytes.push(b'\n');
    sha256(&bytes).into()
}

fn file(src: &str) -> FilePlan {
    FilePlan::prepare(src, Scope::WholeFile).unwrap()
}

fn check(file: &FilePlan, data: &Value) -> Result<Value, Refusal> {
    replay_paths(one(file), &serde_json::to_vec(data).unwrap())
}

// Recover the known affine rows from the origin and two unit inputs.
// The receiver fixes them independently of the branch lowering code.
fn row(f: impl Fn(i64, i64) -> i64) -> Value {
    let c = f(0, 0);
    json!({"coefficients":[f(1,0)-c, f(0,1)-c, 0],"constant":c})
}

#[test]
fn reversing_the_tie_test_changes_the_premises_of_equal_leaves() {
    let mut previous = Value::Null;
    for (guard, reverse) in [("x < y", false), ("y <= x", true)] {
        let body = format!("if x <= y {{ if {guard} {{ x }} else {{ x }} }} else {{ y }}");
        let file = file(&SOURCE.replace(BODY, &body));
        let plan = one(&file).plan();
        let outer = row(|x, y| x - y);
        let other = row(|x, y| y - x + 1);
        let mut inner = [row(|x, y| x - y + 1), row(|x, y| y - x)];
        if reverse {
            inner.swap(0, 1);
        }
        let first = json!({"select":10,"arm":"then","guard":outer});
        let arms = json!([
            {"name":"10:then/8:then","definition":row(|x,_| x),"steps":[first,
                {"select":8,"arm":"then","guard":inner[0]}]},
            {"name":"10:then/8:else","definition":row(|x,_| x),"steps":[first,
                {"select":8,"arm":"else","guard":inner[1]}]},
            {"name":"10:else","definition":row(|_,y| y),"steps":[
                {"select":10,"arm":"else","guard":other}]}
        ]);
        let domain = row(|x, _| -x);
        let premises = [
            json!([domain, outer, inner[0]]),
            json!([domain, outer, inner[1]]),
            json!([domain, other]),
        ];
        let bounds = [
            (row(|_, _| 0), row(|x, y| x - y)),
            (row(|_, _| 0), row(|x, y| x - y)),
            (row(|x, y| y - x), row(|_, _| 0)),
        ];
        let mut goals = List::new();
        for (slot, component) in [(0, 0), (0, 1), (1, 0)] {
            let leaf = &plan.ensures[slot].conjuncts[component];
            for (i, (dx, dy)) in bounds.iter().enumerate() {
                let mut goal = json!({"id":leaf.id,"slot":slot,"component":component,
                    "arm":arms[i]["name"],"premises":premises[i]});
                if slot == 0 {
                    goal["targets"] = json!([if component == 0 { dx } else { dy }]);
                } else {
                    let neg_x = if i < 2 {
                        row(|_, _| 0)
                    } else {
                        row(|x, y| x - y)
                    };
                    let neg_y = if i < 2 {
                        row(|x, y| y - x)
                    } else {
                        row(|_, _| 0)
                    };
                    goal["alternatives"] = json!([[dx, neg_x], [dy, neg_y]]);
                }
                goals.push(goal);
            }
        }
        let expected = json!({"profile":PATH_PROFILE,"plan_sha256":pin(plan),
            "arithmetic":"mathematical_int","machine_arithmetic":"not_checked",
            "parameters":[["x","Int"],["y","Int"]],"domain":[domain],"arms":arms,"goals":goals});
        let actual = path_statement(one(&file)).unwrap();
        assert_eq!(actual, expected);
        if reverse {
            assert_eq!(previous["goals"][0]["arm"], actual["goals"][0]["arm"]);
            assert_ne!(
                previous["goals"][0]["premises"],
                actual["goals"][0]["premises"]
            );
            assert_ne!(pin(&previous), pin(&actual));
        }
        previous = actual;
    }
}

// The two extra postfix ops in the mutant move both Select addresses.
// Only the equality leaf returns y+1, violating all three components.
fn packet(file: &FilePlan, bad: bool) -> Value {
    let plan = one(file).plan();
    let arms = if bad {
        ["12:then", "12:else/11:then", "12:else/11:else"]
    } else {
        ["10:then", "10:else/9:then", "10:else/9:else"]
    };
    let mut records = List::new();
    for (slot, component) in [(0, 0), (0, 1), (1, 0)] {
        let id = &plan.ensures[slot].conjuncts[component].id;
        for (i, arm) in arms.iter().enumerate() {
            let inputs = [[0, 1], [1, 0], [2, 2]][i];
            let proof = if i == 2 && bad {
                json!({"kind":"refute","inputs":inputs})
            } else if slot == 1 {
                let zeros = if i == 0 {
                    json!([0, 0])
                } else {
                    json!([0, 0, 0])
                };
                json!({"kind":"choose","alternative":usize::from(i!=0),"inputs":inputs,
                    "weights":[zeros,zeros]})
            } else {
                let weights = match (component, i) {
                    (0, 0) => json!([0, 0]),
                    (0, 1) => json!([0, 0, 1]),
                    (0, 2) => json!([0, 1, 0]),
                    (1, 0) => json!([0, 1]),
                    _ => json!([0, 0, 0]),
                };
                json!({"kind":"prove","inputs":inputs,"weights":[weights]})
            };
            records.push(json!({"id":id,"arm":arm,"proof":proof}));
        }
    }
    json!({"statement_sha256":pin(&path_statement(one(file)).unwrap()),
        "domain_inputs":[0,0],"records":records})
}

#[test]
fn every_leaf_is_checked_even_after_a_refutation_in_the_first_component() {
    for bad in [false, true] {
        let source = SOURCE.replace(
            "else { y }",
            if bad { "else { y + 1 }" } else { "else { y }" },
        );
        let file = file(&source);
        let whole = Approved::whole(&source, pin(&file).as_str()).unwrap();
        let target = pin(&path_statement(one(&file)).unwrap());
        let mut required = [Required {
            declaration: "lesser",
            profile: PATH_PROFILE,
            statement_sha256: &target,
        }];
        let review = whole.prepare_entailment(&required).unwrap();
        let inspect = |data: &Value| {
            let bytes = serde_json::to_vec(data).unwrap();
            review.replay_detailed(&[Submission {
                target_sha256: &target,
                evidence: Some(&bytes),
            }])
        };
        let data = packet(&file, bad);
        let receipt = inspect(&data).unwrap();
        assert_eq!(
            receipt.outcome,
            if bad {
                Outcome::Refuted
            } else {
                Outcome::Proved
            }
        );
        let result = &receipt.functions[0].receipt;
        assert_eq!(result, &check(&file, &data).unwrap());
        assert_eq!(result["profile"], PATH_PROFILE);
        assert_eq!(result["records"].as_array().unwrap().len(), 9);
        for i in [2usize, 5, 8] {
            let leaf = &result["records"][i];
            assert_eq!(leaf["inputs"], json!([2, 2]));
            assert_eq!(leaf["result_decimal"], if bad { "3" } else { "2" });
            assert_eq!(leaf["outcome"], if bad { "refuted" } else { "proved" });
        }

        let mut changed = data.clone();
        changed["records"][8]["proof"]["inputs"] = json!([1, 0]);
        assert_eq!(
            inspect(&changed).unwrap_err().rejection,
            Rejection::Record {
                function: 0,
                ordinal: 8,
                cause: Refusal("outside_premises")
            }
        );
        changed["records"].as_array_mut().unwrap().pop();
        let err = inspect(&changed).unwrap_err();
        assert_eq!(err.rejection, Rejection::BranchCount(0));
        let gap = err.first_missing.unwrap();
        assert_eq!((gap.slot, gap.component, gap.ordinal), (1, 0, 8));
        assert_eq!(gap.arm, data["records"][8]["arm"].as_str());
        changed["records"].as_array_mut().unwrap().swap(0, 1);
        assert!(inspect(&changed).unwrap_err().first_missing.is_none());

        let mut changed = data.clone();
        changed["records"][0]["premises"] = json!([]);
        assert_eq!(check(&file, &changed), Err(Refusal("malformed")));
        changed = data.clone();
        changed["records"][2]["arm"] = changed["records"][1]["arm"].clone();
        assert_eq!(
            inspect(&changed).unwrap_err().rejection,
            Rejection::Selector {
                function: 0,
                ordinal: 2
            }
        );
        changed = data.clone();
        changed["records"][2]["proof"] = json!({"kind":"unreachable","weights":[0,0,0]});
        assert_eq!(
            check(&file, &changed),
            Err(Refusal("invalid_contradiction"))
        );
        required[0].statement_sha256 = "wrong";
        assert_eq!(
            whole.prepare_entailment(&required).err().unwrap(),
            Rejection::Coverage(Failure::Target(0))
        );
    }
}

#[test]
fn path_count_and_path_depth_are_independent_and_v1_remains_explicit() {
    let project = |body: &str| path_statement(one(&file(&SOURCE.replace(BODY, body))));
    for (balanced, depth, count) in [(false, 8, 9), (true, 5, 32)] {
        let mut body = "x".to_owned();
        for _ in 0..depth {
            let yes = if balanced { body.as_str() } else { "x" };
            body = format!("if x < y {{ {yes} }} else {{ {body} }}");
        }
        assert_eq!(
            project(&body).unwrap()["arms"].as_array().unwrap().len(),
            count
        );
        let larger = format!("if x < y {{ x }} else {{ {body} }}");
        assert_eq!(project(&larger), Err(Refusal("resource_exhausted")));
    }
    assert_eq!(
        project(&BODY.replace("y < x", "y == x")),
        Err(Refusal("unsupported_guard"))
    );
    assert_eq!(
        branches::statement(one(&file(SOURCE))),
        Err(Refusal("unsupported"))
    );
    let single = file(&SOURCE.replace(BODY, "if x < y { x } else { y }"));
    let old = branches::statement(one(&single)).unwrap();
    let new = path_statement(one(&single)).unwrap();
    assert_eq!(old["goals"][0]["arm"], "then");
    assert_eq!(new["goals"][0]["arm"], "5:then");
    assert_eq!(old["profile"], branches::PROFILE);
    let encoded = |p: &Value| {
        serde_json::to_vec(&json!({"statement_sha256":pin(p),"records":[],"domain_inputs":[0,0]}))
            .unwrap()
    };
    assert_eq!(
        branches::replay(one(&single), &encoded(&new)),
        Err(Refusal("statement_mismatch"))
    );
    assert_eq!(
        replay_paths(one(&single), &encoded(&old)),
        Err(Refusal("statement_mismatch"))
    );
}

#[test]
fn a_live_domain_does_not_excuse_an_empty_antecedent_on_all_three_paths() {
    let src = r"@verify(formal)
fn restrict(x: Int) -> Int
    requires x >= 0
    ensures (x < 0) -> result >= 0
{ if x < 0 { 0 } else { if x < 1 { 1 } else { x } } }";
    let file = file(src);
    let goal = path_statement(one(&file)).unwrap();
    let id = &one(&file).plan().ensures[0].conjuncts[0].id;
    let data = json!({"statement_sha256":pin(&goal),"domain_inputs":[0],"records":[
        {"id":id,"arm":"10:then","proof":{"kind":"unreachable","weights":[1,0,1]}},
        {"id":id,"arm":"10:else/9:then","proof":{"kind":"unreachable","weights":[1,0,0,1]}},
        {"id":id,"arm":"10:else/9:else","proof":{"kind":"unreachable","weights":[1,0,0,1]}}
    ]});
    assert_eq!(check(&file, &data), Err(Refusal("empty_antecedent")));
}
