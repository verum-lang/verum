use super::*;
use serde_json::Value;
use verum_source_proof::guard_intent::plan::build_integer;

const SOURCE: &str = r#"@verify(formal)
fn ceiling(ttl: Int, remaining: Int) -> Int
    requires ttl > 0 && remaining >= 0
    ensures result <= ttl && result <= remaining
{ if ttl < remaining { ttl } else { remaining } }

@verify(formal)
fn permit(enabled: Bool, now: Int, cutoff: Int) -> Bool
    requires now >= 0
    ensures (!enabled) -> !result
    ensures ((now >= cutoff) -> !result) && ((now >= cutoff) -> !result)
{ enabled && now < cutoff }

@verify(formal)
fn extend(now: Int, ttl: Int) -> Int
    requires now >= 0 && ttl > 0
    ensures result == now + ttl
{ now + ttl }
"#;
const NAMES: &[&str] = &["ceiling", "permit", "extend"];

#[test]
fn whole_file_and_consumer_pins_are_separate() {
    let bytes = inventory(SOURCE, NAMES).unwrap();
    let m: Value = serde_json::from_slice(bytes.as_slice()).unwrap();
    assert_eq!(line(&m).unwrap(), bytes);
    assert_eq!(
        review(SOURCE, NAMES, Some(bytes.as_slice())).unwrap(),
        bytes
    );
    assert_eq!(m["schema"], SCHEMA);
    assert_eq!(m["stage"], "planning_only");
    assert_eq!(m["component_count"], 6);
    assert_eq!(m["source_sha256"], sha256(SOURCE.as_bytes()));
    let full = FilePlan::prepare(SOURCE, Scope::WholeFile).unwrap();
    let guard = FilePlan::prepare(SOURCE, Scope::Only(&["permit"])).unwrap();
    let int = build_integer(SOURCE, "ceiling").unwrap();
    assert_eq!(m["file_plan_sha256"], pin(&full).unwrap().as_str());
    let f = &m["functions"];
    assert_eq!(f[0]["plan_sha256"], pin(&int).unwrap().as_str());
    assert_eq!(f[1]["plan_sha256"], pin(&guard).unwrap().as_str());
    assert_ne!(f[1]["plan_sha256"], m["file_plan_sha256"]);
    assert_eq!(f[0]["components"][1]["support"], "int");
    let items = &f[1]["components"];
    assert_eq!(items[2]["support"], "guard");
    assert_eq!(items[2]["ordinal"], 2);
    assert_eq!(items[2]["slot"], 1);
    assert_eq!(items[2]["component"], 1);
    assert_ne!(items[1]["id"], items[2]["id"]);
    assert_ne!(items[1]["span"], items[2]["span"]);
    assert_eq!(f[2]["client"], "affine-int");
    assert_eq!(f[2]["components"][0]["support"], "affine");
    let extend = build_integer(SOURCE, "extend").unwrap();
    assert_eq!(f[2]["plan_sha256"], pin(&extend).unwrap().as_str());
}

#[test]
fn require_caller_order_and_all_source_declarations() {
    for (names, code) in [
        (&NAMES[..2], "declaration_count"),
        (&["ceiling", "permit", "permit"][..], "duplicate_name"),
        (&["permit", "ceiling", "extend"][..], "declaration_mismatch"),
        (
            &["ceiling", "permit", "missing_name"][..],
            "declaration_mismatch",
        ),
        (&[][..], "missing_names"),
    ] {
        assert_eq!(inventory(SOURCE, names).unwrap_err(), code);
    }
    let duplicate = SOURCE.replace("fn extend(", "fn permit(");
    assert_eq!(inventory(&duplicate, NAMES).unwrap_err(), "duplicate");
    let missing = SOURCE.replace("@verify(formal)\nfn extend", "fn extend");
    assert_eq!(
        inventory(&missing, NAMES).unwrap_err(),
        "unsupported_source"
    );
}

#[test]
fn reject_partial_reordered_and_relabelled_inventories() {
    let expected = inventory(SOURCE, NAMES).unwrap();
    let clean: Value = serde_json::from_slice(expected.as_slice()).unwrap();
    let reject = |m: &Value| {
        let bytes = line(m).unwrap();
        assert_eq!(
            review(SOURCE, NAMES, Some(bytes.as_slice())).unwrap_err(),
            "inventory_mismatch"
        );
    };
    let mut bad = clean.clone();
    bad["functions"].as_array_mut().unwrap().pop();
    reject(&bad);
    let mut bad = clean.clone();
    bad["functions"].as_array_mut().unwrap().swap(0, 1);
    reject(&bad);
    let mut bad = clean.clone();
    bad["functions"][1]["components"]
        .as_array_mut()
        .unwrap()
        .pop();
    reject(&bad);
    let mut bad = clean.clone();
    bad["functions"][1]["components"][2] = clean["functions"][1]["components"][1].clone();
    reject(&bad);
    let mut bad = clean.clone();
    bad["functions"][1]["components"]
        .as_array_mut()
        .unwrap()
        .swap(1, 2);
    reject(&bad);
    let mut bad = clean.clone();
    bad["functions"][2]["components"][0]["support"] = json!("int");
    reject(&bad);
    let changed = SOURCE.replace("now < cutoff }", "now < now }");
    assert_eq!(
        review(&changed, NAMES, Some(expected.as_slice())).unwrap_err(),
        "inventory_mismatch"
    );
    let short = &expected.as_slice()[..expected.len() - 1];
    assert_eq!(
        review(SOURCE, NAMES, Some(short)).unwrap_err(),
        "inventory_mismatch"
    );
}

#[test]
fn selected_clients_match_fresh_approval_in_both_scopes() {
    for scope in [Scope::WholeFile, Scope::Only(&["permit", "ceiling"])] {
        let file = FilePlan::prepare(SOURCE, scope).unwrap();
        for selected in file.selections() {
            let plan = selected.plan();
            let name = plan.context.owner.declaration.as_str();
            let one = FilePlan::prepare(SOURCE, Scope::Only(&[name])).unwrap();
            assert_eq!(line(&selected.single()).unwrap(), line(&one).unwrap());
            assert_eq!(&one.plans()[0], plan);
            let full = Complete::from_selection(selected);
            let fresh = Complete::prepare(SOURCE, plan, plan);
            match (full, fresh) {
                (Ok(a), Ok(b)) => {
                    assert!(a.selectors().eq(b.selectors()));
                    assert_eq!(a.arms(), b.arms());
                }
                (Err(a), Err(b)) => assert_eq!(a, b),
                _ => panic!("scope changed symbolic admission"),
            }
            for e in &plan.ensures {
                for c in &e.conjuncts {
                    let local = Obligation::from_selection(selected, e.index, c.index);
                    let other = Obligation::prepare(SOURCE, plan, plan, e.index, c.index);
                    match (local, other) {
                        (Ok(a), Ok(b)) => {
                            assert_eq!(a.statement(), b.statement());
                            assert_eq!(a.component(), b.component());
                        }
                        (Err(a), Err(b)) => assert_eq!(a, b),
                        _ => panic!("scope changed guard admission"),
                    }
                }
            }
        }
    }
}

#[test]
fn exact_limit_includes_the_lf_and_source_edits_do_not_reuse_review() {
    assert_eq!(line(&"x".repeat(MAX_BYTES - 3)).unwrap().len(), MAX_BYTES);
    assert_eq!(line(&"x".repeat(MAX_BYTES - 2)).unwrap_err(), "byte_limit");
    let msg = inventory(SOURCE, NAMES).unwrap();
    let outer: Value = serde_json::from_slice(msg.as_slice()).unwrap();
    assert_eq!(outer["unsupported_count"], 0);
    assert_eq!(
        outer["functions"][0]["requires"].as_array().unwrap().len(),
        1
    );
    assert!(outer["functions"][0]["components"][1]["postfix"].is_array());
    for source in [
        format!("{SOURCE}\n"),
        SOURCE.replace("now >= 0", "now >= 1"),
    ] {
        assert!(review(&source, NAMES, Some(msg.as_slice())).is_err());
    }
}

#[test]
fn a_late_non_difference_rejects_the_entire_affine_projection() {
    let mixed = SOURCE.replace(
        "ensures result == now + ttl",
        "ensures result == now + ttl && result > 0",
    );
    let bytes = inventory(&mixed, NAMES).unwrap();
    let parsed: Value = serde_json::from_slice(bytes.as_slice()).unwrap();
    assert_eq!(parsed["unsupported_count"], 2);
    let function = &parsed["functions"][2];
    for i in 0..2 {
        assert_eq!(function["components"][i]["support"], "unsupported");
    }
    let mut other = parsed.clone();
    other["functions"][2]["client"] = json!("affine-int");
    assert_eq!(
        review(&mixed, NAMES, Some(line(&other).unwrap().as_slice())).unwrap_err(),
        "inventory_mismatch"
    );
}

#[test]
fn an_affine_selection_has_only_an_all_input_inventory() {
    let signed = SOURCE.replace(
        "{ now + ttl }",
        "{ if now < ttl { now + ttl } else { now } }",
    );
    let bytes = inventory(&signed, NAMES).unwrap();
    let mut report: Value = serde_json::from_slice(bytes.as_slice()).unwrap();
    assert_eq!(report["stage"], "planning_only");
    let projected = &mut report["functions"][2];
    assert_eq!(projected["client"], "affine-split");
    assert_eq!(projected["components"][0]["support"], "split");
    projected["scope"] = json!([4, 3]);
    assert_eq!(
        review(&signed, NAMES, Some(line(&report).unwrap().as_slice())).unwrap_err(),
        "inventory_mismatch"
    );
}
