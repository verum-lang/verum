//! The inventory identifies ordered inputs independently of a function body.
//! Neither matching signatures nor matching domains attest a checked result.
use super::{NAME, SOURCE};
use verum_source_proof::guard_intent::{
    Error,
    plan::{
        build, build_integer,
        file::{CoverageError, FilePlan, Scope},
    },
};

#[test]
fn guard_premises_bind_their_declared_order_and_keep_duplicates() {
    let requires = "requires cur_fence >= 0 && req_fence >= 0 && now >= 0 && expires_at >= 0";
    let original = SOURCE.replace(
        requires,
        "requires cur_fence >= 0\n    requires now >= 0\n    requires cur_fence >= 0",
    );
    let reordered = SOURCE.replace(
        requires,
        "requires cur_fence >= 0\n    requires cur_fence >= 0\n    requires now >= 0",
    );
    let guard = build(&original, NAME).unwrap();
    let moved = build(&reordered, NAME).unwrap();
    let a = &guard.input_domain;
    let b = &moved.input_domain;
    assert_eq!(a.premise_ids.len(), 3);
    assert_ne!(a.premise_ids[0], a.premise_ids[2]);
    assert_eq!(a.signature_id, b.signature_id);
    assert_eq!(a.premise_ids[0], b.premise_ids[0]);
    assert_ne!(a.premise_ids[1], b.premise_ids[1]);
    assert_ne!(a.premise_ids[2], b.premise_ids[2]);
    assert_ne!(a.id, b.id);
    let mut forged = guard.clone();
    forged.input_domain = moved.input_domain;
    assert_eq!(
        guard.check_inventory(&original, &forged),
        Err(Error::ChangedContext)
    );
}

#[test]
fn result_type_and_declaration_bind_even_a_shared_boolean_premise() {
    const FLAG: &str =
        "@verify(formal) fn by_flag(ok: Bool, x: Int) -> Bool requires ok ensures result { ok }";
    const INDEX: &str =
        "@verify(formal) fn by_flag(ok: Bool, x: Int) -> Int requires ok ensures result == x { x }";
    let guard = build(FLAG, "by_flag").unwrap();
    let number = build_integer(INDEX, "by_flag").unwrap();
    assert_eq!(guard.schema, "verum-guard-plan/2");
    assert_eq!(number.schema, "verum-int-plan/2");
    let renamed = build(&FLAG.replace("by_flag", "by_slot"), "by_slot").unwrap();
    let retyped = build(&FLAG.replace("x: Int", "x: Bool"), "by_flag").unwrap();
    for other in [&number, &renamed, &retyped] {
        assert_eq!(
            other.context.requires[0].postfix,
            guard.context.requires[0].postfix
        );
        assert_ne!(other.input_domain.signature_id, guard.input_domain.signature_id);
        assert_ne!(other.input_domain.premise_ids, guard.input_domain.premise_ids);
        assert_ne!(other.input_domain.id, guard.input_domain.id);
    }
    let no_inputs = build(&FLAG.replace(" requires ok", ""), "by_flag").unwrap();
    assert_eq!(
        no_inputs.input_domain.signature_id,
        guard.input_domain.signature_id
    );
    assert!(no_inputs.input_domain.premise_ids.is_empty());
    assert_ne!(no_inputs.input_domain.id, guard.input_domain.id);

    let other_body = build(&FLAG.replace("{ ok }", "{ false }"), "by_flag").unwrap();
    assert_eq!(other_body.input_domain, guard.input_domain);
    assert_eq!(
        guard.check_inventory(FLAG, &other_body),
        Err(Error::ChangedContext)
    );
    let mut old = guard.clone();
    old.schema = "verum-guard-plan/1";
    assert_eq!(guard.check_inventory(FLAG, &old), Err(Error::ChangedContext));
}

#[test]
fn selected_bool_requires_its_full_domain_even_with_exact_slots() {
    let selected = FilePlan::prepare(SOURCE, Scope::Only(&[NAME])).unwrap();
    let reply = build(SOURCE, NAME).unwrap();
    let encoded = serde_json::to_value(&selected).unwrap();
    assert_eq!(encoded["schema"], "verum-file-plan/2");
    assert_eq!(
        encoded["plans"][0]["input_domain"],
        serde_json::to_value(&reply.input_domain).unwrap()
    );
    selected.check_inventory(SOURCE, &[reply.clone()]).unwrap();
    let mut forged_signature = reply.clone();
    forged_signature.input_domain.signature_id = reply.input_domain.id.clone();
    let mut forged_premises = reply.clone();
    forged_premises.input_domain.premise_ids.clear();
    let mut forged_id = reply.clone();
    forged_id.input_domain.id = reply.input_domain.signature_id.clone();
    for forged in [forged_signature, forged_premises, forged_id] {
        assert_eq!(forged.context, reply.context);
        assert_eq!(forged.ensures, reply.ensures);
        assert_eq!(
            reply.check_inventory(SOURCE, &forged),
            Err(Error::ChangedContext)
        );
        assert_eq!(
            selected.check_inventory(SOURCE, &[forged]),
            Err(CoverageError::ChangedPlan(NAME.into()))
        );
    }
}
