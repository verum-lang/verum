//! Pinned fixture only. The source comment does not attest any check here.
//! GST 0dc61fa0, projects/lease-lock/LeaseLock.vr, unchanged UTF-8 bytes.
use verum_source_proof::guard_intent::{
    Error, Predicate::{Equal, Flag, Less, Nonnegative}, Primitive, Worker, extract, inventory,
    plan::{Op::*, build},
};

const NAME: &str = "authorize_write_guard";
const SOURCE: &str = r#"// Native Verum formal verification specification for Distributed Fencing-Token Lease Lock.
// Verified directly via `verum verify --mode proof` using Verum's built-in formal engine.

@verify(formal)
fn acquire_next_fence(
    has_holder: Bool,
    cur_fence: Int,
    expires_at: Int,
    now: Int,
    ttl: Int,
) -> Int
    requires cur_fence >= 0 && cur_fence < 1000000000 && now >= 0 && expires_at >= 0 && ttl >= 1 && ttl <= 3600
    ensures (!has_holder || now >= expires_at) -> result == cur_fence + 1
    ensures (has_holder && now < expires_at) -> result == cur_fence
    ensures result >= cur_fence
{
    if has_holder && now < expires_at {
        cur_fence
    } else {
        cur_fence + 1
    }
}

@verify(formal)
fn acquire_deadline(now: Int, ttl: Int) -> Int
    requires now >= 0 && now <= 1000000000000 && ttl >= 1 && ttl <= 3600
    ensures result == now + ttl && result > now && result <= now + 3600
{
    now + ttl
}

@verify(formal)
fn authorize_write_guard(
    has_holder: Bool,
    holder_id: Int,
    cur_fence: Int,
    expires_at: Int,
    req_owner: Int,
    req_fence: Int,
    now: Int,
) -> Bool
    requires cur_fence >= 0 && req_fence >= 0 && now >= 0 && expires_at >= 0
    ensures (req_fence != cur_fence) -> !result
    ensures (now >= expires_at) -> !result
    ensures (!has_holder || req_owner != holder_id) -> !result
{
    has_holder && holder_id == req_owner && cur_fence == req_fence && now < expires_at
}

@verify(formal)
fn renew_deadline(
    has_holder: Bool,
    holder_id: Int,
    cur_fence: Int,
    expires_at: Int,
    req_owner: Int,
    req_fence: Int,
    now: Int,
    ttl: Int,
) -> Int
    requires cur_fence >= 0 && now >= 0 && now <= 1000000000000 && expires_at >= 0 && ttl >= 1 && ttl <= 3600
    ensures (has_holder && holder_id == req_owner && cur_fence == req_fence && now < expires_at) -> result == now + ttl
    ensures !(has_holder && holder_id == req_owner && cur_fence == req_fence && now < expires_at) -> result == expires_at
{
    if has_holder && holder_id == req_owner && cur_fence == req_fence && now < expires_at {
        now + ttl
    } else {
        expires_at
    }
}

@verify(formal)
fn release_keeps_fence(cur_fence: Int) -> Int
    requires cur_fence >= 0 && cur_fence <= 1000000000
    ensures result == cur_fence && result >= 0
{
    cur_fence
}
"#;
const BODY: &str = "has_holder && holder_id == req_owner && cur_fence == req_fence && now < expires_at";
const DENIAL: &str = "(!has_holder || req_owner != holder_id) -> !result";

fn strengthen(source: &str) -> verum_common::Text {
    source.replacen(DENIAL, &format!("({DENIAL}) && (({BODY}) -> result)"), 1).into()
}

#[test]
fn slots_keep_formula_body_and_background_separate() {
    let original = build(SOURCE, NAME).unwrap();
    original.check_binding(SOURCE, original.ensures.as_slice()).unwrap();
    let inventory = serde_json::to_value(inventory(SOURCE, NAME, Worker::NotRun).unwrap()).unwrap();
    let ctx = &original.context;
    assert_eq!(ctx.owner.sha256, "fae71105175c4f1813c544962dcf2776c11797eaf5a280b856f5f0b2b0598856");
    assert_eq!(ctx.result_type, Primitive::Bool);
    assert_eq!(ctx.parameters.len(), 7);
    assert_eq!(ctx.parameters[0].1, Primitive::Bool);
    assert!(ctx.parameters.iter().skip(1).all(|p| p.1 == Primitive::Int));
    assert_eq!(ctx.requires.len(), 1);
    assert_eq!(ctx.requires[0].postfix.as_slice(), &[
        Atom(Nonnegative(2)), Atom(Nonnegative(5)), And,
        Atom(Nonnegative(6)), And, Atom(Nonnegative(3)), And,
    ]);
    assert_eq!(ctx.result_equals.postfix.as_slice(), &[
        Atom(Flag(0)), Atom(Equal(1, 4)), And, Atom(Equal(2, 5)), And, Atom(Less(6, 3)), And,
    ]);
    assert_eq!(original.ensures.len(), 3);
    for (i, slot) in original.ensures.iter().enumerate() {
        assert_eq!(slot.conjuncts.len(), 1);
        assert_eq!(inventory["ensures"][i]["id"], slot.id.as_str());
    }
    assert_eq!(original.ensures[0].conjuncts[0].formula.postfix.as_slice(),
        &[Atom(Equal(5, 2)), Not, Result, Not, Implies]);
    assert_eq!(original.ensures[1].conjuncts[0].formula.postfix.as_slice(),
        &[Ge(6, 3), Result, Not, Implies]);
    assert_eq!(original.ensures[2].conjuncts[0].formula.postfix.as_slice(),
        &[Atom(Flag(0)), Not, Atom(Equal(4, 1)), Not, Or, Result, Not, Implies]);
}

#[test]
fn same_three_slots_cannot_authorize_a_new_body_or_fourth_component() {
    let original = build(SOURCE, NAME).unwrap();
    let denied = SOURCE.replacen(BODY, "false", 1);
    let other = build(&denied, NAME).unwrap();
    assert_eq!(other.context.result_equals.postfix.as_slice(), &[Literal(false)]);
    assert_eq!(other.context.requires, original.context.requires);
    assert_eq!(other.ensures.len(), 3);
    for (a, b) in original.ensures.iter().zip(other.ensures.iter()) {
        assert_eq!(a.conjuncts[0].formula, b.conjuncts[0].formula);
        assert_ne!(a.conjuncts[0].id, b.conjuncts[0].id);
    }
    assert_eq!(original.check_binding(&denied, other.ensures.as_slice()), Err(Error::ChangedContext));
    assert_eq!(extract(&denied, NAME, 0), Err(Error::Unsupported));

    let complete = strengthen(SOURCE);
    let revised = build(&complete, NAME).unwrap();
    assert_eq!(revised.ensures.len(), 3);
    let components = &revised.ensures[2].conjuncts;
    assert_eq!(components.len(), 2);
    assert_eq!(components[0].formula.postfix, original.ensures[2].conjuncts[0].formula.postfix);
    let mut positive = original.context.result_equals.postfix.clone();
    positive.extend([Result, Implies]);
    assert_eq!(components[1].formula.postfix, positive);
    assert_eq!(original.check_binding(&complete, revised.ensures.as_slice()), Err(Error::ChangedContext));
    revised.check_binding(&complete, revised.ensures.as_slice()).unwrap();
    assert_eq!(extract(&complete, NAME, 0), Err(Error::Unsupported));

    let denied_strong = strengthen(&denied);
    let mutant = build(&denied_strong, NAME).unwrap();
    assert_eq!(mutant.context.result_equals.postfix.as_slice(), &[Literal(false)]);
    assert_eq!(mutant.ensures[2].conjuncts[1].formula, components[1].formula);
    assert_eq!(revised.check_binding(&denied_strong, mutant.ensures.as_slice()), Err(Error::ChangedContext));

    let mut edited = revised.ensures.clone();
    assert!(edited[2].conjuncts.pop().is_some());
    assert_eq!(revised.check_binding(&complete, edited.as_slice()), Err(Error::ChangedRoot));
    let mut swapped = revised.ensures.clone();
    swapped[2].conjuncts.as_mut_slice().swap(0, 1);
    assert_eq!(revised.check_binding(&complete, swapped.as_slice()), Err(Error::ChangedRoot));
    let mut forged = revised.ensures.clone();
    forged[2].conjuncts[1].formula.postfix[0] = Literal(false);
    assert_eq!(revised.check_binding(&complete, forged.as_slice()), Err(Error::ChangedRoot));
}

#[test]
fn nested_conjunction_and_changed_binding_cannot_hide_in_the_plan() {
    let nested = SOURCE.replace(DENIAL, "(!has_holder && req_owner != holder_id) -> !result");
    let plan = build(&nested, NAME).unwrap();
    assert_eq!(plan.ensures[2].conjuncts.len(), 1);
    assert!(plan.ensures[2].conjuncts[0].formula.postfix.contains(&And));
    for bad in [
        SOURCE.replace("req_fence: Int", "req_fence: Bool"),
        SOURCE.replace("holder_id == req_owner", "holder_id == missing"),
        SOURCE.replacen(BODY, "result", 1),
        SOURCE.replacen(BODY, "external(has_holder)", 1),
    ] {
        assert!(build(&bad, NAME).is_err());
    }
}

// Independent finite controls over the Boolean image of this fixture. The
// source integers below realize all sixteen signal assignments; these samples
// do not establish general source correctness or discharge a VC.
fn evaluate(
    formula: &verum_source_proof::guard_intent::plan::Formula,
    params: &[i64; 7],
    result: bool,
) -> bool {
    let mut values = verum_common::List::<bool>::new();
    for &op in &formula.postfix {
        let value = match op {
            Atom(Flag(i)) => params[i] != 0,
            Atom(Nonnegative(i)) => params[i] >= 0,
            Atom(Equal(i, j)) => params[i] == params[j],
            Atom(Less(i, j)) => params[i] < params[j],
            Ge(i, j) => params[i] >= params[j],
            Literal(flag) => flag,
            Result => result,
            Integer(_) => panic!("unexpected integer operation in Boolean projection"),
            Not => !values.pop().unwrap(),
            And | Or | Implies => {
                let b = values.pop().unwrap();
                let a = values.pop().unwrap();
                match op {
                    And => a && b,
                    Or => a || b,
                    _ => !a || b,
                }
            }
        };
        values.push(value);
    }
    assert_eq!(values.len(), 1);
    values[0]
}

#[test]
fn denials_allow_permanent_refusal_but_the_positive_component_does_not() {
    let denied = SOURCE.replacen(BODY, "false", 1);
    for (body, strong, expected) in [
        (SOURCE, false, 0),
        (denied.as_str(), false, 0),
        (SOURCE, true, 0),
        (denied.as_str(), true, 1),
    ] {
        let source = if strong { strengthen(body) } else { body.into() };
        let plan = build(&source, NAME).unwrap();
        let mut failures = 0;
        for bits in 0..16 {
            let yes = |mask| i64::from(bits & mask != 0);
            let actual = [yes(1), 0, 0, yes(8), 1 - yes(2), 1 - yes(4), 0];
            assert!(plan.context.requires.iter().all(|f| evaluate(f, &actual, false)));
            let output = evaluate(&plan.context.result_equals, &actual, false);
            assert_eq!(output, body == SOURCE && bits == 15);
            for slot in &plan.ensures {
                for part in &slot.conjuncts {
                    if !evaluate(&part.formula, &actual, output) {
                        assert_eq!((bits, slot.index, part.index), (15, 2, 1));
                        failures += 1;
                    }
                }
            }
        }
        assert_eq!(failures, expected);
    }
}

#[path = "guard_plan/affine.rs"]
mod affine;
#[path = "guard_plan/coverage.rs"]
mod coverage;
#[path = "guard_plan/coverage_violation.rs"]
mod coverage_violation;
#[path = "guard_plan/deadline.rs"]
mod deadline;
#[path = "guard_plan/domain.rs"]
mod domain;
#[path = "guard_plan/file.rs"]
mod file;
#[path = "guard_plan/mixed.rs"]
mod mixed;
#[path = "guard_plan/renew_affine.rs"]
mod renew_affine;
#[path = "guard_plan/violation.rs"]
mod violation;
#[path = "guard_plan/symbolic_guard.rs"]
mod symbolic_guard;
#[path = "guard_plan/ordered.rs"]
mod ordered;

fn renew_source(narrow: bool, inclusive: bool) -> verum_common::Text {
    let requirement = SOURCE.lines().nth(60).unwrap();
    let rejection = SOURCE.lines().nth(62).unwrap();
    let branch = SOURCE.lines().nth(64).unwrap();
    assert_eq!(SOURCE.matches(requirement).count(), 1);
    assert_eq!(SOURCE.matches(branch).count(), 1);
    assert!(branch.ends_with("now < expires_at {"));
    assert!(rejection.ends_with(" -> result == expires_at"));

    let mut source = verum_common::Text::from(SOURCE);
    if narrow {
        let restricted = format!("{requirement} && now != expires_at");
        source = source.replace(requirement, &restricted);
    }
    if inclusive {
        source = source.replace(branch, &branch.replace("now <", "now <="));
    }
    assert_eq!(source.as_str().lines().nth(62), Some(rejection));
    source
}

// The same address renew_deadline/ensures[1] occurs in all four cases.
// Check the expected *input* and the expected *body* before considering a
// candidate. This is deliberately not an evaluation of unbounded source Int.
#[test]
fn renew_deadline_domain_and_body_are_independent_before_dispatch() {
    use verum_common::List;
    use verum_source_proof::guard_intent::plan::{IntOp as I, build_integer};

    let owner = "renew_deadline";
    let int = |i| Integer(I::Param(i));
    let k = |n| Integer(I::Constant(n));
    let guard = |comparison| [
        Atom(Flag(0)), int(1), int(4), Integer(I::Eq), And,
        int(2), int(5), Integer(I::Eq), And, int(6), int(3), Integer(comparison), And,
    ];
    let mut expected_denial = List::from(guard(I::Lt).as_slice());
    expected_denial.extend([Not, Result, int(3), Integer(I::Eq), Implies]);

    let mut approved = List::new();
    for narrow in [false, true] {
        let mut domain = List::from([
            int(2), k(0), Integer(I::Ge),
            int(6), k(0), Integer(I::Ge), And,
            int(6), k(1_000_000_000_000), Integer(I::Le), And,
            int(3), k(0), Integer(I::Ge), And,
            int(7), k(1), Integer(I::Ge), And,
            int(7), k(3600), Integer(I::Le), And,
        ].as_slice());
        if narrow {
            domain.extend([int(6), int(3), Integer(I::Ne), And]);
        }
        for inclusive in [false, true] {
            let test = guard(if inclusive { I::Le } else { I::Lt });
            let mut expected_body = List::from(test.as_slice());
            expected_body.extend([int(6), int(7), Integer(I::Add), int(3), Integer(I::Select)]);
            let source = renew_source(narrow, inclusive);
            assert_eq!(build(&source, owner), Err(Error::WrongType));
            assert_eq!(extract(&source, owner, 1), Err(Error::WrongType));
            let plan = build_integer(&source, owner).unwrap();
            assert_eq!(plan.schema, "verum-int-plan/2");
            assert_eq!(plan.context.result_type, Primitive::Int);
            assert_eq!(plan.context.arithmetic, "source_int_unresolved");
            let variables = [
                "has_holder", "holder_id", "cur_fence", "expires_at",
                "req_owner", "req_fence", "now", "ttl",
            ];
            assert_eq!(plan.context.parameters.len(), variables.len());
            for (idx, expected) in variables.iter().enumerate() {
                let (name, ty) = &plan.context.parameters[idx];
                assert_eq!(name.as_str(), *expected);
                let expected_type = if idx == 0 { Primitive::Bool } else { Primitive::Int };
                assert_eq!(*ty, expected_type);
            }
            assert_eq!(plan.context.requires.len(), 1);
            assert_eq!(plan.context.requires[0].postfix, domain);
            assert_eq!(plan.context.result_equals.postfix, expected_body);
            assert_eq!(plan.ensures.len(), 2);
            let clause = &plan.ensures[1];
            assert_eq!(clause.index, 1);
            assert_eq!(clause.conjuncts.len(), 1);
            assert_eq!(clause.conjuncts[0].formula.postfix, expected_denial);
            assert_eq!(plan.input_domain.premise_ids.len(), 1);
            approved.push((narrow, inclusive, source, plan));
        }
    }

    for (narrow, inclusive, source, reviewed) in &approved {
        reviewed.check_binding(source, reviewed.ensures.as_slice()).unwrap();
        for (other_domain, other_body, candidate, reported) in &approved {
            assert_eq!(reviewed.input_domain == reported.input_domain, narrow == other_domain);
            if (narrow, inclusive) == (other_domain, other_body) {
                continue;
            }
            if narrow == other_domain {
                assert_eq!(reviewed.ensures[1].span, reported.ensures[1].span);
            }
            assert_ne!(
                reviewed.ensures[1].conjuncts[0].id,
                reported.ensures[1].conjuncts[0].id,
            );
            assert_eq!(
                reviewed.check_binding(candidate, reported.ensures.as_slice()),
                Err(Error::ChangedContext),
            );
            let mut swapped = reviewed.ensures.clone();
            swapped[1] = reported.ensures[1].clone();
            assert_eq!(
                reviewed.check_binding(source, swapped.as_slice()),
                Err(Error::ChangedRoot),
            );
        }
    }
}

#[test]
fn premise_ids_bind_order_and_type_without_folding_duplicate_clauses() {
    use verum_source_proof::guard_intent::plan::build_integer;
    let owner = "release_keeps_fence";
    let repeated = SOURCE.replace(
        "requires cur_fence >= 0 && cur_fence <= 1000000000",
        "requires cur_fence >= 0\n    requires cur_fence >= 0",
    );
    let baseline = build_integer(&repeated, owner).unwrap();
    let original = &baseline.input_domain;
    assert_eq!(original.premise_ids.len(), 2);
    assert_ne!(original.premise_ids[0], original.premise_ids[1]);
    let changed = repeated.replace(
        "requires cur_fence >= 0\n    requires cur_fence >= 0",
        "requires cur_fence >= 0\n    requires cur_fence > 0",
    );
    let revised = build_integer(&changed, owner).unwrap();
    let other = &revised.input_domain;
    assert_ne!(original.id, other.id);
    assert_eq!(original.premise_ids[0], other.premise_ids[0]);
    assert_ne!(original.premise_ids[1], other.premise_ids[1]);
    assert_eq!(
        baseline.check_binding(&changed, revised.ensures.as_slice()),
        Err(Error::ChangedContext)
    );
    let ill_typed = repeated.replace(
        "release_keeps_fence(cur_fence: Int)",
        "release_keeps_fence(cur_fence: Bool)",
    );
    assert_eq!(build_integer(&ill_typed, owner), Err(Error::WrongType));
}

#[test]
fn full_inventory_checks_the_header_even_if_all_postconditions_were_copied() {
    use verum_source_proof::guard_intent::plan::build_integer;

    let owner = "renew_deadline";
    let approved = build_integer(SOURCE, owner).unwrap();
    let reported = build_integer(SOURCE, owner).unwrap();
    approved.check_inventory(SOURCE, &reported).unwrap();
    let mut no_domain = reported.clone();
    no_domain.input_domain.premise_ids.clear();
    let mut false_mode = reported.clone();
    false_mode.context.arithmetic = "mathematical_int";
    let mut false_schema = reported.clone();
    false_schema.schema = "verum-int-plan/1";
    for copy in [no_domain, false_mode, false_schema] {
        assert_eq!(approved.ensures, copy.ensures);
        assert_eq!(approved.check_inventory(SOURCE, &copy), Err(Error::ChangedContext));
    }
    let mut false_post = reported;
    false_post.ensures[1].conjuncts[0].formula.postfix[0] = Literal(false);
    assert_eq!(approved.check_inventory(SOURCE, &false_post), Err(Error::ChangedRoot));
}
