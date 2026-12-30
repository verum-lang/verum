//! T6829. Replay a few bounded examples against the actual ordered plan.
//! This is an independent test oracle for the syntax fragment. It neither
//! chooses the language's Int semantics nor asserts a worker ran.
use super::renew_source;
use verum_common::{List, Maybe};
use verum_source_proof::guard_intent::{
    Error,
    Predicate::Flag,
    Worker, inventory,
    plan::{Formula, IntOp as I, Op::*, Plan, build_integer},
};

const OWNER: &str = "renew_deadline";

#[derive(Clone, Copy)]
enum Value {
    Bit(bool),
    Num(i64),
}

impl Value {
    fn bit(self) -> bool {
        let Self::Bit(b) = self else {
            panic!("expected Boolean")
        };
        b
    }

    fn number(self) -> i64 {
        let Self::Num(n) = self else {
            panic!("expected integer")
        };
        n
    }
}

fn read(expr: &Formula, args: &[Value; 8], result: Maybe<i64>) -> Value {
    use Value::{Bit, Num};
    let mut stack = List::<Value>::new();
    for &op in &expr.postfix {
        let value = match op {
            Atom(Flag(i)) => Bit(args[i].bit()),
            Integer(I::Param(i)) => Num(args[i].number()),
            Integer(I::Constant(n)) => Num(n),
            Result => Num(result.expect("result outside postcondition")),
            Not => Bit(!stack.pop().unwrap().bit()),
            And | Implies => {
                let right = stack.pop().unwrap().bit();
                let left = stack.pop().unwrap().bit();
                Bit(if op == And {
                    left && right
                } else {
                    !left || right
                })
            }
            Integer(I::Select) => {
                let no = stack.pop().unwrap().number();
                let yes = stack.pop().unwrap().number();
                Num(if stack.pop().unwrap().bit() { yes } else { no })
            }
            Integer(binary) => {
                let b = stack.pop().unwrap().number();
                let a = stack.pop().unwrap().number();
                match binary {
                    I::Add => Num(a.checked_add(b).expect("sample exceeds the test domain")),
                    I::Eq => Bit(a == b),
                    I::Ne => Bit(a != b),
                    I::Ge => Bit(a >= b),
                    I::Lt => Bit(a < b),
                    I::Le => Bit(a <= b),
                    other => panic!("unexpected operation {other:?}"),
                }
            }
            other => panic!("unexpected operation {other:?}"),
        };
        stack.push(value);
    }
    assert_eq!(stack.len(), 1);
    stack[0]
}

// None = excluded by the declared domain. It cannot count as a successful postcondition.
fn sample(plan: &Plan, now: i64, requester: i64) -> Maybe<(i64, [bool; 2])> {
    use Value::{Bit, Num};
    let args = [
        Bit(true),
        Num(7),
        Num(1),
        Num(10),
        Num(requester),
        Num(1),
        Num(now),
        Num(2),
    ];
    let ctx = &plan.context;
    assert_eq!(ctx.arithmetic, "source_int_unresolved");
    assert_eq!(ctx.requires.len(), 1);
    if !read(&ctx.requires[0], &args, None).bit() {
        return None;
    }
    let output = read(&ctx.result_equals, &args, None).number();
    assert_eq!(plan.ensures.len(), 2);
    let results = [0, 1].map(|i| {
        let slot = &plan.ensures[i];
        assert_eq!(slot.index, i);
        assert_eq!(slot.conjuncts.len(), 1);
        read(&slot.conjuncts[0].formula, &args, Some(output)).bit()
    });
    Some((output, results))
}

#[test]
fn equal_deadline_refutes_only_the_inclusive_body_in_the_original_domain() {
    let both = [true, true];
    for (narrow, inclusive, at_expiry) in [
        (false, false, Some((10, both))),
        (false, true, Some((12, [true, false]))),
        (true, false, None),
        (true, true, None),
    ] {
        let source = renew_source(narrow, inclusive);
        let reviewed = build_integer(&source, OWNER).unwrap();
        assert!(matches!(
            inventory(&source, OWNER, Worker::NotRun),
            Err(Error::WrongType)
        ));
        assert_eq!(sample(&reviewed, 10, 7), at_expiry);
        assert_eq!(sample(&reviewed, 9, 7), Some((11, both)));
        assert_eq!(sample(&reviewed, 11, 7), Some((10, both)));
        assert_eq!(sample(&reviewed, 9, 8), Some((10, both)));
    }
}

#[test]
fn copied_slot_labels_cannot_hide_an_excluded_witness_or_a_repaired_body() {
    let source = renew_source(false, true);
    let approved = build_integer(&source, OWNER).unwrap();
    let restricted = build_integer(&renew_source(true, true), OWNER).unwrap();
    let repaired = build_integer(&renew_source(false, false), OWNER).unwrap();
    assert_eq!(sample(&approved, 10, 7), Some((12, [true, false])));
    let mut narrower = approved.clone();
    narrower.context.requires = restricted.context.requires;
    narrower.input_domain = restricted.input_domain;
    let mut other_body = approved.clone();
    other_body.context.result_equals = repaired.context.result_equals;
    assert_eq!(sample(&narrower, 10, 7), None);
    assert_eq!(sample(&other_body, 10, 7), Some((10, [true, true])));
    assert_ne!(narrower.input_domain, approved.input_domain);
    assert_eq!(other_body.input_domain, approved.input_domain);
    for copy in [narrower, other_body] {
        assert_eq!(copy.ensures, approved.ensures);
        assert_eq!(copy.context.owner, approved.context.owner);
        assert_eq!(
            approved.check_inventory(&source, &copy),
            Err(Error::ChangedContext),
        );
    }
}

#[test]
fn identical_body_and_domain_cannot_authorize_a_different_source_file() {
    let source = renew_source(false, false);
    let approved = build_integer(&source, OWNER).unwrap();
    let changed = format!("{source}\n");
    let reported = build_integer(&changed, OWNER).unwrap();
    assert_eq!(reported.input_domain, approved.input_domain);
    assert_eq!(
        reported.context.result_equals,
        approved.context.result_equals
    );
    assert_ne!(reported.context.owner.sha256, approved.context.owner.sha256);
    assert_eq!(
        approved.check_inventory(&source, &reported),
        Err(Error::ChangedContext),
    );
}

#[test]
fn signed_projection_rejects_a_changed_domain_before_testing_the_fragment() {
    use verum_source_proof::guard_intent::plan::difference::BoundPlan;
    let source = renew_source(false, true);
    let narrow = renew_source(true, true);
    let full = build_integer(&source, OWNER).unwrap();
    let restricted = build_integer(&narrow, OWNER).unwrap();
    // has_holder is Bool. Encoding true as the integer 1 must not grant
    // admission, even when this concrete assignment passes the precondition.
    let args = [1, 7, 1, 10, 7, 1, 10, 2];
    for (text, approved, other) in [(&source, &full, &restricted), (&narrow, &restricted, &full)] {
        assert!(matches!(
            BoundPlan::bind(text, approved, other, &args),
            Err(Error::ChangedContext)
        ));
        assert!(matches!(
            BoundPlan::bind(text, approved, approved, &args),
            Err(Error::Unsupported)
        ));
    }
}
