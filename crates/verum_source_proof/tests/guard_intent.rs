use verum_proof::projection::{
    Atom::{Equal, Proposition},
    Projection,
};
use verum_source_proof::guard_intent::{Error, Predicate, Primitive, extract};

const GUARD: &str = r#"
@verify(formal)
fn guard(present: Bool, owner: Int, epoch: Int, deadline: Int, caller: Int, request: Int, now: Int) -> Bool
    requires epoch >= 0 && request >= 0 && now >= 0 && deadline >= 0
    ensures (request != epoch) -> !result
    ensures (now >= deadline) -> !result
    ensures (!present || caller != owner) -> !result
{
    present && owner == caller && epoch == request && now < deadline
}
"#;

#[test]
fn binds_the_full_source_but_only_projects_the_selected_goal() {
    let i = extract(GUARD, "guard", 0).unwrap();
    assert_eq!(i.clause_count, 3);
    assert_eq!(i.parameters.len(), 7);
    assert_eq!(i.parameters[0].1, Primitive::Bool);
    assert_eq!(i.denied, (5, 2));
    assert_eq!(i.premises[0].1, Predicate::Nonnegative(2));
    assert_eq!(i.factors[2].1, Predicate::Equal(2, 5));
    assert_eq!(i.factors[3].1, Predicate::Less(6, 3));
    let p = Projection {
        values: 6,
        propositions: 6,
        premises: &[0, 1, 2, 3],
        denied: (4, 1),
        conjunction: &[Proposition(4), Equal(0, 3), Equal(1, 4), Proposition(5)],
    };
    let j = p.produce().unwrap();
    i.check_binding(GUARD, &j.statement).unwrap();
    assert!(p.replay(&serde_json::to_vec(&j).unwrap()).unwrap().accepted);
    // A different valid abstract proof cannot bind this source.
    let other = Projection {
        denied: (0, 3),
        ..p
    }
    .produce()
    .unwrap();
    assert_eq!(
        i.check_binding(GUARD, &other.statement),
        Err(Error::ChangedRoot)
    );
    for n in [1, 2, 3] {
        assert!(extract(GUARD, "guard", n).is_err());
    }
}

#[test]
fn abstract_equality_is_insufficient_for_source_binding() {
    let reviewed = extract(GUARD, "guard", 0).unwrap();
    let root = reviewed.abstract_statement().unwrap();
    for changed in [
        GUARD.replace("now < deadline", "deadline < now"),
        GUARD.replace("epoch >= 0 && request >= 0", "request >= 0 && epoch >= 0"),
        GUARD.replace("request != epoch", "!(request == epoch)"),
        GUARD.replace("caller != owner", "request != owner"),
    ] {
        assert_eq!(
            extract(&changed, "guard", 0)
                .unwrap()
                .abstract_statement()
                .unwrap(),
            root
        );
        assert_eq!(
            reviewed.check_binding(&changed, &root),
            Err(Error::ChangedContext)
        );
    }
    let mut changed = reviewed.clone();
    changed.clause_span.start += 1;
    assert_eq!(
        changed.check_binding(GUARD, &root),
        Err(Error::ChangedContext)
    );
    changed = reviewed.clone();
    changed.checker = "foreign".into();
    assert_eq!(
        changed.check_binding(GUARD, &root),
        Err(Error::ChangedContext)
    );
}

#[test]
fn unsupported_inputs_never_yield_a_closed_guard_intent() {
    for (old, new) in [
        ("request: Int", "request: Unresolved"),
        ("request: Int", "request: Bool"),
        ("present: Bool", "result: Bool"),
        ("epoch >= 0", "epoch >= 1"),
        ("epoch >= 0", "trusted(epoch)"),
        ("epoch == request", "epoch == external"),
        ("epoch == request", "compare(epoch, request)"),
        ("caller != owner", "caller != unknown"),
        ("-> !result", "-> !present"),
        ("@verify(formal)", "@verify(runtime)"),
        (
            "requires epoch",
            "@ghost(extra: Int = epoch) requires epoch",
        ),
    ] {
        assert!(
            extract(&GUARD.replace(old, new), "guard", 0).is_err(),
            "{new}"
        );
    }
    for extra in [
        "mount other.helpers;",
        "type Wrapper is (Int);",
        "@verify(formal) fn extra(x: Int) -> Int;",
        "@verify(formal) fn guard(x: Int) -> Bool { x == x }",
    ] {
        assert!(
            extract(&format!("{extra}\n{GUARD}"), "guard", 0).is_err(),
            "{extra}"
        );
    }
}

#[test]
fn comments_and_ordinary_names_are_not_modifiers() {
    let reviewed = extract(GUARD, "guard", 0).unwrap();
    let root = reviewed.abstract_statement().unwrap();
    for source in [
        GUARD.replace("@verify(formal)", "@verify(/* ghost */ formal) // ghost fn"),
        GUARD.replace(
            "requires epoch",
            "/* @ghost(extra: Int = epoch) */ requires epoch",
        ),
        GUARD.replace("epoch: Int", "/* 1 * */ epoch: /* async */ Int"),
        GUARD.replace("owner", "ghost"),
        GUARD.replace("fn guard", "public fn guard"),
    ] {
        let intent = extract(&source, "guard", 0).unwrap();
        assert_eq!(intent.abstract_statement().unwrap(), root);
        assert_eq!(
            reviewed.check_binding(&source, &root),
            Err(Error::ChangedContext)
        );
    }
}

#[test]
fn erased_modifiers_cannot_become_plain_slots_or_runtime_clauses() {
    for (old, new) in [
        ("fn guard", "ghost /* declaration */ fn guard"),
        ("fn guard", "pure fn guard"),
        ("epoch: Int", "1 epoch: Int"),
        ("epoch: Int", "* epoch: Int"),
        ("epoch: Int", "epoch: async Int"),
        ("-> Bool", "-> async Bool"),
        ("@verify(formal)", "@verify((formal))"),
        ("@verify(formal)", "@verify(formal)]"),
        ("requires epoch", "@ghost requires epoch"),
        ("present && owner", "@inline present && owner"),
        ("epoch == request", "(epoch == request || present)"),
        ("ensures (request", "@ /* gap */ ghost ensures (request"),
        ("ensures (now", "@ghost ensures (now"),
    ] {
        let changed = GUARD.replace(old, new);
        assert_ne!(changed, GUARD);
        assert!(
            matches!(
                extract(&changed, "guard", 0),
                Err(Error::Unsupported | Error::Parse)
            ),
            "{new}"
        );
    }
}
