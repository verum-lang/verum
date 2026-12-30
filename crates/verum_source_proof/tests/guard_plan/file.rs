//! The same four inventories form a complete selection or an incomplete file.
use super::SOURCE;
use verum_common::List;
use verum_source_proof::guard_intent::{
    Error,
    plan::{
        build, build_integer,
        file::{Coverage, CoverageError, FilePlan, Scope},
    },
};

#[test]
fn four_matching_functions_cannot_close_a_five_declaration_file() {
    let names = [
        "acquire_next_fence",
        "acquire_deadline",
        "renew_deadline",
        "release_keeps_fence",
    ];
    let guard = "authorize_write_guard";
    // Both scopes are chosen by the reviewer before constructing any reply.
    let full = FilePlan::prepare(SOURCE, Scope::WholeFile).unwrap();
    let selected = FilePlan::prepare(SOURCE, Scope::Only(&names)).unwrap();
    assert_eq!(full.plans().len(), 5);
    assert_eq!(selected.plans().len(), 4);
    let mut reply: List<_> = names
        .iter()
        .rev()
        .map(|name| build_integer(SOURCE, name).unwrap())
        .collect();
    assert_eq!(
        selected.check_inventory(SOURCE, reply.as_slice()),
        Ok(Coverage {
            whole_file: false,
            declared: 5,
            expected: 4,
            matched: 4
        }),
    );
    assert_eq!(
        full.check_inventory(SOURCE, reply.as_slice()),
        Err(CoverageError::Missing {
            declaration: guard.into(),
            expected: 5,
            matched: 4
        }),
    );
    reply.push(build(SOURCE, guard).unwrap());
    assert_eq!(
        full.check_inventory(SOURCE, reply.as_slice()),
        Ok(Coverage {
            whole_file: true,
            declared: 5,
            expected: 5,
            matched: 5
        }),
    );
    assert_eq!(
        selected.check_inventory(SOURCE, reply.as_slice()),
        Err(CoverageError::Unexpected(guard.into())),
    );
    let mut duplicate = reply.clone();
    duplicate[4] = reply[0].clone();
    assert_eq!(
        full.check_inventory(SOURCE, duplicate.as_slice()),
        Err(CoverageError::Duplicate(names[3].into())),
    );
    assert_eq!(
        full.check_inventory(&format!("{SOURCE}\n"), reply.as_slice()),
        Err(CoverageError::ChangedSource),
    );
    // Fully preserved labels and postconditions with a missing input premise.
    reply[1].input_domain.premise_ids.clear();
    assert_eq!(
        full.check_inventory(SOURCE, reply.as_slice()),
        Err(CoverageError::ChangedPlan("renew_deadline".into())),
    );
    for bad in [&[][..], &["absent"][..]] {
        assert!(matches!(
            FilePlan::prepare(SOURCE, Scope::Only(bad)),
            Err(Error::Missing)
        ));
    }
    assert!(matches!(
        FilePlan::prepare(SOURCE, Scope::Only(&[guard, guard])),
        Err(Error::Duplicate),
    ));
}

const KEPT: &str = "@verify(formal) fn scope_leaf(x: Int) -> Int ensures result == x { x }";
const OTHER: &str = "@verify(formal) fn scope_other(x: Int) -> Int ensures result == x { x }";

#[test]
fn whole_file_cannot_skip_an_unplanned_sibling_or_a_nested_module() {
    let selected = ["scope_leaf"];
    for (sibling, reason) in [
        (
            "@verify(formal) fn scope_other(x: Int) -> Int { x }",
            Error::Missing,
        ),
        (
            "@verify(formal) fn scope_other(x: Int) -> Int ensures result == x \
          { let y = x; y }",
            Error::Unsupported,
        ),
    ] {
        let source = format!("{KEPT}\n{sibling}");
        assert_eq!(
            FilePlan::prepare(&source, Scope::WholeFile).unwrap_err(),
            reason
        );
        let scope = FilePlan::prepare(&source, Scope::Only(&selected)).unwrap();
        let reply = [build_integer(&source, selected[0]).unwrap()];
        assert_eq!(
            scope.check_inventory(&source, &reply),
            Ok(Coverage {
                whole_file: false,
                declared: 2,
                expected: 1,
                matched: 1
            }),
        );
    }
    // Reject the unsupported item rather than claiming a flat census.
    let nested = format!("{KEPT}\nmodule scope_nested {{ {OTHER} }}");
    let forward = format!("{KEPT}\n@verify(formal) fn scope_other(x: Int) -> Int;");
    for source in [&nested, &forward] {
        for which in [Scope::WholeFile, Scope::Only(&selected)] {
            assert_eq!(
                FilePlan::prepare(source, which).unwrap_err(),
                Error::Unsupported
            );
        }
    }
}

#[test]
fn duplicate_declarations_and_unselected_mode_changes_are_not_filtered_out() {
    let selected = ["scope_leaf"];
    let duplicate = format!("{KEPT}\n{OTHER}\n{OTHER}");
    for which in [Scope::WholeFile, Scope::Only(&selected)] {
        assert_eq!(
            FilePlan::prepare(&duplicate, which).unwrap_err(),
            Error::Duplicate
        );
    }
    for strategy in ["proof", "thorough", "certified", "formal, thorough"] {
        let sibling = OTHER.replace("formal", strategy);
        let source = format!("{KEPT}\n{sibling}");
        for which in [Scope::WholeFile, Scope::Only(&selected)] {
            assert_eq!(
                FilePlan::prepare(&source, which).unwrap_err(),
                Error::Unsupported
            );
        }
    }
}

#[test]
fn matching_names_modes_and_ids_do_not_bind_a_changed_formula() {
    use verum_source_proof::guard_intent::plan::{IntOp, Op};
    let approved = FilePlan::prepare(KEPT, Scope::WholeFile).unwrap();
    let original = build_integer(KEPT, "scope_leaf").unwrap();
    let reply = std::slice::from_ref(&original);
    assert_eq!(
        approved.check_inventory(KEPT, reply),
        Ok(Coverage {
            whole_file: true,
            declared: 1,
            expected: 1,
            matched: 1
        }),
    );
    let one = FilePlan::prepare(KEPT, Scope::Only(&["scope_leaf"])).unwrap();
    assert_eq!(
        one.check_inventory(KEPT, reply),
        Ok(Coverage {
            whole_file: false,
            declared: 1,
            expected: 1,
            matched: 1
        }),
    );
    let changed = Err(CoverageError::ChangedPlan("scope_leaf".into()));
    let mut candidate = original.clone();
    let first = &mut candidate.ensures[0].conjuncts[0].formula.postfix[0];
    assert_eq!(*first, Op::Result);
    *first = Op::Integer(IntOp::Constant(1));
    assert_eq!(candidate.context, original.context);
    assert_eq!(candidate.input_domain, original.input_domain);
    assert_eq!(candidate.ensures[0].id, original.ensures[0].id);
    assert_eq!(
        candidate.ensures[0].conjuncts[0].id,
        original.ensures[0].conjuncts[0].id
    );
    assert_eq!(approved.check_inventory(KEPT, &[candidate]), changed);
    for label in ["proof", "thorough", "certified"] {
        let mut copy = original.clone();
        copy.context.declared_mode = label;
        assert_eq!(approved.check_inventory(KEPT, &[copy]), changed);
    }
}
