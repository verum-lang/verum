//! The ONE entry-point rule (`VbcModule::entry_main`), both polarities.
//!
//! Before the rule existed, a `module X;` header qualified `fn main`
//! into `X.main`; the interpreter said "No main function found" while
//! the AOT link kept the runtime shim's weak `verum_main` and the
//! binary silently exited 1 — a tier-identity violation on the very
//! first program a newcomer writes with a module header.

use verum_vbc::module::{EntryMain, FunctionDescriptor, ParamDescriptor, VbcModule};
use verum_vbc::types::{TypeId, TypeRef};

fn module_with_fns(names: &[&str]) -> VbcModule {
    let mut m = VbcModule::new("probe".to_string());
    for name in names {
        let sid = m.intern_string(name);
        m.functions.push(FunctionDescriptor::new(sid));
    }
    m
}

/// Same, but every listed function is given `arity` parameters — the
/// shape that tells a program's entry point apart from a foreign-ABI
/// shim that happens to be called `main`.
fn module_with_arities(entries: &[(&str, usize)]) -> VbcModule {
    let mut m = VbcModule::new("probe".to_string());
    for (name, arity) in entries {
        let sid = m.intern_string(name);
        let mut desc = FunctionDescriptor::new(sid);
        for i in 0..*arity {
            let pname = m.intern_string(&format!("p{i}"));
            desc.params.push(ParamDescriptor {
                name: pname,
                type_ref: TypeRef::Concrete(TypeId::I64),
                is_mut: false,
                default: None,
                type_name: pname,
            });
        }
        m.functions.push(desc);
    }
    m
}

#[test]
fn bare_main_wins_even_next_to_qualified_mains() {
    let m = module_with_fns(&["helper", "pp3.main", "main"]);
    assert_eq!(m.entry_main(), EntryMain::Unique { index: 2 });
}

#[test]
fn a_unique_qualified_main_is_the_entry() {
    let m = module_with_fns(&["helper", "pp3.main", "pp3.helper"]);
    assert_eq!(m.entry_main(), EntryMain::Unique { index: 1 });
}

#[test]
fn no_main_at_all_is_honest_none() {
    let m = module_with_fns(&["helper", "lib.compute"]);
    assert_eq!(m.entry_main(), EntryMain::None);
}

/// Ambiguity is SURFACED, never resolved by registration order.
#[test]
fn two_qualified_mains_are_ambiguous() {
    let m = module_with_fns(&["a.main", "b.main"]);
    match m.entry_main() {
        EntryMain::Ambiguous { candidates } => {
            assert_eq!(candidates, vec!["a.main".to_string(), "b.main".to_string()]);
        }
        other => panic!("expected Ambiguous, got {other:?}"),
    }
}

/// `main` as a SUFFIX of a longer identifier is not an entry
/// (`domain` ends with "main"; `x.remain` does not even end with
/// ".main") — the rule matches the path segment, not the substring.
#[test]
fn suffix_lookalikes_are_not_entries() {
    let m = module_with_fns(&["domain", "x.remain", "chain"]);
    assert_eq!(m.entry_main(), EntryMain::None);
}

// ---------------------------------------------------------------------
// A platform shim must never compete with the program entry
// ---------------------------------------------------------------------
//
// An executable can supply only an owned List<Text> or no arguments.
// It must still exclude the platform main(argc, argv) and unrelated
// functions that happen to be named main.

fn application_arguments(base: TypeId) -> TypeRef {
    TypeRef::Instantiated {
        base,
        args: vec![TypeRef::Concrete(TypeId::TEXT)],
    }
}

#[test]
fn argument_list_competes_only_with_real_application_entries() {
    let mut module = module_with_arities(&[("darwin_entry.main", 2), ("app.main", 1)]);
    module.functions[1].params[0].type_ref = application_arguments(TypeId::LIST);
    assert_eq!(module.entry_main(), EntryMain::Unique { index: 1 });
    let name = module.intern_string("other.main");
    module.functions.push(FunctionDescriptor::new(name));
    assert!(matches!(module.entry_main(), EntryMain::Ambiguous { .. }));
    assert_eq!(
        module.entry_main_for(Some("app.main")),
        EntryMain::Unique { index: 1 }
    );
}

#[test]
fn relocated_list_requires_its_exact_source_owner() {
    use verum_vbc::types::{TypeDescriptor, TypeKind};

    let mut module = module_with_arities(&[("main", 1)]);
    let base = TypeId(3937);
    let mut list = TypeDescriptor {
        id: base,
        name: module.intern_string("List"),
        origin_module: Some(module.intern_string("core.collections.list")),
        kind: TypeKind::Record,
        ..TypeDescriptor::default()
    };
    list.type_params.push(Default::default());
    module.types.push(list);
    module.functions[0].params[0].type_ref = application_arguments(base);
    assert_eq!(module.entry_main(), EntryMain::Unique { index: 0 });
    for impostor in ["core.collections", "project.collections.list", ""] {
        module.types[0].origin_module = Some(module.intern_string(impostor));
        assert_eq!(module.entry_main(), EntryMain::None);
    }
}

#[test]
fn pretty_spelling_cannot_make_an_incompatible_parameter_callable() {
    let mut module = module_with_arities(&[("main", 1)]);
    module.functions[0].params[0].type_name = module.intern_string("List<Text>");
    for ty in [
        TypeRef::Concrete(TypeId::LIST),
        application_arguments(TypeId::BYTE_LIST),
        TypeRef::Instantiated {
            base: TypeId::LIST,
            args: vec![TypeRef::Concrete(TypeId::INT)],
        },
        TypeRef::Instantiated {
            base: TypeId::LIST,
            args: vec![application_arguments(TypeId::LIST)],
        },
    ] {
        module.functions[0].params[0].type_ref = ty;
        assert_eq!(module.entry_main(), EntryMain::None);
    }
    module.functions[0].params[0].type_ref = application_arguments(TypeId::LIST);
    module.functions[0].parent_type = Some(TypeId::INT);
    assert_eq!(module.entry_main(), EntryMain::None);
}

#[test]
fn a_parameterised_main_is_not_a_candidate() {
    // The shape that made every `module X;` program ambiguous:
    // the platform shim against the program's own entry.
    let m = module_with_arities(&[("darwin_entry.main", 2), ("app.main", 0)]);
    assert_eq!(m.entry_main(), EntryMain::Unique { index: 1 });
}

#[test]
fn a_parameterised_bare_main_is_not_the_entry_either() {
    let m = module_with_arities(&[("main", 2), ("app.main", 0)]);
    assert_eq!(
        m.entry_main(),
        EntryMain::Unique { index: 1 },
        "a bare `main` taking arguments cannot be called as the entry, \
         so it must not outrank one that can"
    );
}

/// The negative pole. Without it, a rule that rejected EVERY `main`
/// would satisfy both assertions above by finding nothing at all.
#[test]
fn a_zero_argument_main_is_still_the_entry() {
    let m = module_with_arities(&[("helper", 3), ("app.main", 0)]);
    assert_eq!(m.entry_main(), EntryMain::Unique { index: 1 });
}

/// And ambiguity between two REAL entries is still surfaced — the
/// arity rule narrows the candidate set, it does not resolve ties.
#[test]
fn two_zero_argument_qualified_mains_are_still_ambiguous() {
    let m = module_with_arities(&[("a.main", 0), ("b.main", 0), ("shim.main", 2)]);
    match m.entry_main() {
        EntryMain::Ambiguous { candidates } => {
            assert_eq!(candidates, vec!["a.main".to_string(), "b.main".to_string()]);
        }
        other => panic!("expected Ambiguous, got {other:?}"),
    }
}

#[test]
fn project_entry_excludes_both_dependencies_and_never_falls_back() {
    let module = module_with_arities(&[
        ("widget.main.main", 0),
        ("consumer.main.main", 0),
        ("another.main.main", 0),
        ("invalid.main.main", 1),
        ("main", 0),
    ]);
    assert_eq!(
        module.entry_main_for(Some("consumer.main.main")),
        EntryMain::Unique { index: 1 }
    );
    assert_eq!(module.entry_main_for(Some("missing.main")), EntryMain::None);
    assert_eq!(
        module.entry_main_for(Some("invalid.main.main")),
        EntryMain::None
    );
}

#[test]
fn duplicate_declarations_of_the_project_entry_are_ambiguous() {
    let module = module_with_fns(&["app.main", "lib.main", "app.main"]);
    assert!(matches!(
        module.entry_main_for(Some("app.main")),
        EntryMain::Ambiguous { .. }
    ));
}

#[test]
fn explicit_runner_name_never_changes_implicit_discovery() {
    let module = module_with_fns(&["suite.main", "suite.runner", "other.runner"]);
    assert_eq!(module.entry_main(), EntryMain::Unique { index: 0 });
    assert_eq!(module.entry_main_for(Some("suite.runner")), EntryMain::Unique { index: 1 });
    assert_eq!(module.entry_main_for(Some("runner")), EntryMain::None);
    let duplicate = module_with_fns(&["suite.runner", "suite.runner"]);
    assert!(matches!(duplicate.entry_main_for(Some("suite.runner")), EntryMain::Ambiguous { .. }));
    let invalid = module_with_arities(&[("suite.runner", 1), ("main", 0)]);
    assert_eq!(invalid.entry_main_for(Some("suite.runner")), EntryMain::None);
}
