//! Reproduce the alias-binding boundary with parsed input and the public
//! proof engine. No SMT-LIB is constructed or edited by this test.
use verum_ast::{FileId, FunctionDecl, ItemKind, Module};
use verum_fast_parser::FastParser;
use verum_smt::context::Context;
use verum_smt::expr_to_smtlib::{ReflectionTypeEnv, try_reflect_function_with_env};
use verum_smt::proof_search::{ProofGoal, ProofSearchEngine};
use verum_smt::refinement_reflection::RefinementReflectionRegistry;

fn function(module: &Module, index: usize) -> &FunctionDecl {
    let ItemKind::Function(f) = &module.items[index].kind else {
        panic!("expected function at index {index}")
    };
    f
}

fn mounted(keep_local: bool) -> (Module, RefinementReflectionRegistry) {
    let provider = FastParser::new()
        .parse_module_str(
            "public pure fn bounded(n: Int) -> Int requires n > 0 requires n < 3 { n + 7 }",
            FileId::new(0),
        )
        .unwrap();
    let local = if keep_local {
        "fn bounded(n: Int) -> Int { 42 }"
    } else {
        ""
    };
    let client = FastParser::new()
        .parse_module_str(
            &format!(
                "mount provider.bounded as remote;
                 fn claims() -> Int
                     ensures remote(1) == 8
                     ensures remote(0) == 42
                     ensures remote(3) == 42
                 {{ 0 }}
                 {local}"
            ),
            FileId::new(1),
        )
        .unwrap();
    let ItemKind::Mount(mount) = &client.items[0].kind else {
        panic!("missing mount")
    };
    let env = ReflectionTypeEnv::from_module(&client);
    let mut registry = RefinementReflectionRegistry::new();
    if keep_local {
        let local = try_reflect_function_with_env(function(&client, 2), &env).unwrap();
        registry.register(local).unwrap();
    }

    // Same order as VerifyCommand::verify_module for a resolved mount.
    let declaration = function(&provider, 0);
    assert_eq!(declaration.requires.len(), 2);
    let mut imported = try_reflect_function_with_env(declaration, &env).unwrap();
    imported.name = mount.alias.as_ref().unwrap().name.clone();
    registry.register(imported).unwrap();
    (client, registry)
}

#[test]
fn renamed_partial_helper_must_not_capture_a_same_named_local_function() {
    let (client, registry) = mounted(true);
    assert!(registry.open_entry_drops().is_empty());
    let mut engine = ProofSearchEngine::new();
    engine.set_reflection_registry(registry);
    let ctx = Context::new();
    let claims = &function(&client, 1).ensures;
    assert_eq!(claims.len(), 3);
    let answers = [0, 1, 2].map(|index| {
        let goal = ProofGoal::new(claims[index].clone());
        engine.try_smt_discharge(&ctx, &goal).unwrap().is_some()
    });
    // No value is specified at either endpoint. In particular neither
    // endpoint must have the value returned by the unrelated local helper.
    assert_eq!(answers, [true, false, false]);
}

#[test]
fn renamed_partial_helper_must_be_available_without_the_original_symbol() {
    let (client, registry) = mounted(false);
    assert!(registry.open_entry_drops().is_empty());
    let mut engine = ProofSearchEngine::new();
    engine.set_reflection_registry(registry);
    let goal = ProofGoal::new(function(&client, 1).ensures[0].clone());
    assert!(engine.try_smt_discharge(&Context::new(), &goal).unwrap().is_some());
}

#[test]
fn an_untranslatable_second_clause_must_not_leave_the_first_as_the_guard() {
    let module = FastParser::new()
        .parse_module_str(
            "pure fn shifted(n: Int) -> Int requires n > 0 requires (n << 1) < 8 { n + 7 }
             fn ordinary(n: Int) -> Int requires n > 0 requires (n << 1) < 8 { n + 7 }
             fn observe() -> Int ensures shifted(4) == 11 { 0 }",
            FileId::new(0),
        )
        .unwrap();
    let env = ReflectionTypeEnv::from_module(&module);
    let pure = function(&module, 0);
    assert_eq!(pure.requires.len(), 2);
    let entry = try_reflect_function_with_env(pure, &env).unwrap();
    assert!(entry.body_smtlib.is_empty());
    assert!(try_reflect_function_with_env(function(&module, 1), &env).is_none());
    let mut registry = RefinementReflectionRegistry::new();
    registry.register(entry).unwrap();
    let mut engine = ProofSearchEngine::new();
    engine.set_reflection_registry(registry);
    let goal = ProofGoal::new(function(&module, 2).ensures[0].clone());
    assert!(engine.try_smt_discharge(&Context::new(), &goal).unwrap().is_none());
}

#[test]
fn path_prefixed_parameter_and_mounted_guard_keep_their_own_bindings() {
    let provider = FastParser::new()
        .parse_module_str(
            "public pure fn ready(path_n: Int) -> Bool { path_n > 0 }",
            FileId::new(0),
        )
        .unwrap();
    let client = FastParser::new()
        .parse_module_str(
            "mount provider.ready as path_ready;
             fn guarded(path_n: Int) -> Int requires path_ready(path_n) { path_n + 7 }
             fn observe() -> Int ensures guarded(1) == 8 ensures guarded(0) == 7 { 0 }",
            FileId::new(1),
        )
        .unwrap();
    let ItemKind::Mount(mount) = &client.items[0].kind else {
        panic!("missing mount")
    };
    let env = ReflectionTypeEnv::from_module(&client);
    let mut registry = RefinementReflectionRegistry::new();
    registry
        .register(try_reflect_function_with_env(function(&client, 1), &env).unwrap())
        .unwrap();
    let drops = registry.open_entry_drops();
    assert_eq!(drops.len(), 1);
    assert_eq!(drops[0].missing_symbol.as_str(), "path_ready");

    let mut imported = try_reflect_function_with_env(function(&provider, 0), &env).unwrap();
    imported.name = mount.alias.as_ref().unwrap().name.clone();
    registry.register(imported).unwrap();
    assert!(registry.open_entry_drops().is_empty());
    let block = registry.to_smtlib_block();
    assert!(
        block
            .as_str()
            .contains("(declare-fun path_ready (Int) Bool)")
    );
    assert!(!block.as_str().contains("(declare-const path_"));
    let mut engine = ProofSearchEngine::new();
    engine.set_reflection_registry(registry);
    for (i, expected) in [(0, true), (1, false)] {
        let goal = ProofGoal::new(function(&client, 2).ensures[i].clone());
        let answer = engine.try_smt_discharge(&Context::new(), &goal).unwrap();
        assert_eq!(answer.is_some(), expected);
    }
}
