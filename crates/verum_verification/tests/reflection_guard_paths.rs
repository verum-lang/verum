//! Both source positions use the same path and closure rules.
use verum_ast::{FileId, ItemKind};
use verum_fast_parser::FastParser;
use verum_smt::expr_to_smtlib::{ReflectionTypeEnv, try_reflect_function_with_env};
use verum_smt::refinement_reflection::RefinementReflectionRegistry;

#[test]
fn path_prefix_does_not_replace_a_guard_or_body_dependency() {
    let module = FastParser::new()
        .parse_module_str(
            "type Light is Red | Green;
             fn path_ready(n: Int) -> Bool { n > 0 }
             fn guarded(n: Int) -> Int requires path_ready(n) { n }
             fn in_body(n: Int) -> Bool { path_ready(n) }
             fn downstream(n: Int) -> Int { guarded(n) }
             fn bound(path_n: Int) -> Int requires path_n > 0 { path_n }
             fn light(c: Light) -> Int requires c == Light.Red { 7 }",
            FileId::new(0),
        )
        .unwrap();
    let env = ReflectionTypeEnv::from_module(&module);
    let mut registry = RefinementReflectionRegistry::new();
    registry.register_variant_type_name("Light".into());
    let mut withheld = None;
    for item in &module.items {
        if let ItemKind::Function(f) = &item.kind {
            let entry = try_reflect_function_with_env(f, &env).unwrap();
            if f.name.as_str() == "path_ready" {
                withheld = Some(entry);
            } else {
                registry.register(entry).unwrap();
            }
        }
    }
    let drops = registry.open_entry_drops();
    assert_eq!(drops.len(), 3, "{drops:?}");
    for (name, missing) in [
        ("guarded", "path_ready"),
        ("in_body", "path_ready"),
        ("downstream", "guarded"),
    ] {
        assert!(
            drops
                .iter()
                .any(|d| d.name.as_str() == name && d.missing_symbol.as_str() == missing)
        );
    }
    let block = registry.to_smtlib_block();
    assert!(block.as_str().contains("(declare-fun bound (Int) Int)"));
    assert!(!block.as_str().contains("(declare-const path_n "));
    let sort = registry.path_const_sort("path_Light.Red");
    assert_ne!(sort, "Int");
    assert!(
        block
            .as_str()
            .contains(&format!("(declare-const path_Light.Red {sort})"))
    );
    assert!(block.as_str().contains("(declare-fun light "));
    registry.register(withheld.unwrap()).unwrap();
    assert!(registry.open_entry_drops().is_empty());
    let block = registry.to_smtlib_block();
    assert!(
        block
            .as_str()
            .contains("(declare-fun path_ready (Int) Bool)")
    );
    assert!(!block.as_str().contains("(declare-const path_ready "));
}
