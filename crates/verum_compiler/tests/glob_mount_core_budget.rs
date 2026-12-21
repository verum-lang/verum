//! Regression tests for `T0828`: `mount core.*;` must NOT bypass the
//! reachability/archive prefix gates or drag in the entire standard library.

use std::collections::HashSet;
use verum_ast::FileId;
use verum_compiler::stdlib_reachability::compute_reachable_stdlib_modules;
use verum_fast_parser::VerumParser;
use verum_lexer::Lexer;

fn parse_module(src: &str) -> verum_ast::Module {
    let file_id = FileId::new(1);
    let lexer = Lexer::new(src, file_id);
    let parser = VerumParser::new();
    parser
        .parse_module(lexer, file_id)
        .expect("valid Verum test source")
}

#[test]
fn mount_core_glob_does_not_seed_whole_stdlib() {
    let bare = parse_module("fn main() -> Int { 7 }\n");
    let glob = parse_module("mount core.*;\nfn main() -> Int { 7 }\n");
    let precise = parse_module("mount core.collections.list.{List};\nfn main() -> Int { 7 }\n");

    let Some(bare_mods) = compute_reachable_stdlib_modules(&bare) else {
        // Minimal build without embedded stdlib dep graph.
        return;
    };
    let glob_mods = compute_reachable_stdlib_modules(&glob).expect("dep graph available");
    let precise_mods = compute_reachable_stdlib_modules(&precise).expect("dep graph available");

    // `mount core.*;` may include `"core"` itself as a non-expanding module
    // (at most +1 over bare prelude), NEVER hundreds/thousands of unrelated
    // stdlib modules via `core/mod.vr`'s glob re-exports.
    assert!(
        glob_mods.len() <= bare_mods.len() + 1,
        "mount core.*; expanded reachability from {} to {} modules (delta {})",
        bare_mods.len(),
        glob_mods.len(),
        glob_mods.len().saturating_sub(bare_mods.len())
    );
    assert!(
        glob_mods.len() <= precise_mods.len() + 1,
        "mount core.*; ({}) must not exceed precise mount ({}) + 1",
        glob_mods.len(),
        precise_mods.len()
    );

    // Negative control: unrelated heavy stdlib subsystems (database/mysql,
    // security/zk, net/quic) must NOT be pulled in by `mount core.*;`.
    let forbidden: HashSet<&str> = [
        "core.database.mysql.protocol",
        "core.database.postgres.protocol",
        "core.security.zk.groth16",
    ]
    .into_iter()
    .collect();
    for bad in forbidden {
        assert!(
            !glob_mods.contains(bad),
            "mount core.*; must not pull unrelated module {bad}"
        );
    }
}

#[test]
fn mount_core_glob_retains_core_module_for_direct_items() {
    let glob = parse_module("mount core.*;\nfn main() { let v = VERSION; }\n");
    let Some(glob_mods) = compute_reachable_stdlib_modules(&glob) else {
        return;
    };
    assert!(
        glob_mods.contains("core"),
        "mount core.*; must retain non-expanding `core` module so direct items like VERSION resolve"
    );
}
