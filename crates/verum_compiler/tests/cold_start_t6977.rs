//! Regression tests for T6977 cold-start reachability batching and archive pruning.

use std::collections::HashSet;
use verum_ast::{FileId, prelude::inject_implicit_prelude_mount};
use verum_compiler::stdlib_reachability::{
    compute_reachable_stdlib_modules, compute_reachable_stdlib_modules_batch,
};
use verum_fast_parser::FastParser;

fn parse_with_prelude(id: u32, src: &str) -> verum_ast::Module {
    let mut m = FastParser::new()
        .parse_module_str(src, FileId::new(id))
        .expect("parse fixture");
    inject_implicit_prelude_mount(&mut m);
    m
}

#[test]
fn batch_reachability_equals_per_module_union_and_handles_empty() {
    let empty: Vec<&verum_ast::Module> = Vec::new();
    if let Some(empty_set) = compute_reachable_stdlib_modules_batch(empty) {
        assert!(empty_set.is_empty());
    }

    let modules = vec![
        parse_with_prelude(1, "fn main() -> Int { 1 + 2 }"),
        parse_with_prelude(2, "mount core.io.file.{read_to_string};\nfn helper() -> Int { 7 }"),
        parse_with_prelude(
            3,
            "fn timed() { let _ = core.time.Duration.from_secs(1); }",
        ),
        parse_with_prelude(4, "mount core.*;\nfn rooted() -> Int { 3 }"),
    ];

    let Some(batched) = compute_reachable_stdlib_modules_batch(modules.iter()) else {
        // Minimal build without embedded dep graph.
        return;
    };

    let mut expected: HashSet<String> = HashSet::new();
    for m in &modules {
        expected.extend(compute_reachable_stdlib_modules(m).expect("dep graph available"));
    }
    assert_eq!(batched, expected);
    assert!(batched.contains("core"));
}

#[test]
fn outline_and_routes_shapes_exclude_sqlite_and_tls13_bloat() {
    use verum_compiler::{CompilationPipeline, CompilerOptions, Session};

    if !verum_compiler::embedded_stdlib_vbc::has_runtime_archive() {
        // Source-only build without baked runtime.vbca; skip archive-pruning check.
        return;
    }

    let outline_src = r##"
mount core.prelude.*;
mount core.io.file.{read_to_string};

fn main() {
    let p = "input.txt".to_text();
    let rows = read_to_string(&p).unwrap().split("\n");
    let mut report: List<Text> = List.new();
    let mut idx = 0;
    while idx < rows.len() {
        let row = rows[idx].trim();
        if row.starts_with("# ") {
            report.push(row);
        }
        idx = idx + 1;
    }
    print(report.join("\n"));
}
"##;

    let mut session = Session::new(CompilerOptions {
        input: "<t6977_outline>".into(),
        ..Default::default()
    });
    let module = CompilationPipeline::new_interpreter(&mut session)
        .compile_string_to_vbc(outline_src)
        .expect("outline shape should compile cleanly");
    assert!(!session.has_errors(), "{}", session.format_diagnostics());

    let fn_names: Vec<&str> = module
        .functions
        .iter()
        .filter_map(|d| module.get_string(d.name))
        .collect();
    let has_sqlite = fn_names.iter().any(|n| n.contains("sqlite"));
    let has_tls13 = fn_names.iter().any(|n| n.contains("tls13"));
    let has_x509 = fn_names.iter().any(|n| n.contains("x509"));
    assert!(
        !has_sqlite && !has_tls13 && !has_x509,
        "outline shape should not pull SQLite/TLS13/X509 into VBC (total fns={})",
        fn_names.len()
    );

    // Negative control: user-defined type with a method matching a stdlib name
    // (`trim`) still compiles and preserves its own implementation.
    let shadow_src = r#"
mount core.prelude.*;
type CustomBox is { tag: Int };
implement CustomBox {
    fn trim(&self) -> Int { self.tag + 1 }
}
fn main() {
    let b = CustomBox { tag: 41 };
    let t = "  hi  ".trim();
    assert_eq(b.trim(), 42);
    assert_eq(t, "hi");
}
"#;
    let mut shadow_session = Session::new(CompilerOptions {
        input: "<t6977_shadow>".into(),
        ..Default::default()
    });
    let shadow_mod = CompilationPipeline::new_interpreter(&mut shadow_session)
        .compile_string_to_vbc(shadow_src)
        .expect("custom trim method alongside Text.trim must compile");
    assert!(
        !shadow_session.has_errors(),
        "{}",
        shadow_session.format_diagnostics()
    );
    assert!(!shadow_mod.bytecode.is_empty());
}
