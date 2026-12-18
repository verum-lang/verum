//! Project-sized mount paths must be independent of Rust call-stack depth.
#![cfg(feature = "codegen")]

use std::{fs, path::Path};
use verum_fast_parser::Parser;
use verum_vbc::codegen::{CodegenConfig, CodegenError, VbcCodegen};

fn chain(root: &Path, count: usize, inline: bool) {
    fs::write(root.join("mod.vr"), "module chain;").unwrap();
    for i in 0..count {
        let next = (i + 1) % count;
        let edge = if inline {
            format!("public module part {{ mount chain.node{next}.part.*; }}")
        } else {
            format!("mount chain.node{next}.next{next};")
        };
        fs::write(
            root.join(format!("node{i}.vr")),
            format!("module chain.node{i}; {edge} public fn next{i}() -> Int {{ 1 }}"),
        )
        .unwrap();
    }
}

fn resolve(root: &Path, entry: &str) -> Result<VbcCodegen, CodegenError> {
    let file = root.join("entry.vr");
    fs::write(&file, entry).unwrap();
    let module = Parser::new(entry).parse_module().unwrap();
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("chain.entry").with_validation());
    cg.compile_module_with_mounts(&module, file.to_str().unwrap(), root.to_str().unwrap())?;
    Ok(cg)
}

#[test]
fn file_cycle_reaches_last_declaration_once() {
    let dir = tempfile::tempdir().unwrap();
    chain(dir.path(), 1024, false);
    let compiled = resolve(dir.path(),
        "module chain.entry; mount chain.node0.next0; mount chain.node0.next0; fn start() -> Int { next0() }"
    ).unwrap();
    let exports = compiled.export_function_view();
    let mut declarations = verum_common::Set::new();
    for i in 0..1024 {
        let key = verum_common::Text::from(format!("chain.node{i}.next{i}"));
        let function = exports.get(&key).unwrap_or_else(|| panic!("missing {key}"));
        assert!(declarations.insert(function.id), "aliased {key}");
    }
    assert!(exports.contains_key(&"chain.entry.start".into()));
}

#[test]
fn inline_glob_cycle_resumes_the_enclosing_source() {
    let dir = tempfile::tempdir().unwrap();
    chain(dir.path(), 512, true);
    fs::write(
        dir.path().join("after.vr"),
        "module chain.after; public fn tail() -> Int { 73 }",
    )
    .unwrap();
    let compiled = resolve(dir.path(),
        "module chain.entry; mount chain.node0.part.*; mount chain.after.tail; fn start() -> Int { tail() }"
    ).unwrap();
    let exports = compiled.export_function_view();
    assert!(exports.contains_key(&"chain.after.tail".into()));
    for i in 0..512 {
        let key = verum_common::Text::from(format!("chain.node{i}.next{i}"));
        assert!(exports.contains_key(&key), "missing {key}");
    }
}

#[test]
fn excessive_work_reports_the_dependency_instead_of_a_partial_graph() {
    let dir = tempfile::tempdir().unwrap();
    chain(dir.path(), 4096, false);
    let error = resolve(dir.path(), "module chain.entry; mount chain.node0.next0;")
        .err()
        .expect("root and 4096 children exceed the active scan budget");
    let detail = error.to_string();
    assert!(
        detail.contains("4096 active modules") && detail.contains("chain.node4095"),
        "{detail}"
    );
}
