//! A fresh codegen needs the embedded aliases once, even with no archive imports.

use std::process::Command;
use verum_ast::FileId;
use verum_common::Text;
use verum_compiler::{
    api::compile_script_to_vbc,
    archive_ctx_loader::ArchiveCtxCache,
    embedded_stdlib_metadata::has_runtime_metadata,
    embedded_stdlib_vbc::{get_runtime_archive, has_runtime_archive},
};
use verum_fast_parser::VerumParser;
use verum_lexer::Lexer;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};

#[test]
fn script_seeds_embedded_aliases_once() {
    if !has_runtime_archive() && !has_runtime_metadata() {
        return; // Bootstrap build without a baked standard library.
    }
    // Use the existing import trace in an isolated process. Checking the
    // finished table alone would miss a second, idempotent full-index walk.
    const CHILD: &str = "VERUM_TEST_SCRIPT_ALIAS_TRACE";
    if std::env::var_os(CHILD).is_some() {
        compile_script_to_vbc(r#"print("hello");"#).expect("compile a standalone script");
        return;
    }
    let output = Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "script_seeds_embedded_aliases_once",
            "--nocapture",
        ])
        .env(CHILD, "1")
        .env("VERUM_TRACE_STUB", "Byte")
        .env_remove("VERUM_STDLIB_PATH")
        .output()
        .unwrap();
    let log = Text::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{log}");
    let mut imports = log
        .as_str()
        .lines()
        .filter(|line| line.starts_with("[alias-import]"));
    let first = imports.next().expect("missing embedded alias pass");
    assert!(first.contains("Byte→UInt8"), "{log}");
    assert!(imports.next().is_none(), "duplicate alias pass: {log}");
}

#[test]
fn empty_harvest_still_imports_renames_and_preserves_explicit_aliases() {
    if !has_runtime_archive() && !has_runtime_metadata() {
        return;
    }
    let cache = ArchiveCtxCache::new(get_runtime_archive().expect("embedded archive"));
    let file = FileId::new(1);
    let module = VerumParser::new()
        .parse_module(Lexer::new("fn main() {}", file), file)
        .unwrap();
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("app"));
    codegen.initialize();
    codegen.import_type_aliases(&[("Byte".into(), "InjectedByte".into())].into());

    let counts = cache
        .apply_lazy_with_types(&mut codegen, &module, &[])
        .unwrap();
    assert_eq!(counts, (0, 0));
    assert_eq!(codegen.resolve_type_alias("Byte"), "InjectedByte");
    assert_eq!(codegen.resolve_type_alias("Constraint"), "LayoutConstraint");
}
