#![cfg(all(target_os = "macos", feature = "ffi"))]

#[path = "support/stdlib_client.rs"]
mod stdlib_client;

use verum_vbc::interpreter::Interpreter;

#[test]
fn cached_tid_belongs_to_the_current_live_mapping() {
    let src = stdlib_client::module(
        include_str!("fixtures/darwin_tls_id.symbols"),
        include_str!("fixtures/darwin_tls_id.vr"),
    );
    let bytes = verum_vbc::serialize::serialize_module(&src).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for module in [src, wire] {
        let entry = module
            .find_function_by_name("darwin_tls_client.probe_current")
            .unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
}

#[test]
fn missing_pure_declaration_proof_is_still_rejected_at_serialization() {
    use verum_ast::FileId;
    use verum_fast_parser::FastParser;
    use verum_vbc::codegen::{ItemFailurePolicy, VbcCodegen};

    #[path = "support/selected_stdlib.rs"]
    mod selected_stdlib;

    let mut units: verum_common::List<_> = include_str!("fixtures/darwin_tls_id.symbols")
        .lines()
        .enumerate()
        .map(|(index, line)| {
            let (path, names) = line.split_once(' ').unwrap();
            selected_stdlib::source_unit(path, names, index)
        })
        .collect();
    units.push(
        FastParser::new()
            .parse_module_str(include_str!("fixtures/darwin_tls_id.vr"), FileId::new(100))
            .unwrap(),
    );
    // Deliberately omit `checked_stdlib::check_pure_declarations(&mut units)` so
    // pure suppliers carry no checked proof evidence.
    let inputs: verum_common::List<_> = units.iter().collect();
    let mut codegen = VbcCodegen::new();
    codegen.initialize();
    codegen.collect_unit_declarations(&inputs).unwrap();
    codegen.resolve_pending_imports();
    codegen
        .compile_unit_items(&inputs, ItemFailurePolicy::Strict)
        .unwrap();
    let module = codegen.finalize_module().unwrap();
    let err = verum_vbc::serialize::serialize_module(&module)
        .expect_err("missing pure write declaration proof must be rejected");
    let message = err.to_string();
    assert!(
        message.contains("is_err") && message.contains("lacks checked pure write evidence"),
        "unexpected serialization rejection: {message}"
    );
}
