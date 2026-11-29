#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

#[test]
fn owned_blocks_survive_advancement_and_errors_preserve_the_cursor() {
    let module = joined_task::module_with_rosters(
        "encoding/pem.vr",
        &joined_task::probe_source("pem_reader.vr"),
        &["pem_reader.symbols"],
    );
    for probe in ["probe_stream", "probe_retry"] {
        joined_task::check_both_images(module.clone(), &format!("core.encoding.pem.{probe}"), 73);
    }
}

#[test]
fn the_reader_checks_the_entire_input_budget_before_scanning() {
    let source = joined_task::module_with_rosters(
        "encoding/pem.vr", &joined_task::probe_source("pem_reader.vr"), &["pem_reader.symbols"],
    );
    let wire = verum_vbc::serialize::serialize_module(&source).unwrap();
    let limit = 64 * 1024 * 1024;
    let text = "x".repeat(limit + 1);
    for module in [source, verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap()] {
        let entry = module.find_function_by_name("core.encoding.pem.check_input_size").unwrap();
        let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        for (length, expected) in [(limit, 0), (limit + 1, (limit + 1) as i64)] {
            let argument = vm.alloc_string(&text[..length]).unwrap();
            let result = vm.execute_function_with_args(entry, &[argument]).unwrap();
            assert_eq!(result.try_as_i64(), Some(expected));
        }
    }
}
