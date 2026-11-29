//! Source and validated wire retire live input owners before resuming a handler.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

#[test]
fn nested_unwind_retires_only_the_owners_still_in_each_callee() {
    let module = joined_task::module_from_units("base/protocols.vr Drop", "base/protocols.vr",
        include_str!("fixtures/unwound_owners.vr"), &[]);
    joined_task::check_both_images(module, "core.base.protocols.main", 73);
}

#[test]
fn secondary_failures_report_in_drop_order_and_preserve_the_original() {
    let module = joined_task::module_from_units("base/protocols.vr Drop\nintrinsics/control.vr panic_impl",
        "base/protocols.vr", include_str!("fixtures/secondary_drop.vr"), &[]);
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for (layer, module) in [("source", module), ("wire", wire)] {
        let entry = module.find_function_by_name("core.base.protocols.observe_recovery").unwrap();
        let unhandled = module.find_function_by_name("core.base.protocols.unhandled").unwrap();
        let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(module.into()).unwrap();
        vm.state.enable_output_capture();
        vm.run_global_ctors().unwrap();
        let value = vm.execute_function(entry).unwrap_or_else(|error| panic!("{layer}: {error}"));
        assert_eq!(value.try_as_i64(), Some(73), "{layer}: {}", vm.state.get_stderr());
        let diagnostics: verum_common::List<_> = vm.state.get_stderr().lines().collect();
        assert_eq!(diagnostics.len(), 2, "{layer}: {diagnostics:?}");
        assert!(diagnostics[0].contains("Fragile during unwind:") && diagnostics[0].contains("99"),
            "{layer}: {diagnostics:?}");
        assert!(diagnostics[1].contains("release failed at secondary.vr:12:7"), "{layer}: {diagnostics:?}");
        let _ = vm.state.take_stderr();
        let error = vm.execute_function(unhandled).unwrap_err();
        assert!(error.to_string().ends_with("unhandled exception: 17"), "{layer}: {error}");
        assert_eq!(vm.state.get_stderr().lines().count(), 2, "{layer}");
    }
}
