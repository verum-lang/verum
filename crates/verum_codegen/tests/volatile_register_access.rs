#![cfg(target_os = "macos")]

#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

use verum_llvm::{
    OptimizationLevel,
    passes::PassBuilderOptions,
    targets::{CodeModel, RelocMode, Target, TargetMachine},
};

#[test]
fn optimized_volatile_register_access_preserves_width_and_adjacent_bytes() {
    let source = r#"
        @intrinsic("volatile_load")
        fn read_register<T>(p: *volatile T) -> T;
        @intrinsic("volatile_store")
        fn write_register<T>(p: *volatile mut T, value: T);
        fn main() -> Int {
            let mut cells: [Byte; 8] = [91, 91, 91, 91, 91, 91, 91, 91];
            let p = &mut cells[2] as *volatile mut UInt16;
            write_register<UInt16>(p, 0xC3C3_u16);
            let first = read_register<UInt16>(p as *volatile UInt16);
            let second = read_register<UInt16>(p as *volatile UInt16);
            if first != 0xC3C3_u16 || second != first { return 1; }
            if cells[1] != 91 || cells[4] != 91 || cells[7] != 91 { return 2; }
            if cells[2] != 195 || cells[3] != 195 { return 3; }
            73
        }
    "#;
    source_image::run_with(source, |module| {
        let triple = TargetMachine::get_default_triple();
        let machine = Target::from_triple(&triple)
            .unwrap()
            .create_target_machine(
                &triple,
                "generic",
                "",
                OptimizationLevel::Aggressive,
                RelocMode::PIC,
                CodeModel::Default,
            )
            .unwrap();
        module
            .run_passes("default<O3>", &machine, PassBuilderOptions::create())
            .unwrap();
        let ir = module.print_to_string().to_string();
        assert!(
            ir.contains("store volatile i16"),
            "missing 16-bit volatile write"
        );
        assert!(
            ir.contains("load volatile i16"),
            "missing 16-bit volatile read"
        );
    });
}

#[test]
fn addressed_locals_keep_their_declared_native_representation() {
    source_image::run_with(
        include_str!("../../verum_vbc/tests/fixtures/volatile_local_storage.vr"),
        |_| {},
    );
}

#[test]
fn writing_through_a_shared_local_register_address_is_refused() {
    let module = source_image::module(include_str!(
        "../../verum_vbc/tests/fixtures/volatile_readonly_local.vr"
    ));
    let run = source_image::execute_module(module, |_| {});
    assert!(
        !run.status.success() && run.status.code() != Some(73),
        "{:?}",
        run.status
    );
    let diagnostics = verum_common::Text::from_utf8_lossy(&run.stderr);
    assert!(
        diagnostics.contains("write through a read-only reference"),
        "{diagnostics}"
    );
}
