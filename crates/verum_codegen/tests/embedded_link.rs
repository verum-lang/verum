//! Exercise target-object identity, startup and ELF linking without host tools.
use std::{fs, path::Path};
use verum_codegen::{
    link::{
        LinkSession, LinkerFlavor, OutputFormat, Platform, validate_board, validate_embedded_object,
    },
    llvm::target_settings::TargetSettings,
};
use verum_llvm::{
    context::Context,
    targets::{FileType, TargetTriple},
};
use verum_llvm_sys::lld::has_embedded_lld;

fn object(triple: &str, cpu: &str, path: &Path, startup: bool) {
    let machine = TargetSettings::resolve(Some(triple), Some(cpu), None)
        .unwrap()
        .machine()
        .unwrap();
    let cx = Context::create();
    let module = cx.create_module("board_input");
    module.set_triple(&TargetTriple::create(triple));
    module.set_data_layout(&machine.get_target_data().get_data_layout());
    let signature = cx.void_type().fn_type(&[], false);
    let main = module.add_function("verum_main", signature, None);
    let function = if startup {
        module.add_function("reset", signature, None)
    } else {
        main
    };
    let builder = cx.create_builder();
    builder.position_at_end(cx.append_basic_block(function, "entry"));
    if startup {
        builder.build_call(main, &[], "").unwrap();
    }
    builder.build_return(None).unwrap();
    module.verify().unwrap();
    machine
        .write_to_file(&module, FileType::Object, path)
        .unwrap();
}

#[test]
fn bare_metal_does_not_imply_arm_or_an_os_runtime() {
    assert!(
        LinkSession::new()
            .with_no_libc(Platform::Embedded)
            .add_object("unused.o")
            .output("unused.elf")
            .build()
            .is_err()
    );
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join("input.o");
    let script = temp.path().join("board.ld");
    fs::write(&script, "ENTRY(reset)").unwrap();
    for (triple, cpu) in [
        ("thumbv7em-none-eabi", "cortex-m4"),
        ("riscv32-unknown-elf", "generic-rv32"),
        ("avr-unknown-none", "atmega328p"),
        ("msp430-none-elf", ""),
    ] {
        assert_eq!(
            Platform::from_triple(triple),
            Some(Platform::Embedded),
            "{triple}"
        );
        object(triple, cpu, &path, false);
        validate_embedded_object(triple, &path).unwrap();
        assert!(validate_embedded_object("x86_64-unknown-none", &path).is_err());
        let err = validate_board(triple, Some(&script), Some(&path), None).unwrap_err();
        assert!(err.to_string().contains("startup_object"), "{err}");
        let err = validate_board(triple, None, None, None).unwrap_err();
        assert!(err.to_string().contains("--emit-obj"), "{err}");
    }
}

#[test]
fn the_board_owns_its_entry_and_failed_links_preserve_the_previous_image() {
    if !has_embedded_lld(LinkerFlavor::Elf) {
        return;
    }
    let temp = tempfile::tempdir().unwrap();
    let path = |name| temp.path().join(name);
    let startup = path("startup.o");
    let application = path("application.o");
    let script = path("board.ld");
    let image = path("firmware.elf");
    let merged = path("relocatable.o");
    for (triple, cpu) in [
        ("thumbv7em-none-eabi", "cortex-m4"),
        ("riscv32-unknown-elf", "generic-rv32"),
    ] {
        object(triple, cpu, &startup, true);
        object(triple, cpu, &application, false);
        let session = || {
            LinkSession::new()
                .target(triple)
                .with_no_libc(Platform::Embedded)
                .output(&image)
                .linker_script(&script)
                .startup_object(&startup)
                .add_object(&application)
        };
        let sections = "SECTIONS { . = 0x1000; .text : { *(.text*) } }";
        fs::write(&script, format!("ENTRY(reset)\n{sections}")).unwrap();
        session().build().unwrap().link().unwrap();
        let good = fs::read(&image).unwrap();
        assert_eq!(&good[16..18], &2u16.to_le_bytes());
        assert!(
            session()
                .entry_point("not_reset")
                .build()
                .unwrap()
                .link()
                .is_err()
        );
        fs::write(&script, format!("ENTRY(verum_main)\n{sections}")).unwrap();
        assert!(session().build().unwrap().link().is_err());
        assert_eq!(fs::read(&image).unwrap(), good);

        // A relocatable merge must not consult board configuration or ld(1).
        LinkSession::new()
            .target(triple)
            .output(&merged)
            .output_format(OutputFormat::Object)
            .add_object(&startup)
            .add_object(&application)
            .build()
            .unwrap()
            .link()
            .unwrap();
        validate_embedded_object(triple, &merged).unwrap();
        assert_eq!(&fs::read(&merged).unwrap()[16..18], &1u16.to_le_bytes());
    }
}

#[test]
fn blank_script_or_entry_does_not_select_a_default() {
    let temp = tempfile::tempdir().unwrap();
    let script = temp.path().join("board.ld");
    let startup = temp.path().join("reset.o");
    let target = "riscv32-unknown-elf";
    for content in ["", "  \t\n"] {
        fs::write(&script, content).unwrap();
        let err = validate_board(target, Some(&script), Some(&startup), None).unwrap_err();
        assert!(err.to_string().contains("linker script"), "{err}");
    }
    let err = validate_board(target, Some(&script), Some(&startup), Some(" ")).unwrap_err();
    assert!(err.to_string().contains("entry_point"), "{err}");
}
