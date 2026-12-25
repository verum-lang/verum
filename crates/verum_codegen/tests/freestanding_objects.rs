use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering, target_settings::TargetSettings};
use verum_fast_parser::Parser;
use verum_llvm::{
    context::Context,
    object_file::{BinaryFormat, Object, ObjectSymbol},
    targets::FileType,
};
use verum_vbc::codegen::VbcCodegen;

#[test]
fn board_entry_is_defined_without_process_or_runtime_imports() {
    let ast = Parser::new("public fn main() -> Int { 42 }")
        .parse_module()
        .unwrap();
    let vbc = VbcCodegen::new().compile_module(&ast).unwrap();
    for (target, cpu, machine_id) in [
        ("thumbv6m-none-eabi", "cortex-m0", 40u16),
        ("thumbv7em-none-eabihf", "cortex-m4", 40),
        ("thumbv8m.main-none-eabi", "cortex-m33", 40),
        ("riscv32-unknown-elf", "generic-rv32", 243),
        ("riscv64-unknown-elf", "generic-rv64", 243),
        ("aarch64-unknown-none", "", 183),
        ("x86_64-unknown-none", "", 62),
        ("avr-unknown-none", "atmega328p", 83),
        ("avr-unknown-none", "atmega2560", 83),
        ("msp430-none-elf", "", 105),
    ] {
        let settings = TargetSettings::resolve(Some(target), Some(cpu), None).unwrap();
        let machine = settings.machine().unwrap();
        let context = Context::create();
        let mut config = LoweringConfig::debug("board")
            .with_debug_info(false)
            .with_target(target);
        config.target_cpu = settings.cpu.clone();
        let mut lowering = VbcToLlvmLowering::new(&context, config);
        lowering
            .lower_module(&vbc)
            .unwrap_or_else(|e| panic!("{target}: {e}"));
        lowering.verify().unwrap();
        let module = lowering.module();
        for name in [
            "_start",
            "main",
            "verum_alloc",
            "verum_os_exit",
            "verum_os_write",
        ] {
            assert!(module.get_function(name).is_none(), "{target}: {name}");
        }
        let buf = machine
            .write_to_memory_buffer(module, FileType::Object)
            .unwrap();
        let bytes = buf.as_slice();
        assert_eq!(&bytes[18..20], &machine_id.to_le_bytes(), "{target}");
        let obj = buf.create_object_file().unwrap();
        assert!(obj.has_native_text().unwrap(), "{target}");
        let file = obj.native_metadata().unwrap();
        assert_eq!(file.format(), BinaryFormat::Elf);
        assert!(
            file.symbols().any(|s| s.is_global()
                && s.is_definition()
                && matches!(s.name(), Ok("verum_main"))),
            "{target}"
        );
        if let Some(symbol) = file.symbols().find(|s| s.is_undefined() && !s.is_local()) {
            panic!("{target}: unresolved {:?}", symbol.name());
        }
    }
}

#[test]
fn retained_shape_manifest_survives_target_bitcode_and_object_emission() {
    use verum_llvm::{AddressSpace, module::Linkage, passes::PassBuilderOptions};

    let ast = Parser::new("public fn main() -> Int { 42 }")
        .parse_module()
        .unwrap();
    let vbc = VbcCodegen::new().compile_module(&ast).unwrap();
    for (target, cpu, space) in [
        ("riscv32-unknown-elf", "generic-rv32", 0u16),
        ("amdgpu9.00-amd-amdhsa", "gfx900", 1),
        ("amdgpu13.10-amd-amdhsa", "gfx1310", 1),
        ("spirv64-unknown-unknown", "", 1),
    ] {
        let settings = TargetSettings::resolve(Some(target), Some(cpu), None).unwrap();
        let machine = settings.machine().unwrap();
        let context = Context::create();
        let mut config = LoweringConfig::new("manifest")
            .with_target(target)
            .with_shape_manifest("{}");
        config.target_cpu = settings.cpu.clone();
        config.target_features = settings.features.clone();
        let mut lowering = VbcToLlvmLowering::new(&context, config);
        lowering
            .lower_module(&vbc)
            .unwrap_or_else(|e| panic!("{target}: {e}"));
        // In-memory verification alone accepted mismatched array elements.
        lowering
            .prepare_for_optimization(true)
            .unwrap_or_else(|e| panic!("{target}: {e}"));
        let module = lowering.module();
        let manifest = module.get_global("verum_shape_manifest").unwrap();
        let used = module.get_global("llvm.used").unwrap();
        assert_eq!(used.get_linkage(), Linkage::Appending);
        for global in [manifest, used] {
            assert_eq!(
                global.as_pointer_value().get_type().get_address_space(),
                AddressSpace::from(space),
                "{target}"
            );
        }
        let list = used.get_initializer().unwrap().into_array_value().get_type();
        assert_eq!(list.len(), 1);
        assert_eq!(
            list.get_element_type().into_pointer_type(),
            context.ptr_type(AddressSpace::default()),
            "{target}"
        );
        let ir = lowering.get_ir();
        let keep = ir.as_str().lines().find(|s| s.starts_with("@llvm.used =")).unwrap();
        assert!(keep.contains("@verum_shape_manifest"), "{target}: {keep}");
        assert_eq!(keep.contains("addrspacecast"), space != 0, "{target}: {keep}");

        module
            .run_passes("default<O2>", &machine, PassBuilderOptions::create())
            .unwrap_or_else(|e| panic!("{target}: {e}"));
        module.verify().unwrap();
        assert!(module.get_global("verum_shape_manifest").is_some(), "{target}");
        let object = machine
            .write_to_memory_buffer(module, FileType::Object)
            .unwrap_or_else(|e| panic!("{target}: {e}"));
        let magic = if target.starts_with("spirv") {
            b"\x03\x02\x23\x07"
        } else {
            b"\x7fELF"
        };
        assert!(object.as_slice().starts_with(magic), "{target}");
    }
}

#[test]
fn wasm_without_process_support_emits_no_posix_startup() {
    let ast = Parser::new("fn main() {}").parse_module().unwrap();
    let vbc = VbcCodegen::new().compile_module(&ast).unwrap();
    for target in [
        "wasm32-unknown-unknown",
        "wasm32-wasip1",
        "wasm64-unknown-unknown",
    ] {
        let settings = TargetSettings::resolve(Some(target), None, None).unwrap();
        let machine = settings.machine().unwrap();
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("wasm")
                .with_debug_info(false)
                .with_target(target),
        );
        lowering.lower_module(&vbc).unwrap();
        lowering.verify().unwrap();
        let m = lowering.module();
        assert!(m.get_function("verum_main").is_some());
        for name in ["_start", "main", "verum_os_write", "verum_os_exit"] {
            assert!(m.get_function(name).is_none(), "{target}: {name}");
        }
        let buf = machine.write_to_memory_buffer(m, FileType::Object).unwrap();
        assert!(buf.as_slice().starts_with(b"\0asm\x01\0\0\0"), "{target}");
    }
}

#[test]
fn missing_startup_support_is_diagnosed_before_host_runtime_loading() {
    let context = Context::create();
    let target = "thumbv7em-none-eabihf";
    for (source, runtime, reason) in [
        (
            "fn main(args: List<Text>) {}",
            false,
            "without process arguments",
        ),
        ("fn main() {}", true, "hosted runtime declarations"),
    ] {
        let ast = Parser::new(source).parse_module().unwrap();
        let vbc = VbcCodegen::new().compile_module(&ast).unwrap();
        let mut config = LoweringConfig::debug("board")
            .with_debug_info(false)
            .with_target(target);
        if runtime {
            config = config.with_external_runtime_decls_bc("not-an-archive.bc");
        }
        let mut lowering = VbcToLlvmLowering::new(&context, config);
        let error = lowering.lower_module(&vbc).unwrap_err().to_string();
        assert!(error.contains(target) && error.contains(reason), "{error}");
    }
}
