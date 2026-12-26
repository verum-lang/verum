//! A mixed module needs a declaration-owned partition even after cache and archive loads.

use verum_vbc::{
    FunctionDescriptor, Instruction, VbcFlags, VbcModule,
    archive::ArchiveBuilder,
    bytecode::encode_instruction,
    deserialize::{deserialize_module, deserialize_module_validated},
    format::{GPU_ONLY_FUNCTION_VERSION, HEADER_SIZE},
    serialize::serialize_module,
    validate::validate_module,
};

fn declaration(gpu_only: bool) -> VbcModule {
    let mut module = VbcModule::new("partition".into());
    let name = module.intern_string("partition.entry");
    encode_instruction(&Instruction::RetV, &mut module.bytecode);
    module.add_function(FunctionDescriptor {
        name,
        bytecode_length: module.bytecode.len() as u32,
        register_count: 1,
        is_gpu_only: gpu_only,
        has_source_body: true,
        ..Default::default()
    });
    module.header.function_table_count = module.functions.len() as u32;
    module
}

#[test]
fn only_the_reserved_function_bit_changes_and_capability_alone_is_not_ownership() {
    let gpu = serialize_module(&declaration(true)).unwrap();
    let mut ordinary = declaration(false);
    ordinary.header.flags.insert(VbcFlags::HAS_GPU);
    let cpu = serialize_module(&ordinary).unwrap();
    assert_eq!(gpu.len(), cpu.len());
    let mut changes = gpu[HEADER_SIZE..]
        .iter()
        .zip(&cpu[HEADER_SIZE..])
        .filter(|(left, right)| left != right);
    let (&set, &clear) = changes.next().expect("missing function flag");
    assert_eq!(set ^ clear, 0x80);
    assert_eq!(set & 0x80, 0x80);
    assert_eq!(changes.next(), None);

    let image = deserialize_module_validated(&gpu).unwrap();
    assert!(image.header.flags.contains(VbcFlags::HAS_GPU));
    assert!(image.functions[0].is_gpu_only);
    for minor in [GPU_ONLY_FUNCTION_VERSION, GPU_ONLY_FUNCTION_VERSION - 1] {
        let image = wire_version::probe_floor(&cpu, minor).unwrap();
        assert!(image.header.flags.contains(VbcFlags::HAS_GPU));
        assert!(!image.functions[0].is_gpu_only);
    }
}

#[test]
fn earlier_minor_rejects_gpu_flag_before_interpretation_or_relabelling() {
    let mut module = declaration(true);
    validate_module(&module).expect("well-formed current declaration");
    let mut data = serialize_module(&module).unwrap();
    module.header.version_minor = GPU_ONLY_FUNCTION_VERSION - 1;
    data[6..8].copy_from_slice(&module.header.version_minor.to_le_bytes());

    let mut builder = ArchiveBuilder::new();
    builder
        .add_module_data("partition", data.clone(), &[])
        .unwrap();
    for result in [
        deserialize_module(&data).map(|_| ()),
        deserialize_module_validated(&data).map(|_| ()),
        builder.finish().load_module("partition").map(|_| ()),
    ] {
        assert!(matches!(result, Err(verum_vbc::VbcError::UnsupportedVersion { minor, .. })
            if minor == module.header.version_minor));
    }
    for result in [
        validate_module(&module),
        serialize_module(&module).map(|_| ()),
    ] {
        let message = result.unwrap_err().to_string();
        assert!(
            message.contains(&format!(
                "GPU-only function requires VBC 2.{GPU_ONLY_FUNCTION_VERSION}"
            )),
            "{message}"
        );
    }
}

#[cfg(feature = "codegen")]
#[test]
fn mixed_source_keeps_the_device_and_ordinary_calls_through_every_writer() {
    use std::io::Cursor;
    use verum_common::List;
    use verum_fast_parser::Parser;
    use verum_vbc::{
        archive::{read_archive, write_archive},
        codegen::{CodegenConfig, VbcCodegen},
        compression::CompressionOptions,
        interpreter::Interpreter,
        serialize::serialize_module_compressed,
    };

    fn check(module: VbcModule) {
        assert!(module.header.flags.contains(VbcFlags::HAS_GPU));
        for (name, expected) in [
            ("mixed.accelerated", true),
            ("mixed.ordinary", false),
            ("mixed.probe", false),
        ] {
            let id = module
                .find_function_by_name(name)
                .unwrap_or_else(|| panic!("missing {name}"));
            assert_eq!(
                module.get_function(id).unwrap().is_gpu_only,
                expected,
                "{name}"
            );
        }
        let entry = module.find_function_by_name("mixed.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(42));
    }

    let source = r#"
        @device(gpu)
        fn accelerated(value: Int) -> Int { value + 1 }
        fn ordinary(value: Int) -> Int { value + 2 }
        fn probe() -> Int { ordinary(40) }
    "#;
    let ast = Parser::new(source)
        .parse_module()
        .expect("mixed source grammar");
    let mut module = VbcCodegen::with_config(CodegenConfig::new("mixed"))
        .compile_module(&ast)
        .unwrap();
    check(module.clone());
    check(deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap());

    let mut builder = ArchiveBuilder::stdlib();
    builder.add_module("mixed", &module, &[]).unwrap();
    let mut archive = List::<u8>::new();
    write_archive(&builder.finish(), &mut archive).unwrap();
    check(
        read_archive(Cursor::new(archive.as_slice()))
            .unwrap()
            .load_module("mixed")
            .unwrap(),
    );

    module.strip_compile_only_metadata();
    let script = serialize_module_compressed(&module, CompressionOptions::lz4()).unwrap();
    check(deserialize_module_validated(&script).unwrap());
}

#[path = "support/wire_version.rs"]
mod wire_version;
