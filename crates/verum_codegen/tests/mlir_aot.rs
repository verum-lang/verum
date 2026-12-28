//! Exercise the public MLIR AOT interface and independently decode its output.
#![cfg(feature = "aot")]

#[path = "support/native_symbols.rs"]
mod native_symbols;

use std::fs;
use verum_codegen::mlir::{
    MlirContext,
    aot::{AotCompiler, AotConfig, OutputFormat},
};
use verum_llvm::{context::Context, memory_buffer::MemoryBuffer, module::Module as LlvmModule};
use verum_mlir::ir::Module;

const IDENTITY: &str = r#"
module {
    llvm.func @verum_identity(%x: i32) -> i32 {
        llvm.return %x : i32
    }
}
"#;

#[test]
fn every_format_contains_the_translated_function() {
    let owner = MlirContext::new().unwrap();
    let module = Module::parse(owner.context(), IDENTITY).unwrap();
    let temp = tempfile::tempdir().unwrap();
    for (format, name) in [
        (OutputFormat::Object, "identity.o"),
        (OutputFormat::Assembly, "identity.s"),
        (OutputFormat::LlvmIr, "identity.ll"),
        (OutputFormat::LlvmBitcode, "identity.bc"),
    ] {
        let path = temp.path().join(name);
        fs::write(&path, b"previous").unwrap();
        let compiler = AotCompiler::new(&owner, AotConfig::release().with_output_format(format));
        let result = compiler.compile(&module, &path).unwrap();
        assert_eq!(result.output_path, path);
        assert_eq!(result.format, format);
        assert!(result.success);
        let bytes = fs::read(&path).unwrap();
        let buffer = MemoryBuffer::create_from_memory_range_copy(&bytes, name);
        match format {
            OutputFormat::LlvmIr | OutputFormat::LlvmBitcode => {
                let llvm = Context::create();
                let parsed = if format == OutputFormat::LlvmBitcode {
                    assert!(
                        bytes.starts_with(b"BC\xc0\xde") || bytes.starts_with(b"\xde\xc0\x17\x0b")
                    );
                    LlvmModule::parse_bitcode_from_buffer(&buffer, &llvm).unwrap()
                } else {
                    let text = std::str::from_utf8(&bytes).unwrap();
                    assert!(text.contains("define") && !text.contains("llvm.func"));
                    llvm.create_module_from_ir(buffer).unwrap()
                };
                parsed.verify().unwrap();
                assert!(parsed.get_function("verum_identity").is_some());
                assert!(!parsed.get_triple().as_str().to_bytes().is_empty());
            }
            OutputFormat::Object => {
                let object = buffer.create_object_file().expect("LLVM object file");
                native_symbols::checked_imports(&object, &["verum_identity"]);
            }
            OutputFormat::Assembly => {
                let text = std::str::from_utf8(&bytes).unwrap();
                assert!(text.contains("verum_identity:") && !text.contains("llvm.func"));
            }
        }
    }
}

#[test]
fn ir_and_bitcode_fold_arithmetic_only_at_optimized_levels() {
    use verum_llvm::values::InstructionOpcode;

    // Depending on the argument prevents constant folding during translation.
    let source = r#"
module {
    llvm.func @fold(%x: i32) -> i32 {
        %offset = llvm.mlir.constant(42 : i32) : i32
        %sum = llvm.add %x, %offset : i32
        %value = llvm.sub %sum, %x : i32
        llvm.return %value : i32
    }
}
"#;
    let owner = MlirContext::new().unwrap();
    let module = Module::parse(owner.context(), source).unwrap();
    let temp = tempfile::tempdir().unwrap();

    // Emit O0 last to check that optimization leaves the caller's MLIR intact.
    for level in [1, 2, 3, 0] {
        for (format, name) in [
            (OutputFormat::LlvmIr, "fold.ll"),
            (OutputFormat::LlvmBitcode, "fold.bc"),
        ] {
            let config = AotConfig::new()
                .with_optimization_level(level)
                .with_output_format(format);
            let path = temp.path().join(format!("O{level}-{name}"));
            AotCompiler::new(&owner, config)
                .compile(&module, &path)
                .unwrap();
            let bytes = fs::read(path).unwrap();
            let buffer = MemoryBuffer::create_from_memory_range_copy(&bytes, name);
            let llvm = Context::create();
            let parsed = if format == OutputFormat::LlvmBitcode {
                LlvmModule::parse_bitcode_from_buffer(&buffer, &llvm).unwrap()
            } else {
                llvm.create_module_from_ir(buffer).unwrap()
            };
            parsed.verify().unwrap();
            let block = parsed
                .get_function("fold")
                .unwrap()
                .get_first_basic_block()
                .unwrap();
            let ret = block.get_terminator().unwrap();
            assert_eq!(ret.get_opcode(), InstructionOpcode::Return);
            let result = ret
                .get_operand(0)
                .unwrap()
                .value()
                .unwrap()
                .into_int_value();
            let ops = block.get_instructions().map(|op| op.get_opcode());
            if level == 0 {
                assert!(
                    ops.eq([
                        InstructionOpcode::Add,
                        InstructionOpcode::Sub,
                        InstructionOpcode::Return
                    ]),
                    "{name} O0"
                );
                assert_eq!(result.get_sign_extended_constant(), None, "{name} O0");
            } else {
                assert!(ops.eq([InstructionOpcode::Return]), "{name} O{level}");
                assert_eq!(
                    result.get_sign_extended_constant(),
                    Some(42),
                    "{name} O{level}"
                );
            }
        }
    }
}

#[test]
fn custom_target_is_used_and_conflicting_module_target_is_rejected() {
    let owner = MlirContext::new().unwrap();
    let module = Module::parse(owner.context(), IDENTITY).unwrap();
    let config = AotConfig::debug().with_target_triple("x86_64-unknown-linux-gnu");
    let compiler = AotCompiler::new(&owner, config);
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join("identity.o");
    compiler.compile_to_object(&module, &path).unwrap();
    let bytes = fs::read(&path).unwrap();
    assert_eq!(&bytes[..4], b"\x7fELF");
    assert_eq!(u16::from_le_bytes([bytes[18], bytes[19]]), 62, "EM_X86_64");
    let conflicting = IDENTITY.replace(
        "module {",
        "module attributes {llvm.target_triple = \"aarch64-unknown-linux-gnu\"} {",
    );
    let conflicting = Module::parse(owner.context(), &conflicting).unwrap();
    let error = compiler.compile_to_object(&conflicting, &path).unwrap_err();
    assert!(error.to_string().contains("conflicts"), "{error}");
    assert_eq!(fs::read(path).unwrap(), bytes);
}

#[test]
fn configuration_and_translation_failures_preserve_existing_contents() {
    let owner = MlirContext::new().unwrap();
    let module = Module::parse(owner.context(), IDENTITY).unwrap();
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join("artifact.o");
    fs::write(&path, b"previous").unwrap();
    for (config, reason) in [
        (AotConfig::new().with_lto(true), "LTO"),
        (AotConfig::new().with_debug_info(true), "debug"),
        (
            AotConfig::new().with_optimization_level(4),
            "optimization level",
        ),
        (AotConfig::new().with_target_triple(""), "empty target"),
        (AotConfig::new().with_target_triple("x86_64\0suffix"), "NUL"),
        (
            AotConfig::new().with_features("+unknown-verum-feature"),
            "CPU/features",
        ),
    ] {
        let error = AotCompiler::new(&owner, config)
            .compile(&module, &path)
            .unwrap_err();
        assert!(error.to_string().contains(reason), "{error}");
        assert_eq!(fs::read(&path).unwrap(), b"previous");
    }
    let compiler = AotCompiler::new(&owner, AotConfig::new());
    let unlowered = Module::parse(
        owner.context(),
        "module { func.func @unlowered() { return } }",
    )
    .unwrap();
    let error = compiler.compile_to_llvm_ir(&unlowered, &path).unwrap_err();
    assert!(error.to_string().contains("translate"), "{error}");
    let other = MlirContext::new().unwrap();
    let foreign = Module::parse(other.context(), IDENTITY).unwrap();
    let error = compiler.compile(&foreign, &path).unwrap_err();
    assert!(error.to_string().contains("context"), "{error}");
    assert_eq!(fs::read(path).unwrap(), b"previous");
}

#[test]
fn directory_and_missing_parent_never_report_a_successful_write() {
    let owner = MlirContext::new().unwrap();
    let module = Module::parse(owner.context(), IDENTITY).unwrap();
    let temp = tempfile::tempdir().unwrap();
    let compiler = AotCompiler::new(&owner, AotConfig::new());
    for path in [temp.path().to_owned(), temp.path().join("missing/no.o")] {
        let error = compiler.compile_to_object(&module, &path).unwrap_err();
        assert!(
            error.to_string().contains(&path.display().to_string()),
            "{error}"
        );
    }
    assert_eq!(fs::read_dir(temp.path()).unwrap().count(), 0);
}

#[cfg(unix)]
#[test]
fn non_utf8_output_is_respected_without_falling_back_to_a_default_file() {
    use std::{ffi::OsStr, os::unix::ffi::OsStrExt, path::Path};
    use verum_codegen::mlir::MlirError;

    let owner = MlirContext::new().unwrap();
    let module = Module::parse(owner.context(), IDENTITY).unwrap();
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join(OsStr::from_bytes(b"identity-\xff.o"));
    let compiler = AotCompiler::new(&owner, AotConfig::new());
    let verify = |output: &Path| {
        let result = compiler.compile_to_object(&module, output).unwrap();
        assert_eq!(result.output_path, output);
        let bytes = fs::read(output).unwrap();
        let buffer = MemoryBuffer::create_from_memory_range_copy(&bytes, "identity.o");
        let object = buffer.create_object_file().expect("LLVM object file");
        native_symbols::checked_imports(&object, &["verum_identity"]);
        assert_eq!(fs::read_dir(temp.path()).unwrap().count(), 1);
    };

    // Probe publication on the actual volume. Some Unix filesystems reject
    // invalid UTF-8 on creation even though a metadata lookup reports ENOENT.
    // The lossy spelling itself must be a usable, distinct output name.
    let valid = temp.path().join("identity-\u{fffd}.o");
    verify(&valid);
    match fs::rename(&valid, &path) {
        Ok(()) => {
            fs::remove_file(&path).unwrap();
            verify(&path);
        }
        Err(expected) => {
            let create = fs::File::create_new(&path).unwrap_err();
            assert!(expected.raw_os_error().is_some());
            assert_eq!(create.raw_os_error(), expected.raw_os_error());
            // Exclude a general write or rename failure in the directory.
            let control = temp.path().join("control.o");
            fs::rename(&valid, &control).unwrap();
            fs::remove_file(&control).unwrap();
            let error = compiler.compile_to_object(&module, &path).unwrap_err();
            let MlirError::AotError { message } = error else {
                panic!("expected an object publication error, got {error}");
            };
            assert_eq!(
                message.as_str(),
                format!("cannot write Object to {}: {expected}", path.display())
            );
            assert_eq!(fs::read_dir(temp.path()).unwrap().count(), 0);
        }
    }
}
