//! Exercise the actual embedded drivers, independently of host linkers and SDKs.
//! A single process owns the LLVM registry and runs all eight links in sequence.

use std::{fs, path::Path};
use verum_llvm::OptimizationLevel;
use verum_llvm::context::Context;
use verum_llvm::memory_buffer::MemoryBuffer;
use verum_llvm::object_file::{Object, ObjectSection, ObjectSymbol, RelocationTarget};
use verum_llvm::targets::{CodeModel, FileType, RelocMode, Target, TargetMachine, TargetTriple};
use verum_llvm_sys::lld::{Linker, LinkerError, LinkerFlavor, has_embedded_lld};

fn emit(machine: &TargetMachine, triple: &TargetTriple, output: &Path, caller: bool) {
    let cx = Context::create();
    let module = cx.create_module(if caller { "caller" } else { "callee" });
    module.set_triple(triple);
    module.set_data_layout(&machine.get_target_data().get_data_layout());
    let signature = cx.void_type().fn_type(&[], false);
    let callee = module.add_function("verum_callee", signature, None);
    let function = if caller {
        module.add_function("probe", signature, None)
    } else {
        callee
    };
    let builder = cx.create_builder();
    builder.position_at_end(cx.append_basic_block(function, "entry"));
    if caller {
        builder.build_call(callee, &[], "").unwrap();
    }
    builder.build_return(None).unwrap();
    module.verify().unwrap();
    let object = machine
        .write_to_memory_buffer(&module, FileType::Object)
        .unwrap();
    fs::write(output, object.as_slice()).unwrap();
    let parsed = object.create_object_file().unwrap();
    let retained = {
        let mut cursor = parsed.get_sections();
        let first = cursor.find(|header| header.size() != 0).unwrap();
        cursor.by_ref().for_each(drop);
        assert!(cursor.next().is_none());
        assert!(cursor.next().is_none());
        first
    };
    assert_eq!(
        retained,
        parsed.get_sections().find(|header| header.size() != 0).unwrap()
    );
    let native = !triple.as_str().to_bytes().starts_with(b"wasm");
    if native {
        assert!(parsed.has_native_text().unwrap());
    }
    if caller && native {
        let file = parsed.native_metadata().unwrap();
        let is_callee = |name: &str| name.trim_start_matches('_') == "verum_callee";
        let symbol = {
            let mut iter = file.symbols();
            let sym = iter.find(|sym| sym.name().is_ok_and(is_callee)).unwrap();
            iter.for_each(drop);
            sym
        };
        assert!(symbol.is_undefined());
        assert!(is_callee(symbol.name().unwrap()));
        let target = RelocationTarget::Symbol(symbol.index());
        let section = file.sections().find(|s| {
            s.relocations().any(|(_, rel)| rel.target() == target)
        }).expect("call relocation must point to the external symbol");
        let (offset, relocation) = {
            let mut iter = section.relocations();
            let entry = iter.find(|(_, rel)| rel.target() == target).unwrap();
            iter.for_each(drop);
            entry
        };
        assert!(offset < section.size());
        assert_eq!(relocation.target(), target);
        assert!(!section.name().unwrap().is_empty());
        assert!(!section.data().unwrap().is_empty());
    }
    drop(parsed);
    assert!(retained.size() > 0);
}

#[test]
fn malformed_and_archive_buffers_do_not_enter_the_section_api() {
    for bytes in [b"".as_slice(), b"invalid object", b"!<arch>\n"] {
        let buffer = MemoryBuffer::create_from_memory_range_copy(bytes, "input");
        let error = buffer.create_object_file().unwrap_err();
        assert!(!error.to_bytes().is_empty());
    }
}

fn reject_data_only(machine: &TargetMachine, triple: &TargetTriple) {
    let cx = Context::create();
    let module = cx.create_module("data-only");
    module.set_triple(triple);
    module.set_data_layout(&machine.get_target_data().get_data_layout());
    let ty = cx.i32_type();
    module
        .add_global(ty, None, "verum_data")
        .set_initializer(&ty.const_int(7, false));
    module.verify().unwrap();
    let object = machine
        .write_to_memory_buffer(&module, FileType::Object)
        .unwrap()
        .create_object_file()
        .unwrap();
    assert!(object.get_sections().any(|section| section.size() > 0));
    assert!(!object.has_native_text().unwrap());
}

fn check_driver(flavor: LinkerFlavor, target: &str, options: &[&str]) {
    assert!(has_embedded_lld(flavor), "missing driver for {target}");
    let triple = TargetTriple::create(target);
    let machine = Target::from_triple(&triple)
        .unwrap()
        .create_target_machine(
            &triple,
            "generic",
            "",
            OptimizationLevel::Default,
            RelocMode::Default,
            CodeModel::Default,
        )
        .unwrap();
    let dir = tempfile::tempdir().unwrap();
    let caller = dir.path().join("calling module.o");
    let callee = dir.path().join("called module.o");
    let image = dir.path().join("linked image.exe");
    if !matches!(flavor, LinkerFlavor::Wasm) {
        reject_data_only(&machine, &triple);
    }
    emit(&machine, &triple, &caller, true);
    emit(&machine, &triple, &callee, false);
    let link = Linker::new(flavor)
        .args(options)
        .add_object(caller)
        .output(&image);

    // A missing definition must yield the real linker diagnostic. Retrying with
    // the other object exercises LLD's state cleanup after an ordinary error.
    let err = link.clone().link_in_process().unwrap_err();
    assert!(
        matches!(&err, LinkerError::LinkFailed { message } if message.contains("verum_callee")),
        "{target}: {err}"
    );
    let result = link
        .add_object(callee)
        .link_in_process()
        .unwrap_or_else(|e| panic!("{target}: {e}"));
    assert!(
        result.success && !result.stderr.contains("verum_callee"),
        "{result:?}"
    );
    let bytes = fs::read(image).unwrap();
    assert!(bytes.len() > 64);
    match flavor {
        LinkerFlavor::Elf => {
            assert!(bytes.starts_with(b"\x7fELF\x02\x01"));
            assert_eq!(&bytes[16..20], &[2, 0, 62, 0]); // ET_EXEC, EM_X86_64
        }
        LinkerFlavor::MachO => {
            assert!(bytes.starts_with(b"\xcf\xfa\xed\xfe\x0c\0\0\x01"));
            assert_eq!(&bytes[12..16], &2u32.to_le_bytes()); // MH_EXECUTE
        }
        LinkerFlavor::Coff => {
            assert!(bytes.starts_with(b"MZ"));
            let pe = u32::from_le_bytes(bytes[60..64].try_into().unwrap()) as usize;
            assert!(bytes[pe..].starts_with(b"PE\0\0\x64\x86"));
        }
        LinkerFlavor::Wasm => {
            assert!(bytes.starts_with(b"\0asm\x01\0\0\0"));
            assert!(bytes.windows(5).any(|word| word == b"probe"));
        }
    }
}

#[test]
fn cross_link_all_formats_and_recover_after_undefined_symbols() {
    Target::initialize_all(&Default::default());
    check_driver(
        LinkerFlavor::Elf,
        "x86_64-unknown-linux-gnu",
        &["-e", "probe", "-static"],
    );
    check_driver(
        LinkerFlavor::MachO,
        "arm64-apple-macosx13.0",
        &[
            "-arch",
            "arm64",
            "-platform_version",
            "macos",
            "13.0",
            "13.0",
            "-e",
            "_probe",
        ],
    );
    check_driver(
        LinkerFlavor::Coff,
        "x86_64-pc-windows-msvc",
        &[
            "/machine:x64",
            "/nodefaultlib",
            "/subsystem:console",
            "/entry:probe",
        ],
    );
    check_driver(
        LinkerFlavor::Wasm,
        "wasm32-unknown-unknown",
        &["--no-entry", "--export=probe"],
    );
}
