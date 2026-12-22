//! Extern declarations retain lexical ownership during standard-library baking.
#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::{
    Instruction,
    bytecode::decode_instructions,
    codegen::{CodegenConfig, FunctionInfo, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module,
    module::FunctionId,
    serialize::serialize_module,
};

fn check(source: &str, caller_owner: &str, expected_ffi: bool) {
    let ast = Parser::new(source).parse_module().unwrap();
    for bootstrap in [false, true] {
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new("owner"));
        codegen.set_prefer_existing_functions(bootstrap);
        let foreign = FunctionInfo {
            id: FunctionId(200),
            param_count: 3,
            param_names: vec!["a".into(), "b".into(), "c".into()],
            return_type_name: Some("Int32".into()),
            ..Default::default()
        };
        codegen.import_functions(
            &[
                ("foreign.bridge".into(), foreign.clone()),
                ("bridge#3".into(), foreign),
                (
                    "bridge".into(),
                    FunctionInfo {
                        id: FunctionId(201),
                        param_count: 0,
                        return_type_name: Some("Int32".into()),
                        ..Default::default()
                    },
                ),
            ]
            .into_iter()
            .collect(),
        );
        let module = if bootstrap {
            codegen.collect_unit_declarations(&[&ast]).unwrap();
            codegen
                .compile_unit_items(&[&ast], ItemFailurePolicy::Strict)
                .unwrap();
            codegen.finalize_module_from_state().unwrap()
        } else {
            codegen.compile_module(&ast).unwrap()
        };
        let module = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
        let function = module
            .functions
            .iter()
            .find(|f| module.get_string(f.name) == Some(format!("{caller_owner}.probe").as_str()))
            .unwrap();
        let start = function.bytecode_offset as usize;
        let instructions =
            decode_instructions(&module.bytecode[start..start + function.bytecode_length as usize])
                .unwrap();
        assert_eq!(
            instructions
                .iter()
                .any(|i| matches!(i, Instruction::FfiExtended { sub_op: 0x10, .. })),
            expected_ffi,
            "bootstrap={bootstrap}: {instructions:?}"
        );
        if !expected_ffi {
            let local = module
                .functions
                .iter()
                .find(|f| {
                    module.get_string(f.name) == Some(format!("{caller_owner}.bridge").as_str())
                })
                .unwrap();
            assert!(
                instructions.iter().any(
                    |i| matches!(i, Instruction::Call { func_id, .. } if *func_id == local.id.0)
                ),
                "the ordinary call must select its own declaration: {instructions:?}"
            );
        }
    }
}

#[test]
fn a_local_variadic_extern_beats_an_imported_exact_arity_wrapper() {
    check(
        "module owner; extern { fn bridge(a: Int32, b: Int32, ...) -> Int32; }
        fn probe() -> Int32 { unsafe { bridge(1, 2, 3) } }",
        "owner",
        true,
    );
}

#[test]
fn a_local_fixed_extern_beats_an_imported_same_arity_wrapper() {
    check(
        "module owner; extern { fn bridge(a: Int32, b: Int32, c: Int32) -> Int32; }
        fn probe() -> Int32 { unsafe { bridge(1, 2, 3) } }",
        "owner",
        true,
    );
}

#[test]
fn an_ordinary_declaration_keeps_its_body_despite_a_foreign_extern() {
    check(
        "module foreign { extern { fn bridge(a: Int32, b: Int32, ...) -> Int32; } }
        module owner {
            fn bridge(a: Int32, b: Int32, c: Int32) -> Int32 { a + b + c }
            fn probe() -> Int32 { bridge(1, 2, 3) }
        }",
        "owner.owner",
        false,
    );
}

#[test]
fn only_never_protects_the_continuation_of_a_void_ffi_call() {
    use verum_vbc::module::CType;

    for declaration in [r#"extern "C" {"#, r#"ffi Strict { @extern("C")"#] {
        for (result, diverges) in [("!", true), ("()", false)] {
            let source = format!(
                "module owner; {declaration} fn signal_done() -> {result}; }}
                 fn probe() -> Int {{ unsafe {{ signal_done(); }}; 73 }}"
            );
            let ast = Parser::new(&source).parse_module().unwrap();
            let original = VbcCodegen::with_config(CodegenConfig::new("owner"))
                .compile_module(&ast)
                .unwrap();
            let wire = verum_vbc::deserialize::deserialize_module_validated(
                &serialize_module(&original).unwrap(),
            )
            .unwrap();
            for module in [&original, &wire] {
                let id = module.find_ffi_symbol("signal_done").unwrap();
                assert_eq!(
                    module.get_ffi_symbol(id).unwrap().signature.return_type,
                    CType::Void
                );
                let entry = module.find_function_by_name("owner.probe").unwrap();
                let probe = module.get_function(entry).unwrap();
                let start = probe.bytecode_offset as usize;
                let ops = decode_instructions(
                    &module.bytecode[start..start + probe.bytecode_length as usize],
                )
                .unwrap();
                let call = ops
                    .iter()
                    .position(|op| matches!(op, Instruction::FfiExtended { sub_op: 0x10, .. }))
                    .unwrap();
                assert_eq!(
                    matches!(ops.get(call + 1), Some(Instruction::Panic { .. })),
                    diverges,
                    "{source}: {ops:?}"
                );
            }
        }
    }
}

#[test]
fn direct_vbc_entry_rejects_never_data_even_under_aliases() {
    for declaration in [r#"extern "C" {"#, r#"ffi Strict { @extern("C")"#] {
        for signature in [
            "(value: !)",
            "(handler: fn(!) -> Int)",
            "() -> *const !",
            "(value: Bottom)",
            "() -> &unsafe Bottom",
        ] {
            let source = format!("type Bottom is !; {declaration} fn bad{signature}; }}");
            let ast = Parser::new(&source).parse_module().unwrap();
            let error = VbcCodegen::new().compile_module(&ast).unwrap_err();
            assert!(
                error.to_string().contains("never type"),
                "{source}: {error}"
            );
        }
    }
}

#[cfg(all(feature = "ffi", target_os = "macos"))]
#[test]
fn a_returning_system_function_cannot_produce_a_never_value() {
    // pthread_testcancel has the real ABI void(void). With no cancellation
    // pending it returns, violating the second declaration's source promise.
    for (result, diverges) in [("()", false), ("!", true)] {
        let source = format!(
            r#"module owner;
               @ffi("libSystem.B.dylib") extern "C" {{ fn pthread_testcancel() -> {result}; }}
               fn probe() -> Int {{ unsafe {{ pthread_testcancel(); }}; 73 }}"#
        );
        let ast = Parser::new(&source).parse_module().unwrap();
        let module = VbcCodegen::with_config(CodegenConfig::new("owner"))
            .compile_module(&ast)
            .unwrap();
        let wire = verum_vbc::deserialize::deserialize_module_validated(
            &serialize_module(&module).unwrap(),
        )
        .unwrap();
        let entry = wire.find_function_by_name("owner.probe").unwrap();
        let mut vm = verum_vbc::interpreter::Interpreter::new(std::sync::Arc::new(wire));
        let result = vm.execute_function(entry);
        if diverges {
            let error = result.unwrap_err().to_string();
            assert!(
                error.contains("non-returning FFI function")
                    && error.contains("pthread_testcancel"),
                "{error}"
            );
        } else {
            assert_eq!(result.unwrap().try_as_i64(), Some(73));
        }
    }
}

fn mounted_foreign(
    member: &str,
    decoy: bool,
) -> Result<verum_vbc::module::VbcModule, verum_vbc::codegen::CodegenError> {
    let (library, native_symbol) = if cfg!(target_os = "windows") {
        ("kernel32.dll", "GetCurrentProcessId")
    } else if cfg!(target_os = "macos") {
        ("libSystem.B.dylib", "getpid")
    } else {
        ("libc.so.6", "getpid")
    };
    let provider = Parser::new(&format!(
        r#"
        module core.provider;
        @ffi("{library}") extern {{
            @link_name("{native_symbol}") public fn process_number() -> Int32;
            @link_name("{native_symbol}") fn private_number() -> Int32;
        }}
    "#
    ))
    .parse_module()
    .unwrap();
    let caller = Parser::new(&format!(
        r#"
        module core.consumer;
        mount core.provider.{member} as selected;
        public fn probe() -> Int {{ unsafe {{ selected() as Int }} }}
    "#
    ))
    .parse_module()
    .unwrap();
    let sibling = Parser::new("module core.decoy; public fn process_number() -> Int { 71 }")
        .parse_module()
        .unwrap();
    let mut files = vec![&provider, &caller];
    if decoy {
        files.push(&sibling);
    }
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("core"));
    codegen.collect_unit_declarations(&files)?;
    codegen.resolve_pending_imports();
    codegen.compile_unit_items(&files, ItemFailurePolicy::Strict)?;
    codegen.finalize_module_from_state()
}

#[test]
fn qualified_extern_mounts_preserve_visibility_and_foreign_linkage() {
    let source = mounted_foreign("process_number", true).unwrap();
    let wire = deserialize_module(&serialize_module(&source).unwrap()).unwrap();
    for artifact in [source, wire] {
        verum_vbc::validate::validate_module(&artifact).unwrap();
        let entry = artifact
            .find_function_by_name("core.consumer.probe")
            .unwrap();
        let function = artifact.get_function(entry).unwrap();
        let start = function.bytecode_offset as usize;
        let ops = decode_instructions(
            &artifact.bytecode[start..start + function.bytecode_length as usize],
        )
        .unwrap();
        assert!(
            ops.iter()
                .any(|op| matches!(op, Instruction::FfiExtended { sub_op: 0x10, .. })),
            "{ops:?}"
        );
        #[cfg(all(
            feature = "ffi",
            any(
                target_os = "macos",
                target_os = "windows",
                all(target_os = "linux", target_env = "gnu")
            )
        ))]
        {
            let mut vm = verum_vbc::interpreter::Interpreter::new(std::sync::Arc::new(artifact));
            let observed = vm.execute_function(entry).unwrap();
            assert_eq!(observed.try_as_i64(), Some(i64::from(std::process::id())));
        }
    }
    let denied = mounted_foreign("private_number", false)
        .unwrap_err()
        .to_string();
    assert!(
        denied.contains("core.provider.private_number") && denied.contains("inaccessible"),
        "{denied}"
    );
}

#[test]
fn windows_standard_streams_import_the_kernel_functions() {
    use verum_ast::ItemKind;
    use verum_ast::cfg::TargetConfig;
    use verum_vbc::module::{CallingConvention, FfiPlatform};

    let functions = [
        ("GetStdHandle", 1),
        ("GetLastError", 0),
        ("ReadFile", 5),
        ("WriteFile", 5),
    ];
    let mut kernel = Parser::new(include_str!("../../../core/sys/windows/kernel32.vr"))
        .parse_module()
        .unwrap();
    kernel.items.retain_mut(|item| match &mut item.kind {
        ItemKind::ExternBlock(block) => {
            block
                .functions
                .retain(|f| functions.iter().any(|(name, _)| *name == f.name.as_str()));
            !block.functions.is_empty()
        }
        ItemKind::Type(decl) => decl.name.as_str() == "Overlapped",
        ItemKind::Mount(mount) => verum_ast::mount_paths::mount_paths(&mount.tree)
            .any(|import| import.path.last_segment_name() == "Handle"),
        ItemKind::Module(_) => true,
        _ => false,
    });
    let mut ntdll = Parser::new(include_str!("../../../core/sys/windows/ntdll.vr"))
        .parse_module()
        .unwrap();
    ntdll.items.retain(|item| match &item.kind {
        ItemKind::Module(_) => true,
        ItemKind::Type(decl) => matches!(
            decl.name.as_str(),
            "Handle" | "IoStatusBlock" | "LargeInteger"
        ),
        _ => false,
    });
    let config =
        CodegenConfig::new("core").with_target(TargetConfig::for_target("x86_64-pc-windows-msvc"));
    let mut codegen = VbcCodegen::with_config(config);
    let files = [&ntdll, &kernel];
    codegen.collect_unit_declarations(&files).unwrap();
    codegen.resolve_pending_imports();
    codegen
        .compile_unit_items(&files, ItemFailurePolicy::Strict)
        .unwrap();
    let source = codegen.finalize_module_from_state().unwrap();
    let wire =
        verum_vbc::deserialize::deserialize_module_validated(&serialize_module(&source).unwrap())
            .unwrap();
    for image in [&source, &wire] {
        for (name, arity) in functions {
            let id = image.find_ffi_symbol(name).expect(name);
            let symbol = image.get_ffi_symbol(id).unwrap();
            let library = &image.ffi_libraries[usize::try_from(symbol.library_idx).unwrap()];
            assert_eq!(image.get_string(library.name), Some("kernel32.dll"));
            assert_eq!(library.platform, FfiPlatform::Windows);
            assert_eq!(symbol.convention, CallingConvention::C);
            assert_eq!(symbol.signature.param_types.len(), arity);
        }
    }
}

#[test]
fn the_selected_target_owns_the_system_calling_convention() {
    use verum_ast::cfg::TargetConfig;
    use verum_vbc::module::CallingConvention::{C, Stdcall};

    let source = r#"
        extern "system" { fn platform_call(value: UInt32) -> Int32; }
        extern "C" { fn c_call(value: UInt32) -> Int32; }
        ffi Boundary {
            @extern("C", calling_convention = "system")
            fn boundary_call(value: UInt32) -> Int32;
        }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    for (triple, arch, width, expected) in [
        ("i686-pc-windows-msvc", "x86", "32", Stdcall),
        ("x86_64-pc-windows-msvc", "x86_64", "64", C),
        ("aarch64-pc-windows-msvc", "aarch64", "64", C),
        ("i686-unknown-linux-gnu", "x86", "32", C),
        ("aarch64-apple-darwin", "aarch64", "64", C),
    ] {
        let target = TargetConfig::for_target(triple);
        assert_eq!(target.target_arch.as_str(), arch);
        assert_eq!(target.target_pointer_width.as_str(), width);
        let config = CodegenConfig::new("owner").with_target(target);
        let module = VbcCodegen::with_config(config)
            .compile_module(&ast)
            .unwrap();
        let restored = verum_vbc::deserialize::deserialize_module_validated(
            &serialize_module(&module).unwrap(),
        )
        .unwrap();
        for image in [&module, &restored] {
            for (name, convention) in [
                ("platform_call", expected),
                ("boundary_call", expected),
                ("c_call", C),
            ] {
                let symbol = image
                    .ffi_symbols
                    .iter()
                    .find(|symbol| image.get_string(symbol.name) == Some(name))
                    .unwrap();
                assert_eq!(symbol.convention, convention, "{triple} {name}");
            }
        }
    }
}

#[test]
fn windows_metadata_permissions_follow_the_linked_symbol() {
    use verum_ast::cfg::TargetConfig;
    use verum_vbc::interpreter::permission::{
        PermissionDecision,
        PermissionScope::{FileSystem, FsRead, FsWrite},
    };
    use verum_vbc::interpreter::{Interpreter, InterpreterError};

    // The policy must run before library resolution. Use a nonexistent
    // provider so a broken gate cannot reach an OS operation during a test.
    for (symbol, expected, params, args) in [
        (
            "FindFirstFileW",
            FsRead,
            "path: *const UInt16, data: *mut Byte",
            "0 as *const UInt16, 0 as *mut Byte",
        ),
        (
            "FindNextFileW",
            FsRead,
            "search: ISize, data: *mut Byte",
            "0 as ISize, 0 as *mut Byte",
        ),
        (
            "GetCurrentDirectoryW",
            FsRead,
            "size: UInt32, data: *mut Byte",
            "0 as UInt32, 0 as *mut Byte",
        ),
        (
            "SetCurrentDirectoryW",
            FsWrite,
            "path: *const UInt16",
            "0 as *const UInt16",
        ),
        (
            "GetFinalPathNameByHandleW",
            FsRead,
            "handle: ISize, data: *mut Byte, size: UInt32, flags: UInt32",
            "0 as ISize, 0 as *mut Byte, 0 as UInt32, 0 as UInt32",
        ),
        (
            "DeviceIoControl",
            FileSystem,
            "handle: ISize, request: UInt32, input: *const Byte, size: UInt32, data: *mut Byte, length: UInt32, count: *mut Byte, pending: *mut Byte",
            "0 as ISize, 0 as UInt32, 0 as *const Byte, 0 as UInt32, 0 as *mut Byte, 0 as UInt32, 0 as *mut Byte, 0 as *mut Byte",
        ),
        ("FindClose", FsRead, "search: ISize", "0 as ISize"),
        (
            "RemoveDirectoryW",
            FsWrite,
            "path: *const UInt16",
            "0 as *const UInt16",
        ),
        (
            "DeleteFileW",
            FsWrite,
            "path: *const UInt16",
            "0 as *const UInt16",
        ),
        (
            "MoveFileExW",
            FsWrite,
            "src: *const UInt16, dst: *const UInt16, flags: UInt32",
            "0 as *const UInt16, 0 as *const UInt16, 1 as UInt32",
        ),
        (
            "CreateHardLinkW",
            FsWrite,
            "dst: *const UInt16, src: *const UInt16, attrs: *const Byte",
            "0 as *const UInt16, 0 as *const UInt16, 0 as *const Byte",
        ),
        (
            "CreateDirectoryW",
            FsWrite,
            "path: *const UInt16, attributes: *const Byte",
            "0 as *const UInt16, 0 as *const Byte",
        ),
        (
            "GetFileInformationByHandle",
            FsRead,
            "file: ISize, data: *mut Byte",
            "0 as ISize, 0 as *mut Byte",
        ),
        (
            "GetFileInformationByHandleEx",
            FsRead,
            "file: ISize, kind: Int32, data: *mut Byte, size: UInt32",
            "0 as ISize, 9_i32, 0 as *mut Byte, 0_u32",
        ),
    ] {
        for rename in [false, true] {
            let (attribute, local) = if rename {
                (
                    verum_common::Text::from(format!("@ffi_name(\"{symbol}\")")),
                    "query",
                )
            } else {
                (verum_common::Text::new(), symbol)
            };
            let provider = Parser::new(&format!(
                r#"module core.metadata_api;
                   @ffi("metadata_permission_fixture.dll") extern "system" {{
                       {attribute} public fn {local}({params}) -> Int32;
                   }}"#
            ))
            .parse_module()
            .unwrap();
            let caller = Parser::new(&format!(
                r#"module core.metadata_client;
                   mount core.metadata_api.{local} as inspect;
                   public fn probe() -> Int32 {{ unsafe {{ inspect({args}) }} }}"#
            ))
            .parse_module()
            .unwrap();
            let target = TargetConfig::for_target("x86_64-pc-windows-msvc");
            let mut cg = VbcCodegen::with_config(CodegenConfig::new("core").with_target(target));
            let files = [&provider, &caller];
            cg.collect_unit_declarations(&files).unwrap();
            cg.resolve_pending_imports();
            cg.compile_unit_items(&files, ItemFailurePolicy::Strict)
                .unwrap();
            let source = cg.finalize_module_from_state().unwrap();
            let wire = verum_vbc::deserialize::deserialize_module_validated(
                &serialize_module(&source).unwrap(),
            )
            .unwrap();
            for image in [source, wire] {
                assert!(image.find_ffi_symbol(symbol).is_some(), "{symbol}");
                let entry = image
                    .find_function_by_name("core.metadata_client.probe")
                    .unwrap();
                let mut vm = Interpreter::new(std::sync::Arc::new(image));
                vm.state.set_permission_policy(move |scope, target| {
                    assert_eq!(scope, expected, "{symbol}, rename={rename}");
                    assert_eq!(target, 0);
                    PermissionDecision::Deny
                });
                let denied = vm.execute_function(entry).unwrap_err();
                assert!(
                    matches!(&denied, InterpreterError::Panic { message }
                    if *message == format!("permission denied: FFI call to `{symbol}` requires {expected:?} grant")),
                    "{symbol}, rename={rename}: {denied:?}"
                );
                assert_eq!(vm.state.permission_router.stats.policy_invocations, 1);
            }
        }
    }
}
