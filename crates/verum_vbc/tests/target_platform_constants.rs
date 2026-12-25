#![cfg(feature = "codegen")]
//! Platform constants describe the compilation target, independent of the host.
use std::sync::Arc;
use verum_ast::{ItemKind, Module, cfg::TargetConfig};
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module,
    interpreter::Interpreter,
    serialize::serialize_module,
};

fn platform_constants() -> Module {
    let source = include_str!("../../../core/intrinsics/platform.vr");
    let mut module = Parser::new(source).parse_module().expect("platform grammar");
    // This test covers the six implemented target/build constant operations.
    // Capability queries and timing operations are separate runtime contracts.
    let mut count = 0;
    module.items.retain(|item| match &item.kind {
        ItemKind::Module(_) => true,
        ItemKind::Function(function) if matches!(function.name.name.as_str(),
            "is_debug" | "is_release" | "target_os" | "target_arch"
            | "target_pointer_width" | "target_is_little_endian") => {
                count += 1;
                true
            },
        _ => false,
    });
    assert_eq!(count, 6);
    module
}

fn checked_platform_constants(target: &TargetConfig) -> Module {
    let mut source = platform_constants();
    let mut checker = verum_types::TypeChecker::new();
    checker.set_cfg_target(target.clone());
    checker.set_current_cog("core");
    checker.set_current_module_path("core.intrinsics.platform");
    checker.register_primitives();
    checker.register_builtins();
    let mut errors = checker.with_prepared_module(&source, |checker| {
        let body_errors = checker.check_prepared_module_bodies(&source);
        assert!(body_errors.is_empty(), "{body_errors:?}");
    });
    errors.extend(checker.take_deferred_errors());
    let diagnostics = checker.diagnostic_sources();
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert!(errors.is_empty(), "{errors:?}");
    checker.commit_resolved_call_targets(&mut source);
    source
}

#[test]
fn unchecked_platform_queries_cannot_be_serialized() {
    let module = VbcCodegen::with_config(
        CodegenConfig::new("core").with_target(TargetConfig::linux_x86_64()),
    )
    .compile_module(&platform_constants())
    .unwrap();
    let error = serialize_module(&module).expect_err("unchecked meta query");
    assert!(
        error.to_string().contains("is_debug lacks checked pure write evidence"),
        "{error}"
    );
}

#[test]
fn configured_target_constants_survive_vbc_serialization() {
    for (target, os, arch, bits, little) in [
        (TargetConfig::for_target("x86_64-unknown-linux-gnu"), 1, 1, 64, true),
        (TargetConfig::for_target("aarch64-apple-darwin"), 2, 2, 64, true),
        (TargetConfig::for_target("x86_64-pc-windows-msvc"), 3, 1, 64, true),
        (TargetConfig::for_target("riscv64-unknown-freebsd"), 5, 3, 64, true),
        (TargetConfig::wasm32_wasi(), 4, 4, 32, true),
        (TargetConfig::for_target("powerpc-unknown-linux-gnu"), 1, 0, 32, false),
        (TargetConfig::for_target("thumbv7em-none-eabihf"), 0, 5, 32, true),
        (TargetConfig::for_target("thumbv8m.main-none-eabi"), 0, 5, 32, true),
        (TargetConfig::for_target("arm64_32-apple-watchos8.0"), 0, 2, 32, true),
        (TargetConfig::for_target("avr-unknown-none"), 0, 0, 16, true),
        (TargetConfig::for_target("msp430-none-elf"), 0, 0, 16, true),
        (TargetConfig::for_target("riscv32-unknown-elf"), 0, 0, 32, true),
        (TargetConfig::for_target("riscv64gc-unknown-linux-gnu"), 1, 3, 64, true),
        (TargetConfig::for_target("bpfeb"), 0, 0, 64, false),
        (TargetConfig::bare_metal("custom_arch", 24), 0, 0, 24, true),
    ] {
        for debug in [false, true] {
            let mut target = target.clone();
            target.debug_assertions = debug;
            let module = VbcCodegen::with_config(CodegenConfig::new("core").with_target(target.clone()))
                .compile_module(&checked_platform_constants(&target)).expect("compile target constants");
            let restored = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
            for module in [module, restored] {
                let module = Arc::new(module);
                for (name, expected) in [("target_os", os), ("target_arch", arch), ("target_pointer_width", bits)] {
                    let entry = module.find_function_by_name(&format!("core.intrinsics.platform.{name}")).unwrap();
                    let actual = Interpreter::new(module.clone()).execute_function(entry).unwrap();
                    assert_eq!(actual.try_as_i64(), Some(expected), "{target:?}: {name}");
                }
                for (name, expected) in [("is_debug", debug), ("is_release", !debug), ("target_is_little_endian", little)] {
                    let entry = module.find_function_by_name(&format!("core.intrinsics.platform.{name}")).unwrap();
                    let actual = Interpreter::new(module.clone()).execute_function(entry).unwrap();
                    assert_eq!(actual.try_as_bool(), Some(expected), "{target:?}: {name}");
                }
            }
        }
    }
}

#[test]
fn malformed_target_geometry_is_not_replaced_with_host_defaults() {
    for (key, value, diagnostic) in [
        ("width", "", "positive bit width"),
        ("width", "0", "positive bit width"),
        ("width", "not-a-width", "positive bit width"),
        ("endian", "unknown", "unknown target byte order"),
    ] {
        let mut target = TargetConfig::host();
        if key == "width" { target.target_pointer_width = value.into(); }
        else { target.target_endian = value.into(); }
        let error = VbcCodegen::with_config(CodegenConfig::new("core").with_target(target))
            .compile_module(&platform_constants()).expect_err("invalid target accepted");
        assert!(error.to_string().contains(diagnostic), "{error}");
    }
}

#[test]
fn windows_file_constants_have_a_single_active_source() {
    for target in ["x86_64-pc-windows-msvc", "aarch64-pc-windows-msvc"] {
        check_windows_file_bindings(target);
    }
}

fn check_windows_file_bindings(target: &str) {
    use verum_ast::{PathSegment, cfg::CfgEvaluator, decl::MountTreeKind, pretty::format_type};
    let cfg = CfgEvaluator::with_config(TargetConfig::for_target(target));
    let parse = |source: &str| Parser::new(source).parse_module().unwrap();
    let file = parse(include_str!("../../../core/io/file.vr"));
    let windows = parse(include_str!("../../../core/sys/windows/mod.vr"));
    let kernel = parse(include_str!("../../../core/sys/windows/kernel32.vr"));
    let nt = parse(include_str!("../../../core/sys/windows/ntdll.vr"));

    let declarations = |module: &Module, name: &str, ty: &str| {
        module
            .items
            .iter()
            .filter(|item| {
                cfg.should_include_item(item)
                    && matches!(&item.kind, ItemKind::Const(c)
                    if c.name.as_str() == name && c.visibility.is_public()
                    && format_type(&c.ty).as_str() == ty)
            })
            .count()
    };
    let imports = |module: &Module, name: &str, owner: &str, symbol: &str, public: bool| {
        let mut count = 0;
        for item in &module.items {
            let ItemKind::Mount(mount) = &item.kind else {
                continue;
            };
            if !cfg.should_include_item(item) {
                continue;
            }
            let MountTreeKind::Nested { prefix, trees } = &mount.tree.kind else {
                continue;
            };
            for leaf in trees {
                let MountTreeKind::Path(path) = &leaf.kind else {
                    continue;
                };
                let visible = leaf
                    .alias
                    .as_ref()
                    .map_or(path.last_segment_name(), |a| a.as_str());
                if visible != name {
                    continue;
                }
                assert_eq!(mount.visibility.is_public(), public, "{name}");
                assert_eq!(path.last_segment_name(), symbol, "{name}");
                let windows = ["core", "sys", "windows", owner];
                let expected: &[&str] = if owner == "common" {
                    &["core", "sys", "common"]
                } else {
                    &windows
                };
                assert_eq!(prefix.segments.len(), expected.len(), "{target} {name}");
                for (part, expected) in prefix.segments.iter().zip(expected.iter().copied()) {
                    assert!(
                        matches!(part, PathSegment::Name(n) if n.as_str() == expected),
                        "{name}: {prefix}"
                    );
                }
                count += 1;
            }
        }
        count
    };

    for name in [
        "O_RDONLY", "O_WRONLY", "O_RDWR", "O_CREAT", "O_EXCL", "O_TRUNC", "O_APPEND",
    ] {
        assert_eq!(declarations(&file, name, "Int"), 1, "{name}");
        assert_eq!(imports(&file, name, "kernel32", name, false), 0, "{name}");
    }
    // Read and write have compatible slice coercions in one direction.
    // Checking only that the Windows source type-checks misses a swapped binding.
    for (alias, owner, source) in [
        ("windows_open_file", "kernel32", "windows_open_file"),
        ("sys_close", "kernel32", "windows_close_file"),
        ("sys_read", "kernel32", "read_descriptor"),
        ("sys_write", "kernel32", "write_descriptor"),
        ("sys_dup", "kernel32", "windows_duplicate_file"),
        ("sys_lseek", "kernel32", "windows_seek_file"),
        ("sys_fsync", "common", "full_fsync"),
        ("sys_ftruncate", "common", "truncate"),
        ("windows_file_size", "common", "file_size"),
    ] {
        assert_eq!(imports(&file, alias, owner, source, false), 1, "{target} {alias}");
    }
    for (alias, symbol) in [
        ("SysStat", "Stat"),
        ("sys_fstat", "fstat"),
        ("sys_stat_zeroed", "stat_zeroed"),
    ] {
        assert_eq!(imports(&file, alias, "kernel32", symbol, false), 0, "{target} {alias}");
    }
    for (alias, name) in [
        ("SEEK_SET", "FILE_BEGIN"),
        ("SEEK_CUR", "FILE_CURRENT"),
        ("SEEK_END", "FILE_END"),
    ] {
        assert_eq!(declarations(&kernel, name, "UInt32"), 1, "{name}");
        assert_eq!(imports(&file, alias, "kernel32", name, false), 1, "{alias}");
    }
    for name in [
        "GENERIC_READ",
        "GENERIC_WRITE",
        "GENERIC_EXECUTE",
        "GENERIC_ALL",
        "FILE_SHARE_READ",
        "FILE_SHARE_WRITE",
        "FILE_SHARE_DELETE",
    ] {
        assert_eq!(declarations(&nt, name, "UInt32"), 1, "{name}");
        assert_eq!(imports(&windows, name, "ntdll", name, true), 1, "{name}");
    }
}
