//! T5458: `core.runtime.thread` explicitly declares its supported platform
//! targets (`linux`, `macos`, `windows`). Unsupported targets such as FreeBSD
//! exclude the module at its owning boundary without falling back to a host
//! implementation or failing with an unresolved `PlatformThread` signature.
#![cfg(feature = "codegen")]

use verum_ast::cfg::{CfgEvaluator, TargetConfig};
use verum_ast::decl::MountTreeKind;
use verum_ast::{ItemKind, Module};
use verum_common::{List, Text};
use verum_fast_parser::Parser;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::deserialize::deserialize_module_validated;
use verum_vbc::serialize::serialize_module;
use verum_vbc::types::TypeRef;

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
const LINUX: &str = "x86_64-unknown-linux-gnu";
const MACOS: &str = "aarch64-apple-darwin";
const WINDOWS: &str = "x86_64-pc-windows-msvc";
const FREEBSD: &str = "x86_64-unknown-freebsd";

fn parse(rel_path: &str) -> Module {
    let source = std::fs::read_to_string(format!("{ROOT}/{rel_path}")).unwrap();
    Parser::new(&source).parse_module().unwrap()
}

fn codegen(target: &str) -> VbcCodegen {
    VbcCodegen::with_config(
        CodegenConfig::new("runtime_thread_boundary").with_target(TargetConfig::for_target(target)),
    )
}

fn platform_mount_targets(module: &Module, cfg: &CfgEvaluator) -> List<(Text, Text)> {
    let mut found = List::new();
    for item in &module.items {
        if !cfg.should_include_item(item) {
            continue;
        }
        let ItemKind::Mount(mount) = &item.kind else {
            continue;
        };
        if let MountTreeKind::Nested { prefix, trees } = &mount.tree.kind {
            let prefix_name = prefix.to_string().replace("::", ".");
            for tree in trees {
                if let MountTreeKind::Path(path) = &tree.kind {
                    if let Some(alias) = &tree.alias {
                        if alias.name.as_str() == "PlatformThread"
                            || alias.name.as_str() == "platform_yield"
                        {
                            found.push((
                                Text::from(format!("{prefix_name}.{}", path.to_string().replace("::", "."))),
                                Text::from(alias.name.as_str()),
                            ));
                        }
                    }
                }
            }
        }
    }
    found
}

fn trimmed_thread_interface() -> Module {
    let mut thread = parse("core/runtime/thread.vr");
    thread.items.retain(|item| match &item.kind {
        ItemKind::Module(_) => true,
        ItemKind::Mount(mount) => {
            matches!(
                &mount.tree.kind,
                MountTreeKind::Nested { prefix, .. }
                    if {
                        let normalized = prefix.to_string().replace("::", ".");
                        normalized.starts_with("core.sys.") && normalized.ends_with(".thread")
                    }
            )
        }
        ItemKind::Type(decl) => matches!(decl.name.name.as_str(), "ThreadJoinHandle" | "ThreadId"),
        _ => false,
    });
    // Replace generic payload fields unrelated to PlatformThread with minimal unit placeholders
    // while keeping the real `platform: PlatformThread` field on `ThreadJoinHandle`.
    for item in &mut thread.items {
        if let ItemKind::Type(decl) = &mut item.kind {
            if decl.name.name.as_str() == "ThreadJoinHandle" {
                if let verum_ast::TypeDeclBody::Record(fields) = &mut decl.body {
                    fields.retain(|field| field.name.name.as_str() == "platform");
                    assert_eq!(fields.len(), 1);
                }
            }
        }
    }
    thread
}

fn trimmed_platform_thread_provider(rel_path: &str, type_name: &str) -> Module {
    let mut provider = parse(rel_path);
    provider.items.retain(|item| match &item.kind {
        ItemKind::Module(_) => true,
        ItemKind::Type(decl) => decl.name.name.as_str() == type_name,
        _ => false,
    });
    // Keep the real nominal declaration identity while stripping unrelated OS field types.
    for item in &mut provider.items {
        if let ItemKind::Type(decl) = &mut item.kind {
            if decl.name.name.as_str() == type_name {
                if let verum_ast::TypeDeclBody::Record(fields) = &mut decl.body {
                    fields.clear();
                }
            }
        }
    }
    provider
}

#[test]
fn runtime_thread_declares_explicit_supported_platform_boundary() {
    let thread = parse("core/runtime/thread.vr");
    let header_idx = thread
        .file_header_index()
        .expect("core/runtime/thread.vr must declare a module header");

    for (triple, expected_mod, expected_type) in [
        (LINUX, "core.sys.linux.thread", "LinuxThread"),
        (MACOS, "core.sys.darwin.thread", "DarwinThread"),
        (WINDOWS, "core.sys.windows.thread", "WindowsThread"),
    ] {
        let cfg = CfgEvaluator::for_target(triple);
        assert!(
            cfg.should_include_item(&thread.items[header_idx]),
            "{triple} must include core.runtime.thread"
        );
        let mounts = platform_mount_targets(&thread, &cfg);
        assert_eq!(
            mounts,
            List::from_iter([
                (
                    Text::from(format!("{expected_mod}.{expected_type}")),
                    Text::from("PlatformThread"),
                ),
                (
                    Text::from(format!("{expected_mod}.yield_now")),
                    Text::from("platform_yield"),
                ),
            ]),
            "unexpected PlatformThread mount selection for {triple}"
        );
    }

    let freebsd_cfg = CfgEvaluator::for_target(FREEBSD);
    assert!(
        !freebsd_cfg.should_include_item(&thread.items[header_idx]),
        "FreeBSD must exclude core.runtime.thread at its file header"
    );
    assert!(
        platform_mount_targets(&thread, &freebsd_cfg).is_empty(),
        "FreeBSD must not select any PlatformThread backend"
    );
}

#[test]
fn supported_targets_bind_thread_join_handle_platform_across_wire_roundtrip() {
    let thread = trimmed_thread_interface();
    for (triple, provider_path, provider_owner, platform_type) in [
        (
            LINUX,
            "core/sys/linux/thread.vr",
            "core.sys.linux.thread",
            "LinuxThread",
        ),
        (
            MACOS,
            "core/sys/darwin/thread.vr",
            "core.sys.darwin.thread",
            "DarwinThread",
        ),
        (
            WINDOWS,
            "core/sys/windows/thread.vr",
            "core.sys.windows.thread",
            "WindowsThread",
        ),
    ] {
        let provider = trimmed_platform_thread_provider(provider_path, platform_type);
        let module = codegen(triple)
            .collect_owned_declaration_interface(&[
                (provider_owner, &provider),
                ("core.runtime", &thread),
            ])
            .unwrap_or_else(|err| panic!("{triple} failed owned interface collection: {err}"));
        let bytes = serialize_module(&module).unwrap();
        let wire = deserialize_module_validated(&bytes).unwrap();

        for (stage, image) in [("source", module), ("wire", wire)] {
            let platform_desc = image
                .types
                .iter()
                .find(|ty| {
                    image.get_string(ty.name) == Some(platform_type)
                        && ty.origin_module.and_then(|id| image.get_string(id))
                            == Some(provider_owner)
                })
                .unwrap_or_else(|| {
                    panic!("{triple} ({stage}) missing {provider_owner}.{platform_type}")
                });

            let handle_desc = image
                .types
                .iter()
                .find(|ty| {
                    image.get_string(ty.name) == Some("ThreadJoinHandle")
                        && ty.origin_module.and_then(|id| image.get_string(id))
                            == Some("core.runtime.thread")
                })
                .unwrap_or_else(|| {
                    panic!("{triple} ({stage}) missing core.runtime.thread.ThreadJoinHandle")
                });

            let platform_field = handle_desc
                .fields
                .iter()
                .find(|field| image.get_string(field.name) == Some("platform"))
                .expect("ThreadJoinHandle.platform field");
            assert_eq!(
                platform_field.type_ref,
                TypeRef::Concrete(platform_desc.id),
                "{triple} ({stage}) ThreadJoinHandle.platform must resolve to {platform_type}"
            );
        }
    }
}

#[test]
fn freebsd_excludes_runtime_thread_cleanly_and_rejects_consumers_at_the_boundary() {
    let thread = trimmed_thread_interface();
    let darwin_provider = trimmed_platform_thread_provider("core/sys/darwin/thread.vr", "DarwinThread");
    let linux_provider = trimmed_platform_thread_provider("core/sys/linux/thread.vr", "LinuxThread");
    let windows_provider =
        trimmed_platform_thread_provider("core/sys/windows/thread.vr", "WindowsThread");

    // 1. Target selection on FreeBSD excludes `core.runtime.thread` without
    //    failing on an unresolved `PlatformThread` signature or falling back
    //    to any host implementation.
    let module = codegen(FREEBSD)
        .collect_owned_declaration_interface(&[
            ("core.sys.darwin", &darwin_provider),
            ("core.sys.linux", &linux_provider),
            ("core.sys.windows", &windows_provider),
            ("core.runtime", &thread),
        ])
        .expect("FreeBSD target selection must cleanly exclude core.runtime.thread");
    assert!(
        !module.types.iter().any(|ty| {
            ty.origin_module.and_then(|id| module.get_string(id)) == Some("core.runtime.thread")
        }),
        "FreeBSD must not register core.runtime.thread declarations"
    );

    // 2. Negative control: an explicit FreeBSD consumer of `core.runtime.thread`
    //    is rejected at the owning boundary rather than silently picking up a
    //    host platform backend.
    let consumer = Parser::new(
        r#"
module fixture.freebsd_consumer;
mount core.runtime.thread.ThreadJoinHandle;
public fn inspect(handle: ThreadJoinHandle<Int>) -> Int { 0 }
"#,
    )
    .parse_module()
    .unwrap();
    let err = codegen(FREEBSD)
        .collect_owned_declaration_interface(&[
            ("core.sys.darwin", &darwin_provider),
            ("core.sys.linux", &linux_provider),
            ("core.sys.windows", &windows_provider),
            ("core.runtime", &thread),
            ("fixture", &consumer),
        ])
        .expect_err("FreeBSD consumer of core.runtime.thread must be rejected");
    let message = err.to_string();
    assert!(
        message.contains("ThreadJoinHandle") && !message.contains("PlatformThread"),
        "expected boundary rejection for ThreadJoinHandle without PlatformThread leak, got: {message}"
    );
}
