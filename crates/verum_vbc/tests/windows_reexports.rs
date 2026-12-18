//! The Windows facade must bind names from its own providers even when
//! a root-level time or I/O module with the same leaf exists.
#![cfg(feature = "codegen")]

use std::fs;
use verum_ast::{ItemKind, PathSegment, cfg::TargetConfig, mount_paths::mount_paths};
use verum_common::Text;
use verum_fast_parser::Parser;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};

// Item spans start at the keyword. Retain the visibility on the same line.
fn declaration<'a>(source: &'a str, item: &verum_ast::Item) -> &'a str {
    let start = source[..item.span.start as usize]
        .rfind('\n')
        .map_or(0, |pos| pos + 1);
    &source[start..item.span.end as usize]
}

/// Retain the complete source declarations of the selected mount groups.
/// The rest of the system API is unrelated to this client.
fn windows_exports() -> Text {
    let source = include_str!("../../../core/sys/windows/mod.vr");
    let module = Parser::new(source).parse_module().unwrap();
    let mut declarations = Text::from("module core.sys.windows;\n");
    for item in &module.items {
        let ItemKind::Mount(mount) = &item.kind else {
            continue;
        };
        if mount.visibility.is_public()
            && mount_paths(&mount.tree).any(|leaf| {
                matches!(leaf.path.segments.last(), Some(PathSegment::Name(id))
                if matches!(id.as_str(), "WindowsStopwatch" | "OverlappedEntry"))
            })
        {
            declarations.push_str(declaration(source, item));
            declarations.push('\n');
        }
    }
    declarations
}

#[test]
fn windows_time_and_completion_exports_keep_the_defining_owner() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().join("core");
    fs::create_dir_all(root.join("sys/windows")).unwrap();
    fs::create_dir_all(root.join("client")).unwrap();
    fs::write(
        root.join("mod.vr"),
        "module core; public module sys; public module time; public module io;",
    )
    .unwrap();
    fs::write(
        root.join("sys/mod.vr"),
        "module core.sys; public module windows;",
    )
    .unwrap();
    fs::write(root.join("time.vr"),"module core.time; public type WindowsDuration is (Bool); public type WindowsInstant is (Bool);").unwrap();
    fs::write(
        root.join("io.vr"),
        "module core.io; public type OverlappedEntry is (Bool);",
    )
    .unwrap();
    let exports = windows_exports();
    fs::write(root.join("sys/windows/mod.vr"), exports.as_str()).unwrap();
    let time = include_str!("../../../core/sys/windows/time.vr");
    let kernel = include_str!("../../../core/sys/windows/kernel32.vr");
    let declarations = |source: &str, names: &[&str]| {
        let module = Parser::new(source).parse_module().unwrap();
        let mut selected = Text::new();
        for item in &module.items {
            let name = match &item.kind {
                ItemKind::Type(decl) => decl.name.as_str(),
                ItemKind::Function(decl) => decl.name.as_str(),
                ItemKind::Const(decl) => decl.name.as_str(),
                _ => continue,
            };
            if names.contains(&name) {
                selected.push_str(declaration(source, item));
                selected.push('\n');
            }
        }
        selected
    };
    let provider = declarations(
        time,
        &[
            "WindowsDuration",
            "WindowsInstant",
            "WindowsStopwatch",
            "WindowsPerfCounter",
            "WindowsDeadlineTimer",
            "NANOS_PER_SEC",
            "NANOS_PER_MILLI",
            "NANOS_PER_MICRO",
            "monotonic_nanos",
            "monotonic_micros",
            "monotonic_millis",
            "sleep",
            "sleep_ms",
            "sleep_us",
            "get_perf_freq",
        ],
    );
    fs::write(
        root.join("sys/windows/time.vr"),
        format!("module core.sys.windows.time;\n{provider}"),
    )
    .unwrap();
    let entry = declarations(kernel, &["OverlappedEntry"]);
    fs::write(
        root.join("sys/windows/kernel32.vr"),
        format!("module core.sys.windows.kernel32; public type Overlapped is (Int);\n{entry}"),
    )
    .unwrap();
    let file = root.join("client/clock.vr");
    let client =
        "module core.client.clock; mount core.sys.windows.{Duration, Instant, OverlappedEntry};
        public type Event is { delay: Duration, when_at: Instant, completion: OverlappedEntry };
        public fn id(event: Event) -> Event { event }";
    fs::write(&file, client).unwrap();
    let ast = Parser::new(client).parse_module().unwrap();
    let compile = || {
        VbcCodegen::with_config(
            CodegenConfig::new("core.client.clock")
                .with_target(TargetConfig::for_target("x86_64-pc-windows-msvc"))
                .with_validation(),
        )
        .compile_module_with_mounts(&ast, file.to_str().unwrap(), root.to_str().unwrap())
    };
    let result = compile().expect("real Windows exports must resolve without ambient imports");
    let event = result
        .types
        .iter()
        .find(|ty| result.get_string(ty.name) == Some("Event"))
        .unwrap();
    for (i, (name, owner)) in [
        ("WindowsDuration", "core.sys.windows.time"),
        ("WindowsInstant", "core.sys.windows.time"),
        ("OverlappedEntry", "core.sys.windows.kernel32"),
    ]
    .into_iter()
    .enumerate()
    {
        let target = result
            .types
            .iter()
            .find(|ty| {
                result.get_string(ty.name) == Some(name)
                    && ty.origin_module.and_then(|id| result.get_string(id)) == Some(owner)
            })
            .unwrap();
        assert_eq!(
            event.fields[i].declaration_type,
            Some(verum_vbc::types::TypeRef::Concrete(target.id))
        );
    }
    for (from, to) in [
        ("WindowsDuration as Duration", "Duration"),
        ("WindowsInstant as Instant", "Instant"),
        ("kernel32.OverlappedEntry", "io.OverlappedEntry"),
    ] {
        let wrong = exports.as_str().replace(from, to);
        assert_ne!(wrong, exports.as_str());
        fs::write(root.join("sys/windows/mod.vr"), wrong).unwrap();
        assert!(
            compile().is_err(),
            "stale Windows export accepted for {from}"
        );
    }
}
