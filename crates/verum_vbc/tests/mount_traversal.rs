//! Project-sized mount paths must be independent of Rust call-stack depth.
#![cfg(feature = "codegen")]

use std::{fs, path::Path};
use verum_fast_parser::Parser;
use verum_vbc::codegen::{CodegenConfig, CodegenError, VbcCodegen};

fn chain(root: &Path, count: usize, inline: bool) {
    fs::write(root.join("mod.vr"), "module chain;").unwrap();
    for i in 0..count {
        let next = (i + 1) % count;
        let edge = if inline {
            format!("public module part {{ mount chain.node{next}.part.*; }}")
        } else {
            format!("mount chain.node{next}.next{next};")
        };
        fs::write(
            root.join(format!("node{i}.vr")),
            format!("module chain.node{i}; {edge} public fn next{i}() -> Int {{ 1 }}"),
        )
        .unwrap();
    }
}

fn resolve(root: &Path, entry: &str) -> Result<VbcCodegen, CodegenError> {
    let file = root.join("entry.vr");
    fs::write(&file, entry).unwrap();
    let module = Parser::new(entry).parse_module().unwrap();
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("chain.entry").with_validation());
    cg.compile_module_with_mounts(&module, file.to_str().unwrap(), root.to_str().unwrap())?;
    Ok(cg)
}

#[test]
fn file_cycle_reaches_last_declaration_once() {
    let dir = tempfile::tempdir().unwrap();
    chain(dir.path(), 1024, false);
    let compiled = resolve(dir.path(),
        "module chain.entry; mount chain.node0.next0; mount chain.node0.next0; fn start() -> Int { next0() }"
    ).unwrap();
    let exports = compiled.export_function_view();
    let mut declarations = verum_common::Set::new();
    for i in 0..1024 {
        let key = verum_common::Text::from(format!("chain.node{i}.next{i}"));
        let function = exports.get(&key).unwrap_or_else(|| panic!("missing {key}"));
        assert!(declarations.insert(function.id), "aliased {key}");
    }
    assert!(exports.contains_key(&"chain.entry.start".into()));
}

#[test]
fn inline_glob_cycle_resumes_the_enclosing_source() {
    let dir = tempfile::tempdir().unwrap();
    chain(dir.path(), 512, true);
    fs::write(
        dir.path().join("after.vr"),
        "module chain.after; public fn tail() -> Int { 73 }",
    )
    .unwrap();
    let compiled = resolve(dir.path(),
        "module chain.entry; mount chain.node0.part.*; mount chain.after.tail; fn start() -> Int { tail() }"
    ).unwrap();
    let exports = compiled.export_function_view();
    assert!(exports.contains_key(&"chain.after.tail".into()));
    for i in 0..512 {
        let key = verum_common::Text::from(format!("chain.node{i}.next{i}"));
        assert!(exports.contains_key(&key), "missing {key}");
    }
}

#[test]
fn excessive_work_reports_the_dependency_instead_of_a_partial_graph() {
    let dir = tempfile::tempdir().unwrap();
    chain(dir.path(), 4096, false);
    let error = resolve(dir.path(), "module chain.entry; mount chain.node0.next0;")
        .err()
        .expect("root and 4096 children exceed the active scan budget");
    let detail = error.to_string();
    assert!(
        detail.contains("4096 active modules") && detail.contains("chain.node4095"),
        "{detail}"
    );
}

#[test]
fn inline_file_keeps_one_snapshot_and_rechecks_each_consumer() {
    use std::cell::Cell;
    use verum_ast::{FileId, SourceFile};
    use verum_common::Shared;
    use verum_vbc::codegen::{CodegenErrorKind, ItemFailurePolicy, SourceMountSession};

    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    for name in ["mod.vr", "facade.vr", "inner.vr", "storage.vr"] {
        fs::write(root.join(name), "module disk_decoy;").unwrap();
    }
    let parse = |source, id| {
        verum_fast_parser::FastParser::new()
            .parse_module_str(source, FileId::new(id))
            .unwrap()
    };
    let ordinary = parse("module app.entry; mount core.facade;", 3);
    let reader = parse(
        "module app.reader; mount core.facade.api.*;
         public fn relay(p: Parcel) -> Parcel { p }",
        4,
    );

    // Keep the paths fixed across resolutions. Both the source IDs and the
    // visibility of the inline module change independently of the disk bytes.
    for (run, (inline_first, restricted)) in
        [(true, false), (true, true), (false, true), (false, false)]
            .into_iter()
            .enumerate()
    {
        #[cfg(unix)]
        if run == 2 {
            // core.facade and core.facade.api now select different spellings
            // of the same file. Its declaration still owns core.facade.
            fs::create_dir(root.join("facade")).unwrap();
            std::os::unix::fs::symlink("../facade.vr", root.join("facade/api.vr")).unwrap();
        }
        let base = 30 + run as u32 * 10;
        let visibility = if restricted { "public(cog)" } else { "public" };
        let facade = format!(
            "module core.facade; mount core.inner;
             {visibility} module api {{ public mount core.storage.Parcel; }}"
        );
        let opens = Cell::new([0usize; 4]);
        let open = |path: &Path| {
            let (slot, source) = if path.ends_with("mod.vr") {
                (0, "module core;")
            } else if path.ends_with("facade.vr") || path.ends_with("facade/api.vr") {
                (1, facade.as_str())
            } else if path.ends_with("inner.vr") {
                // The inline projection can run while its file is active.
                (2, "module core.inner; mount core.facade.api.*;")
            } else if path.ends_with("storage.vr") {
                (3, "module core.storage; public type Parcel is { value: Int };")
            } else {
                return Err(CodegenError::internal(format!("unexpected source {path:?}")));
            };
            let mut counts = opens.get();
            counts[slot] += 1;
            opens.set(counts);
            Ok(Shared::new(SourceFile::new(
                FileId::new(base + slot as u32),
                path.display().to_string(),
                source.to_owned(),
            )))
        };
        let next = Cell::new(80);
        let allocate_id = || {
            let id = next.get();
            next.set(id + 1);
            FileId::new(id)
        };
        let mut roots = [(&ordinary, "entry.vr"), (&reader, "reader.vr")];
        if inline_first {
            roots.reverse();
        }
        let mut cg = VbcCodegen::with_config(CodegenConfig::new("app"));
        cg.initialize();
        let result = cg.resolve_unit_mounts(
            &roots,
            root.to_str().unwrap(),
            Some(SourceMountSession { open: &open, allocate_id: &allocate_id }),
        );
        let early_refusal = inline_first && restricted;
        let expected = if early_refusal { [1, 1, 0, 0] } else { [1; 4] };
        assert_eq!(opens.get(), expected, "run {run}, {result:?}");
        assert_eq!(next.get(), if early_refusal { 80 } else { 81 });
        if restricted {
            let error = result.unwrap_err();
            assert!(
                matches!(&error.kind, CodegenErrorKind::InvalidSourceMount(messages)
                    if messages.iter().any(|m| m.contains("core.facade.api") && m.contains("app.reader"))),
                "{error:?}"
            );
            assert_eq!(error.span.unwrap().file_id, FileId::new(base + 1));
            continue;
        }
        result.unwrap();
        let entries = roots.map(|(module, _)| module);
        cg.collect_unit_declarations(&entries).unwrap();
        cg.compile_unit_items(&entries, ItemFailurePolicy::Strict).unwrap();
        let image = cg.finalize_module_from_state().unwrap();
        let relay = image.find_function_by_name("app.reader.relay").unwrap();
        let function = image.get_function(relay).unwrap();
        let parcel = image.get_type(function.params[0].type_ref.base_type_id().unwrap()).unwrap();
        assert_eq!(function.return_type.base_type_id(), Some(parcel.id));
        assert_eq!(parcel.source_declaration.as_ref().unwrap().span.file_id, FileId::new(base + 3));
        assert_eq!(parcel.origin_module.and_then(|s| image.get_string(s)), Some("core.storage"));
    }
}

#[test]
fn supplied_header_and_ordinary_file_own_their_inline_scopes_without_reopening() {
    use std::cell::Cell;
    use verum_ast::FileId;
    use verum_vbc::codegen::{CodegenErrorKind, SourceMountSession};

    let dir = tempfile::tempdir().unwrap();
    let core = dir.path().join("core");
    fs::create_dir(&core).unwrap();
    let header_path = core.join("mod.vr");
    let facade_path = core.join("facade.vr");
    let reader_path = dir.path().join("reader.vr");
    fs::write(&header_path, "module disk_decoy;").unwrap();
    fs::write(&facade_path, "module disk_decoy.other;").unwrap();

    let parse = |source: &str, id| {
        verum_fast_parser::FastParser::new()
            .parse_module_str(source, FileId::new(id))
            .unwrap()
    };
    let reader = parse(
        "module app.reader; mount core.root_api.*; mount core.facade.api.*;",
        3,
    );
    for (root_vis, file_vis, denied) in [
        ("public", "public", None),
        ("public(cog)", "public", Some(("core.root_api", 71, 0))),
        ("public", "public(cog)", Some(("core.facade.api", 92, 1))),
    ] {
        let header = parse(&format!("module core; {root_vis} module root_api {{}}"), 71);
        let facade = parse(&format!("module core.facade; {file_vis} module api {{}}"), 92);
        for reader_first in [true, false] {
            let mut roots = [
                (&reader, reader_path.to_str().unwrap()),
                (&header, header_path.to_str().unwrap()),
                (&facade, facade_path.to_str().unwrap()),
            ];
            if !reader_first {
                roots.rotate_left(1);
            }
            let opens = Cell::new(0);
            let open = |path: &Path| {
                opens.set(opens.get() + 1);
                Err(CodegenError::internal(format!("reopened supplied source {path:?}")))
            };
            let issued = Cell::new(0);
            let allocate_id = || {
                let id = issued.get();
                issued.set(id + 1);
                FileId::new(100 + id)
            };
            let mut cg = VbcCodegen::with_config(CodegenConfig::new("core"));
            cg.initialize();
            let result = cg.resolve_unit_mounts(
                &roots,
                core.to_str().unwrap(),
                Some(SourceMountSession { open: &open, allocate_id: &allocate_id }),
            );
            assert_eq!(opens.get(), 0, "reader first {reader_first}, {result:?}");
            if let Some((owner, file, preceding)) = denied {
                let error = result.unwrap_err();
                assert!(
                    matches!(&error.kind, CodegenErrorKind::InvalidSourceMount(messages)
                        if messages.iter().any(|m| m.contains(owner) && m.contains("app.reader"))),
                    "{error:?}"
                );
                assert_eq!(error.span.unwrap().file_id, FileId::new(file));
                assert_eq!(issued.get(), preceding);
            } else {
                result.unwrap();
                // Reaching both scopes rules out silently skipping a caller root.
                assert_eq!(issued.get(), 2);
            }
        }
    }
}

#[test]
fn disabled_supplied_file_is_reserved_when_another_entry_mounts_it() {
    use std::cell::Cell;
    use verum_ast::FileId;
    use verum_vbc::codegen::SourceMountSession;

    let dir = tempfile::tempdir().unwrap();
    let core = dir.path().join("core");
    fs::create_dir(&core).unwrap();
    let header_path = core.join("mod.vr");
    let off_path = core.join("off.vr");
    let reader_path = dir.path().join("reader.vr");
    fs::write(&header_path, "module core;").unwrap();
    fs::write(&off_path, "module core.off;").unwrap();
    fs::write(core.join("poison.vr"), "invalid source").unwrap();
    let parse = |source: &str, id| {
        verum_fast_parser::FastParser::new()
            .parse_module_str(source, FileId::new(id))
            .unwrap()
    };
    let header = parse("module core; public module live {}", 10);
    let off = parse("@cfg(any()) module core.off; mount core.poison;", 11);
    let reader = parse("module app.reader; mount core.off; mount core.live.*;", 12);
    for reader_first in [true, false] {
        let mut roots = [
            (&reader, reader_path.to_str().unwrap()),
            (&off, off_path.to_str().unwrap()),
            (&header, header_path.to_str().unwrap()),
        ];
        if !reader_first {
            roots.reverse();
        }
        let open = |path: &Path| {
            Err(CodegenError::internal(format!("unexpected source {path:?}")))
        };
        let issued = Cell::new(0);
        let allocate_id = || {
            let id = issued.get();
            issued.set(id + 1);
            FileId::new(100 + id)
        };
        let mut cg = VbcCodegen::with_config(CodegenConfig::new("core"));
        cg.initialize();
        cg.resolve_unit_mounts(
            &roots,
            core.to_str().unwrap(),
            Some(SourceMountSession { open: &open, allocate_id: &allocate_id }),
        )
        .unwrap();
        assert_eq!(issued.get(), 1, "the live sibling still needs its inline scope");
    }
}

#[test]
fn conflicting_supplied_aliases_report_the_second_source_span() {
    use verum_ast::FileId;
    use verum_vbc::codegen::CodegenErrorKind;

    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("nested")).unwrap();
    fs::write(root.join("mod.vr"), "module core;").unwrap();
    let path = root.join("facade.vr");
    let alias = root.join("nested").join("..").join("facade.vr");
    fs::write(&path, "module core.facade;").unwrap();
    assert_ne!(path, alias);
    assert_eq!(fs::canonicalize(&path).unwrap(), fs::canonicalize(&alias).unwrap());

    let first = verum_fast_parser::FastParser::new()
        .parse_module_str("module core.facade; public module left {}", FileId::new(17))
        .unwrap();
    let second = verum_fast_parser::FastParser::new()
        .parse_module_str("module core.facade; public module right_side {}", FileId::new(49))
        .unwrap();
    for reversed in [false, true] {
        let mut roots = [(&first, path.to_str().unwrap()), (&second, alias.to_str().unwrap())];
        if reversed {
            roots.reverse();
        }
        let mut cg = VbcCodegen::with_config(CodegenConfig::new("core"));
        cg.initialize();
        let error = cg
            .resolve_unit_mounts(&roots, root.to_str().unwrap(), None)
            .expect_err("one physical file cannot supply two different declarations");
        assert!(matches!(&error.kind, CodegenErrorKind::InvalidSourceMount(_)), "{error:?}");
        assert_eq!(error.span, Some(roots[1].0.span));
    }
}

#[test]
fn supplied_case_variant_is_virtual_only_when_the_path_is_absent() {
    use verum_ast::FileId;
    use verum_vbc::codegen::CodegenErrorKind;

    let dir = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(dir.path()).unwrap();
    fs::write(root.join("facade.vr"), "module disk_decoy;").unwrap();
    let path = root.join("Facade.vr");
    let aliases_disk = path.try_exists().unwrap();
    let supplied = verum_fast_parser::FastParser::new()
        .parse_module_str("module core.facade;", FileId::new(49))
        .unwrap();
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("core"));
    cg.initialize();
    let roots = [(&supplied, path.to_str().unwrap())];
    let result = cg.resolve_unit_mounts(&roots, root.to_str().unwrap(), None);
    if aliases_disk {
        let error = result.expect_err("supplied paths must match the exact file name");
        assert!(matches!(&error.kind, CodegenErrorKind::InvalidSourceMount(_)), "{error:?}");
        assert_eq!(error.span, Some(supplied.span));
    } else {
        result.expect("a virtual source can coexist with a differently cased file");
    }
}
