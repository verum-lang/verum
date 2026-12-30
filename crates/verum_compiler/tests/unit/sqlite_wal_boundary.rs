//! SQLite WAL operations cross the pager boundary through the writer that owns both indexes.
use super::*;

#[test]
fn slab_page_metadata_requires_a_mutable_receiver_to_write() {
    let session = crate::Session::new(crate::CompilerOptions::default());
    let (registry, phase) = release_stdlib_graph(&session);
    let check = |body: &str| {
        let source = format!("module application; mount core.mem.allocator.AllocPageHeader; {body}");
        let module = Parser::new(&source).parse_module().unwrap();
        check_source_module(&mut phase.configured_checker(), "application", &module, &registry)
    };
    check("fn read(p: &AllocPageHeader) -> UInt8 { p.slot_metadata()[0] }
           fn write(p: &mut AllocPageHeader) { p.slot_metadata_mut()[0] = 129_u8; }")
        .expect("public metadata access");
    for body in [
        "fn forge(p: &AllocPageHeader) { p.slot_metadata()[0] = 129_u8; }",
        "fn forge(p: &mut AllocPageHeader) { let bytes = p.slot_metadata(); bytes[0] = 129_u8; }",
    ] {
        let errors = check(body).expect_err("shared metadata permitted a write");
        assert!(errors.iter().any(|error| error.message().contains("shared reference")), "{body}: {errors:#?}");
    }
}

#[test]
fn sqlite_allocator_keeps_handle_sizes_and_accounting_under_their_owners() {
    let session = crate::Session::new(crate::CompilerOptions::default());
    let (registry, phase) = release_stdlib_graph(&session);
    for owner in ["core.database.sqlite.native.free_api.ptr", "core.database.sqlite.native.free_api.engine"] {
        let module = registry.read().get_by_path(owner).unwrap().ast.clone();
        check_source_module(&mut phase.configured_checker(), owner, &module, &registry)
            .unwrap_or_else(|diagnostics| panic!("{owner}: {diagnostics:#?}"));
    }
    let client = include_str!("../../../../vcs/specs/L2-standard/database/sqlite/free_api/alloc_smoke.vr");
    let module = Parser::new(client).parse_module().unwrap();
    check_source_module(&mut phase.configured_checker(), "application", &module, &registry)
        .unwrap_or_else(|diagnostics| panic!("SQLite allocation client: {diagnostics:#?}"));
    for (owner, name, field) in [("ptr", "OpaqueHandle", "size"), ("engine", "FreeEngine", "outstanding_bytes")] {
        let source = format!("module application; mount core.database.sqlite.native.free_api.{owner}.{name};
            fn forge(value: &mut {name}) {{ value.{field} = 1_i64; }}");
        let module = Parser::new(&source).parse_module().unwrap();
        let errors = check_source_module(&mut phase.configured_checker(), "application", &module, &registry)
            .expect_err("outside caller modified private allocator state");
        assert!(errors.iter().any(|error| error.code() == Some("E202") && error.message().contains(field)), "{errors:#?}");
    }
}

#[test]
fn sqlite_wal_reader_uses_the_private_writer_and_wire_header_contracts() {
    let session = crate::Session::new(crate::CompilerOptions::default());
    let (registry, phase) = release_stdlib_graph(&session);
    for owner in [
        "core.database.sqlite.native.l1_pager.wal_reader",
        "core.database.sqlite.native.l1_pager.wal_writer",
        "core.database.sqlite.native.l1_pager.wal_state",
        "core.database.sqlite.native.l1_pager.wal_index",
        "core.database.sqlite.native.l1_pager.journal.wal",
        "core.database.sqlite.native.l1_pager.recovery",
        "core.database.sqlite.native.wal_frame_layout.constants",
        "core.database.sqlite.native.wal_frame_layout.file_header",
        "core.database.sqlite.native.wal_frame_layout.frame_header",
    ] {
        let module = registry.read().get_by_path(owner).unwrap().ast.clone();
        check_source_types(
            &mut phase.configured_checker(),
            owner,
            &module,
            &registry,
            |error| error.to_diagnostic_with_span(Some(|span| session.convert_span(span))),
        )
        .unwrap_or_else(|errors| panic!("{owner}: {errors:#?}"));
    }

    let fixture = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../core-tests/database/sqlite/native/l1_pager/wal_recovery_test.vr"),
    )
    .expect("SQLite WAL fixture");
    let module = Parser::new(&fixture)
        .parse_module()
        .expect("SQLite WAL fixture");
    let owner = "core.database.sqlite.native.l1_pager.tests.wal_recovery";
    check_source_module(&mut phase.configured_checker(), owner, &module, &registry)
        .unwrap_or_else(|errors| panic!("{owner}: {errors:#?}"));

    for owner in ["core.database.sqlite.native.l1_pager.probe", "application"] {
        let module = |body: &str| {
            let source = format!(
                "module {owner}; mount core.database.sqlite.native.l1_pager.wal_writer.WalWriter; {body}"
            );
            Parser::new(&source)
                .parse_module()
                .expect("WAL client grammar")
        };
        let observer = module("fn last_frame(writer: &WalWriter) -> Int { writer.mx_frame() }");
        check_source_module(&mut phase.configured_checker(), owner, &observer, &registry)
            .unwrap_or_else(|errors| panic!("{owner}: {errors:#?}"));

        for (body, field) in [
            (
                "fn read(writer: &WalWriter) { let state = &writer.state; }",
                "state",
            ),
            (
                "fn borrow(writer: &mut WalWriter) { let index = &mut writer.index; }",
                "index",
            ),
            (
                "fn borrow(writer: &mut WalWriter) { let backend = &mut writer.backend; }",
                "backend",
            ),
            (
                "fn steal(writer: &mut WalWriter) { let seed = &mut writer.header_seed; }",
                "header_seed",
            ),
            (
                "fn steal(writer: &mut WalWriter) { let sum = &mut writer.running; }",
                "running",
            ),
            (
                "fn seek(writer: &mut WalWriter) { writer.write_cursor = 0; }",
                "write_cursor",
            ),
            (
                "fn forge(writer: WalWriter) -> WalWriter { WalWriter { write_cursor: 0, ..writer } }",
                "backend",
            ),
        ] {
            let errors = check_source_module(
                &mut phase.configured_checker(),
                owner,
                &module(body),
                &registry,
            )
            .expect_err("WAL client accessed a private writer field");
            assert!(
                errors.iter().any(|error| error.code() == Some("E202")
                    && error.message().contains(field)
                    && error
                        .message()
                        .contains("core.database.sqlite.native.l1_pager.wal_writer")),
                "{owner}: {body}: {errors:#?}"
            );
        }
    }
}

#[test]
fn sqlite_pager_keeps_live_cache_and_journal_state_with_the_owner() {
    let session = crate::Session::new(crate::CompilerOptions::default());
    let (registry, phase) = release_stdlib_graph(&session);
    for owner in [
        "core.database.sqlite.native.l0_vfs.locking",
        match session.cfg_evaluator().config().target_os.as_str() {
            "windows" => "core.database.sqlite.native.l0_vfs.win32_vfs",
            _ => "core.database.sqlite.native.l0_vfs.posix_vfs",
        },
        "core.database.sqlite.native.l1_pager.pager",
        "core.database.sqlite.native.l1_pager.page_cache",
        "core.database.sqlite.native.l1_pager.actor",
        "core.database.sqlite.native.l1_pager.wal_pager",
        "core.database.sqlite.native.l1_pager.vfs_injection",
    ] {
        let module = registry.read().get_by_path(owner).unwrap().ast.clone();
        check_source_module(&mut phase.configured_checker(), owner, &module, &registry)
            .unwrap_or_else(|errors| panic!("{owner}: {errors:#?}"));
    }
    let workspace = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    for (file, module_name) in [
        (
            "core-tests/database/sqlite/native/l1_pager/page_cache_test.vr",
            "page_cache",
        ),
        (
            "core-tests/database/sqlite/native/l1_pager/posix_page_test.vr",
            "posix_page",
        ),
        (
            "vcs/specs/L2-standard/database/sqlite/l1_pager/page_cache_lru.vr",
            "cache_lru",
        ),
    ] {
        let fixture = std::fs::read_to_string(workspace.join(file)).expect("pager fixture");
        let module = Parser::new(&fixture)
            .parse_module()
            .expect("pager fixture grammar");
        let owner = format!("core.database.sqlite.native.l1_pager.tests.{module_name}");
        // Use the provider graph's source-selection policy for clients too.
        // Checking the raw parser tree tries to import both platform drivers.
        let select = |target: &TargetConfig| {
            let mut selected = prepare_source_roster(
                &[(owner.as_str(), file, &module)],
                target,
                session.language_features().meta.derive,
            ).expect("pager fixture selection");
            assert_eq!(selected.len(), 1);
            selected.pop().unwrap().2
        };
        if module_name == "posix_page" {
            for (triple, expected) in [
                ("aarch64-apple-darwin", "PosixVfs"),
                ("x86_64-unknown-linux-gnu", "PosixVfs"),
                ("x86_64-pc-windows-msvc", "Win32Vfs"),
            ] {
                let client = select(&TargetConfig::for_target(triple));
                let drivers: List<_> = client.items.iter()
                    .filter_map(|item| match &item.kind {
                        ItemKind::Mount(mount) => Some(&mount.tree),
                        _ => None,
                    })
                    .flat_map(verum_ast::mount_paths::mount_paths)
                    .filter(|leaf| leaf.alias.is_some_and(|alias| alias.as_str() == "SystemVfs"))
                    .map(|leaf| Text::from(leaf.path.last_segment_name()))
                    .collect();
                assert_eq!(drivers.as_slice(), &[Text::from(expected)], "{triple}");
            }
        }
        let module = select(session.cfg_evaluator().config());
        check_source_module(&mut phase.configured_checker(), &owner, &module, &registry)
            .unwrap_or_else(|errors| panic!("{owner}: {errors:#?}"));
    }

    for (nominal, field) in [
        ("page_cache.CachedFrame", "dirty"),
        ("page_cache.CachedFrame", "pin_count"),
        ("page_cache.PageCache", "frames"),
        ("pager.Pager", "dirty_count"),
        ("pager.PageFrame", "data"),
        ("wal_reader.WalFrameRead", "payload"),
    ] {
        let leaf = nominal.rsplit('.').next().unwrap();
        let source = format!(
            "module application; mount core.database.sqlite.native.l1_pager.{nominal};
             fn mutate(owner: &mut {leaf}) {{ let leak = &mut owner.{field}; }}"
        );
        let module = Parser::new(&source)
            .parse_module()
            .expect("pager visibility probe");
        let errors = check_source_module(
            &mut phase.configured_checker(),
            "application",
            &module,
            &registry,
        )
        .expect_err("external code borrowed private pager state");
        assert!(
            errors
                .iter()
                .any(|d| d.code() == Some("E202") && d.message().contains(field)),
            "{leaf}.{field}: {errors:#?}"
        );
    }
}

#[test]
fn sqlite_backup_handle_reports_progress_and_preserves_field_privacy() {
    let session = crate::Session::new(crate::CompilerOptions::default());
    let (registry, phase) = release_stdlib_graph(&session);
    for owner in [
        "core.database.sqlite.native.backup_api.handle",
        "core.database.sqlite.native.backup_api.outcome",
    ] {
        let module = registry.read().get_by_path(owner).unwrap().ast.clone();
        check_source_module(&mut phase.configured_checker(), owner, &module, &registry)
            .unwrap_or_else(|diagnostics| panic!("{owner}: {diagnostics:#?}"));
    }
    let workspace = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let fixture = workspace.join("vcs/specs/L2-standard/database/sqlite/backup_api/backup_smoke.vr");
    let source = std::fs::read_to_string(fixture).unwrap();
    let module = Parser::new(&source).parse_module().unwrap();
    check_source_module(&mut phase.configured_checker(), "application", &module, &registry)
        .unwrap_or_else(|diagnostics| panic!("backup handle client: {diagnostics:#?}"));
    for field in ["remaining_pages", "total_pages", "finished"] {
        let source = format!(
            "module application; mount core.database.sqlite.native.backup_api.handle.BackupHandle;
             fn forge(handle: &mut BackupHandle) {{ let leak = &mut handle.{field}; }}"
        );
        let module = Parser::new(&source).parse_module().unwrap();
        let errors = check_source_module(
            &mut phase.configured_checker(),
            "application",
            &module,
            &registry,
        )
        .expect_err("client bypassed the backup handle");
        assert!(
            errors
                .iter()
                .any(|error| error.code() == Some("E202") && error.message().contains(field)),
            "{errors:#?}"
        );
    }
}

#[test]
fn sqlite_backup_checks_storage_owners_and_public_copy_operations() {
    let session = crate::Session::new(crate::CompilerOptions::default());
    let (registry, phase) = release_stdlib_graph(&session);
    for owner in [
        "core.database.sqlite.connection",
        "core.database.sqlite.native.l7_api.backup",
        "core.database.sqlite.native.l6_session.connection",
        "core.database.sqlite.native.l6_session.row_store",
        "core.database.sqlite.native.l1_pager.pager",
        "core.database.sqlite.native.l1_pager.db_header",
    ] {
        let module = registry.read().get_by_path(owner).unwrap().ast.clone();
        check_source_module(&mut phase.configured_checker(), owner, &module, &registry)
            .unwrap_or_else(|errors| panic!("{owner}: {errors:#?}"));
    }
    let fixture = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../core-tests/database/sqlite/native/l7_api/online_backup_test.vr");
    let source = std::fs::read_to_string(fixture).unwrap();
    let module = Parser::new(&source).parse_module().unwrap();
    check_source_module(
        &mut phase.configured_checker(),
        "core.database.sqlite.native.l7_api.tests.online_backup",
        &module,
        &registry,
    )
    .unwrap_or_else(|errors| panic!("file backup fixture: {errors:#?}"));
    let client = r#"
        module application;
        mount core.base.result.Result;
        mount core.database.sqlite.native.l7_api.database.{Database, SqliteApiDbError};
        mount core.database.sqlite.native.l7_api.backup.{
            BackupSession, backup_init_into, backup_step, backup_finish, backup_to_path_in_one_go,
        };
        mount core.database.sqlite.native.backup_api.request.from_n_pages;
        mount core.database.sqlite.native.backup_api.outcome.BackupOutcome;

        fn snapshot_to(source: &Database, path: &Text) -> Result<(), SqliteApiDbError> {
            let snapshot = backup_to_path_in_one_go(source, path)?;
            snapshot.close();
            Result.Ok(())
        }

        fn drive(source: &Database, session: &mut BackupSession) -> Int {
            let first = backup_step(session, source, from_n_pages(1));
            if !(first is BackupOutcome.BoOk) { return 0; }
            let remaining = session.remaining();
            let final_step = backup_step(session, source, from_n_pages(-1));
            if (final_step is BackupOutcome.BoDone) { remaining } else { 0 }
        }

        fn open_and_release(source: &Database, dst: Database) -> Int {
            match backup_init_into(source, dst) {
                Result.Ok(session) => {
                    let count = session.page_count();
                    backup_finish(session).close();
                    count
                }
                Result.Err(_) => 0,
            }
        }
    "#;
    let module = Parser::new(client).parse_module().unwrap();
    check_source_module(&mut phase.configured_checker(), "application", &module, &registry)
        .unwrap_or_else(|errors| panic!("backup client: {errors:#?}"));

    let private_session = Parser::new(r#"
        module application;
        mount core.database.sqlite.native.l7_api.backup.BackupSession;
        fn finish_early(session: &mut BackupSession) {
            match session {
                BackupSession.ActiveBackup { progress, .. } => { progress.finish(); }
            }
        }
    "#).parse_module().unwrap();
    let errors = check_source_module(
        &mut phase.configured_checker(), "application", &private_session, &registry,
    ).expect_err("an external client changed the owned backup cursor");
    assert!(errors.iter().any(|d| d.code() == Some("E202") && d.message().contains("progress")),
        "{errors:#?}");
}
