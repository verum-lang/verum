#![cfg(feature = "codegen")]
use verum_ast::cfg::TargetConfig;
use verum_fast_parser::Parser;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
fn codegen(target: &str) -> VbcCodegen {
    VbcCodegen::with_config(
        CodegenConfig::new("fixture").with_target(TargetConfig::for_target(target)),
    )
}
const MAC: &str = "aarch64-apple-darwin";
const WIN: &str = "x86_64-pc-windows-msvc";
const CONDITIONAL: &str = "@cfg(target_os = \"windows\") module fixture.foreign; public fn read()->UnavailablePacket { panic(\"not called\") }";
#[test]
fn inactive_file_header_prevents_signature_and_body_collection() {
    let ast = Parser::new(CONDITIONAL).parse_module().unwrap();
    for target in [MAC, "x86_64-unknown-linux-gnu"] {
        let module = codegen(target).compile_module(&ast).unwrap();
        assert!(!module.functions.iter().any(|f| {
            f.origin_module.and_then(|id| module.get_string(id)) == Some("fixture.foreign")
        }));
    }
}
#[test]
fn owned_interface_obeys_file_header_selection() {
    let ast = Parser::new(CONDITIONAL).parse_module().unwrap();
    codegen(MAC)
        .collect_owned_declaration_interface(&[("fixture", &ast)])
        .unwrap();
    let error = codegen(WIN)
        .collect_owned_declaration_interface(&[("fixture", &ast)])
        .unwrap_err();
    assert!(error.to_string().contains("UnavailablePacket"), "{error}");
}
#[test]
fn inactive_file_cannot_hide_malformed_cfg() {
    let ast = Parser::new(
        "@cfg(target_os = \"windows\") @cfg(42) module fixture.foreign; fn ok()->Int{1}",
    )
    .parse_module()
    .unwrap();
    let error = codegen(MAC).compile_module(&ast).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("invalid @cfg on module declaration"),
        "{error}"
    );
}
#[test]
fn conditional_import_is_not_a_file_header() {
    let provider =
        Parser::new("module garden.devices.common; public type PacketFixture is { n:Int };")
            .parse_module()
            .unwrap();
    let consumer=Parser::new("module garden.devices.socket; @cfg(target_os = \"windows\") mount devices.common.PacketFixture; fn read(x:PacketFixture)->PacketFixture{x}").parse_module().unwrap();
    let error = codegen(MAC)
        .collect_owned_declaration_interface(&[
            ("garden.devices", &provider),
            ("garden.devices", &consumer),
        ])
        .unwrap_err();
    assert!(
        error
            .to_string()
            .contains("unresolved nominal type 'PacketFixture'"),
        "{error}"
    );
    codegen(WIN)
        .collect_owned_declaration_interface(&[
            ("garden.devices", &provider),
            ("garden.devices", &consumer),
        ])
        .unwrap();
}
#[test]
fn inactive_entry_does_not_load_its_dependencies() {
    let root = std::env::temp_dir().join(format!("verum-source-cfg-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    std::fs::write(root.join("mod.vr"), "module fixture;").unwrap();
    std::fs::write(root.join("poisoned.vr"), "this is not valid Verum").unwrap();
    let source = "@cfg(target_os = \"windows\") module fixture.entry; mount poisoned.Bad; public fn run()->Int{7}";
    let entry = root.join("entry.vr");
    std::fs::write(&entry, source).unwrap();
    let ast = Parser::new(source).parse_module().unwrap();
    let result = codegen(MAC).compile_module_with_mounts(
        &ast,
        entry.to_str().unwrap(),
        root.to_str().unwrap(),
    );
    std::fs::remove_dir_all(root).unwrap();
    result.unwrap();
}
#[test]
fn actual_windows_file_is_inactive_on_macos() {
    let core = std::env::var_os("VERUM_TEST_CFG_CORE")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../core"));
    let path = core.join("sys/windows/winsock2.vr");
    let ast = Parser::new(&std::fs::read_to_string(&path).unwrap())
        .parse_module()
        .unwrap();
    let module = codegen(MAC)
        .compile_module_with_mounts(&ast, path.to_str().unwrap(), core.to_str().unwrap())
        .unwrap();
    assert!(
        !module
            .functions
            .iter()
            .any(|f| f.origin_module.and_then(|id| module.get_string(id))
                == Some("core.sys.windows.winsock2"))
    );
}

#[test]
fn actual_windows_oserror_signature_retains_its_declaring_owner() {
    use verum_ast::ItemKind;
    let core = std::env::var_os("VERUM_TEST_CFG_CORE")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../core"));
    let mut provider = Parser::new(&std::fs::read_to_string(core.join("sys/common.vr")).unwrap())
        .parse_module()
        .unwrap();
    provider.items.retain(|item|matches!(&item.kind,ItemKind::Type(d) if ["OSError","FileDesc"].contains(&d.name.name.as_str())) || matches!(item.kind,ItemKind::Module(_)));
    let mut consumer =
        Parser::new(&std::fs::read_to_string(core.join("sys/windows/winsock2.vr")).unwrap())
            .parse_module()
            .unwrap();
    consumer.items.retain(|item| {
        matches!(&item.kind,ItemKind::Function(f) if f.name.name.as_str()=="wsa_error")
            || matches!(item.kind, ItemKind::Module(_) | ItemKind::Mount(_))
    });
    let module = codegen(WIN)
        .collect_owned_declaration_interface(&[
            ("core.sys", &provider),
            ("core.sys.windows", &consumer),
        ])
        .unwrap();
    let wire = verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(&module).unwrap(),
    )
    .unwrap();
    for module in [module, wire] {
        let error = module
            .types
            .iter()
            .find(|ty| {
                module.get_string(ty.name) == Some("OSError")
                    && ty.origin_module.and_then(|id| module.get_string(id))
                        == Some("core.sys.common")
            })
            .unwrap();
        let function = module
            .functions
            .iter()
            .find(|f| {
                module
                    .get_string(f.name)
                    .is_some_and(|name| name.ends_with("wsa_error"))
            })
            .unwrap();
        assert_eq!(
            function.return_type,
            verum_vbc::types::TypeRef::Concrete(error.id)
        );
    }
}
#[test]
fn malformed_module_metadata_is_refused() {
    let mut ast = Parser::new("@cfg(target_os = \"windows\") @cfg(42) module fixture.foreign;")
        .parse_module()
        .unwrap();
    let header = ast.file_header_index().unwrap();
    ast.attributes = ast.items[header].attributes.clone();
    ast.items[header].attributes.clear();
    let error = codegen(MAC)
        .compile_module(&ast)
        .err()
        .expect("malformed metadata cannot be skipped");
    assert!(
        error
            .to_string()
            .contains("invalid @cfg on module declaration"),
        "{error}"
    );
}
#[test]
fn incremental_body_entrypoints_share_file_selection() {
    let ast=Parser::new("@cfg(target_os = \"windows\") module fixture.foreign; public fn unavailable()->MissingCarrier { unavailable_callback() }").parse_module().unwrap();
    for lenient in [false, true] {
        let mut codegen = codegen(MAC);
        codegen.collect_all_declarations(&ast).unwrap();
        if lenient {
            codegen.compile_module_items_lenient(&ast).unwrap();
        } else {
            codegen.compile_module_items(&ast).unwrap();
        }
        let module = codegen.finalize_module().unwrap();
        assert!(!module.functions.iter().any(|f| {
            f.origin_module.and_then(|id| module.get_string(id)) == Some("fixture.foreign")
        }));
    }
}
#[test]
fn protocol_prepass_skips_inactive_files_and_retains_invalid_cfg_error() {
    let ast=Parser::new("@cfg(target_os = \"windows\") module fixture.foreign; public type ContextualProtocolFixture is protocol { fn value()->Int; };").parse_module().unwrap();
    let mut codegen = codegen(MAC);
    codegen.collect_protocol_definitions(&ast);
    assert!(codegen.export_protocols().is_empty());
    let invalid = Parser::new("@cfg(target_os = \"windows\") @cfg(42) module fixture.foreign;")
        .parse_module()
        .unwrap();
    codegen.collect_protocol_definitions(&invalid);
    let error = codegen
        .finalize_module()
        .err()
        .expect("void prepass must retain its failure");
    assert!(
        error
            .to_string()
            .contains("invalid @cfg on module declaration"),
        "{error}"
    );
}

const LINUX: &str = "x86_64-unknown-linux-gnu";

fn mounted_fixture(
    root: &std::path::Path,
    path: &str,
    target: &str,
) -> Result<verum_vbc::VbcModule, verum_vbc::codegen::CodegenError> {
    let entry = root.join(path);
    let source = std::fs::read_to_string(&entry).unwrap();
    let ast = Parser::new(&source).parse_module().unwrap();
    codegen(target).compile_module_with_mounts(
        &ast,
        entry.to_str().unwrap(),
        root.to_str().unwrap(),
    )
}

#[test]
fn inherited_defaults_belong_only_to_selected_backing_directories() {
    use std::fs;
    let scratch = tempfile::tempdir().unwrap();
    let root = scratch.path();
    fs::create_dir_all(root.join("ports/edge")).unwrap();
    fs::write(root.join("mod.vr"), "module fixture; public module ports;").unwrap();
    fs::write(
        root.join("ports/mod.vr"),
        r#"module fixture.ports;
        @cfg(target_os = "linux") public module edge;
        public module query;"#,
    )
    .unwrap();
    fs::write(
        root.join("ports/query.vr"),
        "@no_implicit_prelude module fixture.ports.query; public fn keep()->Int{73}",
    )
    .unwrap();
    fs::write(
        root.join("ports/edge/mod.vr"),
        "module fixture.ports.edge; public module remote;",
    )
    .unwrap();
    let driver = root.join("ports/edge/remote.vr");
    let source = r#"module fixture.ports.edge.remote;
        public type Pollable is protocol {
            fn blocking(&self, value: Int) -> Int;
            fn ready(&self) -> Int { self.blocking(3) }
        };
        public type SelectedDriver is { n:Int };
        implement Pollable for SelectedDriver {
            fn blocking(&self, value: Int) -> Int { self.n + value }
        }"#;
    fs::write(&driver, source).unwrap();
    let contains = |module: &verum_vbc::VbcModule| {
        module.functions.iter().any(|f| {
            module
                .get_string(f.name)
                .is_some_and(|name| name.ends_with("SelectedDriver.ready"))
                && f.has_source_body
        })
    };
    let entry = "ports/query.vr";
    let excluded = mounted_fixture(root, entry, MAC).unwrap();
    assert!(
        excluded
            .find_function_by_name("fixture.ports.query.keep")
            .is_some()
    );
    assert!(!contains(&excluded));
    assert!(contains(&mounted_fixture(root, entry, LINUX).unwrap()));
    // An actually selected default is still checked even if the entry
    // never calls it. Reject the missing dependency without hiding errors.
    fs::write(
        &driver,
        source.replace("self.blocking(3)", "no_such_operation()"),
    )
    .unwrap();
    let err = mounted_fixture(root, entry, LINUX).unwrap_err().to_string();
    assert!(
        err.contains("in inherited default") && err.contains("no_such_operation"),
        "{err}"
    );
    mounted_fixture(root, entry, MAC).unwrap();
}

#[test]
fn inactive_ancestors_precede_named_glob_and_qualified_discovery() {
    use std::fs;
    let scratch = tempfile::tempdir().unwrap();
    let root = scratch.path();
    fs::create_dir_all(root.join("ports/edge")).unwrap();
    fs::write(
        root.join("mod.vr"),
        r#"module fixture;
        @cfg(target_os = "linux") public module ports.edge;"#,
    )
    .unwrap();
    fs::write(
        root.join("ports/mod.vr"),
        "module fixture.ports; public module edge;",
    )
    .unwrap();
    fs::write(
        root.join("ports/edge/mod.vr"),
        "module fixture.ports.edge; public module remote;",
    )
    .unwrap();
    fs::write(
        root.join("ports/edge/remote.vr"),
        "module fixture.ports.edge.remote; type Broken is {",
    )
    .unwrap();
    for clause in [
        "mount fixture.ports.*;",
        "mount fixture.ports.edge.remote.Bad;",
        "mount fixture.ports.edge.remote.*;",
        "type Alias is fixture.ports.edge.remote.Bad;",
    ] {
        let source = format!(
            "@no_implicit_prelude module fixture.entry; {clause} public fn keep()->Int{{73}}"
        );
        fs::write(root.join("entry.vr"), source).unwrap();
        if let Err(err) = mounted_fixture(root, "entry.vr", MAC) {
            // A live reference to an excluded provider may fail to resolve.
            // It must never open that provider merely to produce the error.
            let text = err.to_string();
            assert!(
                !text.contains("parsing mounted file")
                    && (text.contains("Bad") || text.contains("remote")),
                "{text}"
            );
        }
        let error = mounted_fixture(root, "entry.vr", LINUX)
            .unwrap_err()
            .to_string();
        assert!(
            error.contains("parsing mounted file") && error.contains("remote.vr"),
            "{clause}: {error}"
        );
    }
}

#[test]
fn explicit_entry_intersects_parent_cfg_and_validates_later_attributes() {
    use std::fs;
    let scratch = tempfile::tempdir().unwrap();
    let root = scratch.path();
    fs::create_dir_all(root.join("ports")).unwrap();
    let header = root.join("mod.vr");
    fs::write(
        root.join("ports/remote.vr"),
        "@no_implicit_prelude module fixture.ports.remote; public fn keep()->Int{73}",
    )
    .unwrap();
    fs::write(
        &header,
        r#"module fixture;
        @cfg(target_os = "windows") public module ports;
        @cfg(target_os = "linux") public module ports;"#,
    )
    .unwrap();
    for target in [MAC, WIN, LINUX] {
        let module = mounted_fixture(root, "ports/remote.vr", target).unwrap();
        assert_eq!(
            module
                .find_function_by_name("fixture.ports.remote.keep")
                .is_some(),
            target != MAC
        );
    }
    fs::write(
        &header,
        r#"module fixture;
        @cfg(target_os = "windows") @cfg(42) public module ports;"#,
    )
    .unwrap();
    let error = mounted_fixture(root, "ports/remote.vr", MAC)
        .unwrap_err()
        .to_string();
    assert!(
        error.contains("invalid @cfg on module declaration"),
        "{error}"
    );
}

#[test]
fn read_dir_exports_match_the_selected_filesystem_provider() {
    use verum_ast::{Item, ItemKind, PathSegment, cfg::CfgEvaluator, decl::MountTreeKind};

    let fs = Parser::new(include_str!("../../../core/io/fs.vr"))
        .parse_module()
        .unwrap();
    let io = Parser::new(include_str!("../../../core/io/mod.vr"))
        .parse_module()
        .unwrap();
    let prelude = io
        .items
        .iter()
        .find_map(|item| match &item.kind {
            ItemKind::Module(m) if m.name.as_str() == "prelude" && m.visibility.is_public() => {
                m.items.as_ref()
            }
            _ => None,
        })
        .expect("public core.io.prelude");

    for (triple, expected) in [
        (LINUX, 1),
        (MAC, 1),
        (WIN, 1),
        ("x86_64-unknown-freebsd", 0),
    ] {
        let cfg = CfgEvaluator::with_config(TargetConfig::for_target(triple));
        let providers = fs
            .items
            .iter()
            .filter(|item| {
                cfg.should_include_item(item)
                    && matches!(&item.kind, ItemKind::Function(f)
                    if f.name.as_str() == "read_dir" && f.visibility.is_public())
            })
            .count();
        assert_eq!(providers, expected, "{triple} core.io.fs");

        let exports = |items: &[Item], parent: bool| {
            items
                .iter()
                .filter(|item| {
                    let ItemKind::Mount(mount) = &item.kind else {
                        return false;
                    };
                    let MountTreeKind::Path(path) = &mount.tree.kind else {
                        return false;
                    };
                    if !cfg.should_include_item(item)
                        || !mount.visibility.is_public()
                        || mount.alias.is_some()
                        || mount.tree.alias.is_some()
                    {
                        return false;
                    }
                    match path.segments.as_slice() {
                        [
                            PathSegment::Relative,
                            PathSegment::Name(module),
                            PathSegment::Name(name),
                        ] => !parent && module.as_str() == "fs" && name.as_str() == "read_dir",
                        [PathSegment::Super, PathSegment::Name(name)] => {
                            parent && name.as_str() == "read_dir"
                        }
                        _ => false,
                    }
                })
                .count()
        };
        assert_eq!(exports(&io.items, false), providers, "{triple} core.io");
        assert_eq!(
            exports(prelude, true),
            providers,
            "{triple} core.io.prelude"
        );
    }
}
