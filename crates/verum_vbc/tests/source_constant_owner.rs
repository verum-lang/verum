//! T1761: constants belong to their declaring source module, including methods.
#![cfg(feature = "codegen")]
use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::codegen::{ItemFailurePolicy, VbcCodegen};
use verum_vbc::interpreter::Interpreter;

fn check(reverse: bool, entry: &str, expected: i64) {
    check_registered(reverse, entry, expected, false);
}
fn check_registered(reverse: bool, entry: &str, expected: i64, repeated: bool) {
    let first = Parser::new(
        r#"
module first;
const TABLE: [Int; 2] = [11, 13];
fn read() -> Int { TABLE[0] }
"#,
    )
    .parse_module()
    .expect("first grammar");
    let second = Parser::new(
        r#"
module second;
const TABLE: [Int; 2] = [17, 19];
type Reader is {};
implement Reader { fn read(&self) -> Int { TABLE[1] } }
fn read() -> Int { TABLE[0] }
fn method() -> Int { let reader = Reader {}; reader.read() }
"#,
    )
    .parse_module()
    .expect("second grammar");
    let modules = if reverse {
        [&second, &first]
    } else {
        [&first, &second]
    };
    let mut codegen = VbcCodegen::new();
    codegen.register_builtin_variants();
    if repeated {
        codegen
            .collect_unit_declarations(&[&second])
            .expect("dependency declarations");
    }
    codegen
        .collect_unit_declarations(&modules)
        .expect("declarations");
    codegen
        .compile_unit_items(&modules, ItemFailurePolicy::Strict)
        .expect("source bodies");
    let module = codegen.finalize_module().expect("source VBC");
    let wire = verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(&module).expect("serialize"),
    )
    .expect("decode");
    for (route, module) in [("source", module), ("wire", wire)] {
        let id = module.find_function_by_name(entry).expect("source entry");
        let mut interpreter = Interpreter::new(Arc::new(module));
        let actual = interpreter.execute_function(id).expect("execute").as_i64();
        assert_eq!(actual, expected, "{route} {entry}, reversed={reverse}");
    }
}
#[test]
fn first_constant_is_not_shadowed_by_later_module() {
    check(false, "first.read", 11);
}
#[test]
fn later_constant_keeps_its_declaring_module() {
    check(false, "second.read", 17);
}
#[test]
fn method_reads_its_declaring_module_constant() {
    check(false, "second.method", 19);
}
#[test]
fn first_constant_survives_reversed_declaration_order() {
    check(true, "first.read", 11);
}
#[test]
fn later_constant_survives_reversed_declaration_order() {
    check(true, "second.read", 17);
}
#[test]
fn method_constant_survives_reversed_declaration_order() {
    check(true, "second.method", 19);
}

#[test]
fn repeated_source_declaration_keeps_constant_body_identity() {
    check_registered(false, "second.read", 17, true);
}
#[test]
fn repeated_method_declaration_keeps_constant_body_identity() {
    check_registered(false, "second.method", 19, true);
}

#[test]
fn mounted_associated_constants_keep_their_value_and_declared_type() {
    use verum_ast::FileId;
    use verum_fast_parser::FastParser;

    let parser = FastParser::new();
    let provider = |owner: &str, value, id| parser.parse_module_str(&format!(r#"
        module {owner};
        public type Descriptor is (Int);
        implement Descriptor {{
            public const DEFAULT: Descriptor = Descriptor({value});
            public fn number(&self) -> Int {{ self.0 }}
        }}
    "#), FileId::new(id)).unwrap();
    let left = provider("left", 37, 1);
    let right = provider("right", 11, 2);
    let user = parser.parse_module_str(r#"
        module consumer;
        mount left.Descriptor as Device;
        mount right.Descriptor as Channel;
        type Reading is { DEFAULT: Int };
        fn read(value: Device) -> Int { value.0 }
        fn check() -> Int {
            let device = Device.DEFAULT;
            let sample = Reading { DEFAULT: 5 };
            read(device) + Device.DEFAULT.number() + Channel.DEFAULT.number() + sample.DEFAULT
        }
    "#, FileId::new(3)).unwrap();
    for modules in [[&left, &right, &user], [&right, &user, &left]] {
        let mut codegen = VbcCodegen::new();
        codegen.collect_unit_declarations(&modules).unwrap();
        codegen.resolve_pending_imports();
        codegen.compile_unit_items(&modules, ItemFailurePolicy::Strict).unwrap();
        let module = codegen.finalize_module().unwrap();
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        for image in [module, wire] {
            let entry = image.find_function_by_name("consumer.check").unwrap();
            let mut vm = Interpreter::try_new_validated(Arc::new(image)).unwrap();
            vm.run_global_ctors().unwrap();
            assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(90));
        }
    }
}

#[test]
fn folded_associated_constants_keep_signed_and_unsigned_pointer_width_declarations() {
    use verum_vbc::{TypeId, TypeRef, copy_plan};

    let source = Parser::new(r#"
        module limits;
        type Bounds is {};
        implement Bounds {
            public const LOW: ISize = -9223372036854775808;
            public const COUNT: USize = 9;
        }
        fn check(low: ISize, count: USize) -> Int {
            if low < 0 { count as Int } else { 0 }
        }
        fn probe() -> Int { check(Bounds.LOW, Bounds.COUNT) }
    "#).parse_module().unwrap();
    let mut codegen = VbcCodegen::new();
    codegen.collect_unit_declarations(&[&source]).unwrap();
    codegen.compile_unit_items(&[&source], ItemFailurePolicy::Strict).unwrap();
    let module = codegen.finalize_module().unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for image in [module, wire] {
        for (name, scalar) in [
            ("limits.Bounds.LOW", TypeId::INT),
            ("limits.Bounds.COUNT", TypeId::U64),
        ] {
            let id = image.find_function_by_name(name).unwrap();
            let constant = image.get_function(id).unwrap();
            assert_eq!(constant.return_type, TypeRef::Concrete(TypeId::PTR));
            assert_eq!(constant.semantic_return, Some(TypeRef::Concrete(scalar)));
            assert!(copy_plan::build(&image, &constant.return_type).is_err());
        }
        let entry = image.find_function_by_name("limits.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(Arc::new(image)).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(9));
    }
}

#[test]
fn a_shadowed_type_alias_cannot_supply_a_missing_borrowed_field() {
    use verum_ast::FileId;
    use verum_fast_parser::FastParser;
    use verum_vbc::codegen::CodegenErrorKind;

    let parser = FastParser::new();
    let provider = parser
        .parse_module_str(
            r#"
            module provider;
            public type Descriptor is (Int);
            implement Descriptor { public const DEFAULT: Int = 37; }
            "#,
            FileId::new(1),
        )
        .unwrap();
    let user = parser
        .parse_module_str(
            r#"
            module consumer;
            mount provider.Descriptor as Device;
            type Reading is { actual: Int };
            type Other is { DEFAULT: Int };
            fn probe(Device: Reading) -> Int {
                let borrowed = &Device.DEFAULT;
                *borrowed
            }
            "#,
            FileId::new(2),
        )
        .unwrap();
    let modules = [&provider, &user];
    let mut codegen = VbcCodegen::new();
    codegen.collect_unit_declarations(&modules).unwrap();
    codegen.resolve_pending_imports();
    let error = codegen
        .compile_unit_items(&modules, ItemFailurePolicy::Strict)
        .expect_err("the parameter shadows the mounted owner");
    assert!(
        matches!(error.kind, CodegenErrorKind::TypeInference(ref detail)
            if detail.contains("DEFAULT") && detail.contains("no declared read projection")),
        "{error:?}"
    );
}

#[test]
fn archived_socket_classifier_uses_its_target_errno_table() {
    use verum_ast::{ItemKind, cfg::TargetConfig};
    let source = include_str!("../../../core/io/protocols.vr");
    let mut ast = Parser::new(source).parse_module().unwrap();
    ast.items.retain(|item| match &item.kind {
        ItemKind::Type(decl) => decl.name.name == "IoErrorKind",
        ItemKind::Function(decl) => decl.name.name == "io_error_kind_from_os_code",
        _ => false,
    });
    for (target, expected) in [
        (TargetConfig::linux_x86_64(), 1), (TargetConfig::macos_aarch64(), 10),
        (TargetConfig::windows_x86_64(), 100),
    ] {
        let mut unit = ast.clone();
        let probe = Parser::new("fn classify(n:Int)->Int { match io_error_kind_from_os_code(n) { IoErrorKind.WouldBlock => 1, _ => 0 } }
            fn probe()->Int { classify(11) + 10*classify(35) + 100*classify(10035) }").parse_module().unwrap();
        unit.items.extend(probe.items);
        let mut codegen = VbcCodegen::with_config(verum_vbc::codegen::CodegenConfig::new("core.io.protocols").with_target(target));
        let module = codegen.compile_module(&unit).unwrap();
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let module = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
        let entry = module.functions.iter().find(|f| module.get_string(f.name).is_some_and(|n| n == "probe" || n.ends_with(".probe"))).unwrap().id;
        assert_eq!(Interpreter::new(Arc::new(module)).execute_function(entry).unwrap().as_i64(), expected);
    }
}

const SYSCALL_CONSTANTS: &[(&str, i64)] = &[
    ("TCGETS", 0x5401), ("TCSETS", 0x5402), ("TCSETSW", 0x5403), ("TCSETSF", 0x5404),
    ("TIOCGWINSZ", 0x5413), ("TIOCSWINSZ", 0x5414),
    ("F_GETFL", 3), ("F_SETFL", 4), ("O_NONBLOCK", 0o4000),
];

fn directory_open_image(
    target: &str,
    omit_linux_directory: bool,
    foreign_first: bool,
) -> Result<verum_vbc::VbcModule, verum_vbc::codegen::CodegenError> {
    use verum_ast::{
        ExprKind, FileId, FunctionBody, ItemKind, cfg::TargetConfig, decl::MountTreeKind,
    };
    use verum_fast_parser::FastParser;
    use verum_vbc::codegen::CodegenConfig;

    let parser = FastParser::new();
    let constants = |source: &str, index: u32, omit: bool| {
        let mut unit = parser.parse_module_str(source, FileId::new(index)).unwrap();
        unit.items.retain(|item| match &item.kind {
            ItemKind::Module(_) => true,
            ItemKind::Const(c) => {
                matches!(c.name.as_str(), "O_RDONLY" | "O_NONBLOCK")
                    || (!omit && c.name.as_str() == "O_DIRECTORY")
            }
            _ => false,
        });
        unit
    };
    let linux = constants(
        include_str!("../../../core/sys/linux/syscall.vr"),
        1,
        omit_linux_directory,
    );
    let darwin = constants(
        include_str!("../../../core/sys/darwin/libsystem.vr"),
        2,
        false,
    );
    let mut fs = parser
        .parse_module_str(include_str!("../../../core/io/fs.vr"), FileId::new(3))
        .unwrap();

    // Execute the exact flags operand of read_dir's open call. No VM file
    // operation or host open flags participate in this cross-target check.
    let flags = fs
        .items
        .iter()
        .find_map(|item| {
            let ItemKind::Function(function) = &item.kind else {
                return None;
            };
            if function.name.as_str() != "read_dir" {
                return None;
            }
            let FunctionBody::Block(block) = function.body.as_ref()? else {
                return None;
            };
            let ExprKind::Match { expr, .. } = &block.expr.as_ref()?.kind else {
                return None;
            };
            let ExprKind::Call { func, args, .. } = &expr.kind else {
                return None;
            };
            if !matches!(&func.kind, ExprKind::Path(path) if path.last_segment_name() == "sys_open")
            {
                return None;
            }
            args.get(1).cloned()
        })
        .expect("read_dir must pass flags to sys_open");
    fs.items.retain_mut(|item| match &mut item.kind {
        ItemKind::Module(_) => true,
        ItemKind::Mount(import) => {
            let MountTreeKind::Nested { trees, .. } = &mut import.tree.kind else {
                return false;
            };
            trees.retain(|leaf| {
                matches!(&leaf.kind, MountTreeKind::Path(path)
                if matches!(path.last_segment_name(), "O_RDONLY" | "O_DIRECTORY"))
            });
            !trees.is_empty()
        }
        _ => false,
    });
    let mut probe = parser
        .parse_module_str(
            "fn directory_open_flags() -> Int { O_RDONLY }",
            FileId::new(4),
        )
        .unwrap();
    let ItemKind::Function(function) = &mut probe.items[0].kind else {
        unreachable!()
    };
    function.body = Some(FunctionBody::Expr(flags));
    fs.items.extend(probe.items);
    let files = if foreign_first {
        [&darwin, &linux, &fs]
    } else {
        [&linux, &fs, &darwin]
    };
    let config = CodegenConfig::new("core")
        .with_target(TargetConfig::for_target(target))
        .with_validation();
    let mut cg = VbcCodegen::with_config(config);
    cg.collect_unit_declarations(&files)?;
    cg.compile_unit_items(&files, ItemFailurePolicy::Strict)?;
    cg.finalize_module()
}

#[test]
fn linux_openat_flags_follow_the_target_uapi_and_declaring_module() {
    for (target, expected) in [
        ("x86_64-unknown-linux-gnu", 0x10000),
        ("aarch64-unknown-linux-gnu", 0x4000),
    ] {
        for foreign_first in [true, false] {
            let module = directory_open_image(target, false, foreign_first).unwrap();
            let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
            for image in [
                module,
                verum_vbc::deserialize::deserialize_module(&bytes).unwrap(),
            ] {
                verum_vbc::validate::validate_module(&image).unwrap();
                let entry = image
                    .find_function_by_name("core.io.fs.directory_open_flags")
                    .unwrap();
                let flags = Interpreter::new(Arc::new(image.clone()))
                    .execute_function(entry)
                    .unwrap();
                assert_eq!(flags.try_as_i64(), Some(expected), "{target}");
                check_syscall_constants(
                    image,
                    "core.sys.linux.syscall",
                    &[
                        ("O_RDONLY", 0),
                        ("O_NONBLOCK", 0x800),
                        ("O_DIRECTORY", expected),
                    ],
                );
            }
        }
    }
}

#[test]
fn a_darwin_constant_cannot_supply_linux_directory_flags() {
    use verum_vbc::codegen::CodegenErrorKind;
    for (target, omit) in [
        ("x86_64-unknown-linux-gnu", true),
        ("aarch64-unknown-linux-gnu", true),
        ("riscv64-unknown-linux-gnu", false),
    ] {
        let err = directory_open_image(target, omit, true)
            .err()
            .expect("a missing Linux declaration must block the mounted read");
        assert!(
            matches!(&err.kind, CodegenErrorKind::InvalidSourceMount(details)
            if details.iter().any(|message| message.contains("core.sys.linux.syscall.O_DIRECTORY"))),
            "{target}: {err}"
        );
    }
}

#[test]
fn linux_directory_flag_has_no_definition_for_other_systems() {
    use verum_ast::{
        ItemKind,
        cfg::{CfgEvaluator, TargetConfig},
    };
    let source = Parser::new(include_str!("../../../core/sys/linux/syscall.vr"))
        .parse_module()
        .unwrap();
    for target in [
        TargetConfig::macos_aarch64(),
        TargetConfig::windows_x86_64(),
    ] {
        let active = CfgEvaluator::with_config(target);
        assert!(!source.items.iter().any(|item| matches!(&item.kind,
            ItemKind::Const(decl) if decl.name.as_str() == "O_DIRECTORY")
            && active.should_include_item(item)));
    }
}

#[test]
fn syscall_constants_remain_distinct_when_compiled_from_their_declarations() {
    let mut ast = Parser::new(include_str!("../../../core/sys/linux/syscall.vr")).parse_module().unwrap();
    ast.items.retain(|item| match &item.kind {
        verum_ast::ItemKind::Module(_) => true,
        verum_ast::ItemKind::Const(decl) => SYSCALL_CONSTANTS.iter().any(|&(name, _)| name == decl.name.name.as_str()),
        _ => false,
    });
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    check_syscall_constants(
        verum_vbc::deserialize::deserialize_module(&bytes).unwrap(),
        "core.sys.linux.syscall",
        SYSCALL_CONSTANTS,
    );
}

#[test]
#[ignore = "requires the freshly built VERUM_TEST_FROZEN_STDLIB archive"]
fn published_syscall_constants_execute_from_distinct_declared_accessors() {
    let path = std::path::PathBuf::from(
        std::env::var_os("VERUM_TEST_FROZEN_STDLIB").expect("fresh stdlib archive path"),
    );
    let receipt = std::fs::read_to_string(path.with_added_extension("receipt")).unwrap();
    let bytes = std::fs::read(path).unwrap();
    let archive = verum_vbc::archive::read_archive(std::io::Cursor::new(&bytes)).unwrap();
    let owner = published_owner(&receipt, blake3::hash(&bytes), &archive.module_names_ordered())
        .expect("archive, receipt and declared platform must agree");
    let module = archive.load_module(owner.section).unwrap();
    check_syscall_constants(module, owner.path, owner.constants);
}

struct ConstantOwner {
    section: &'static str,
    path: &'static str,
    constants: &'static [(&'static str, i64)],
}

const LINUX: ConstantOwner = ConstantOwner {
    section: "core.sys.linux",
    path: "core.sys.linux.syscall",
    constants: SYSCALL_CONSTANTS,
};

const DARWIN: ConstantOwner = ConstantOwner {
    section: "core.sys.darwin",
    path: "core.sys.darwin.libsystem",
    constants: &[
        ("O_RDONLY", 0),
        ("O_WRONLY", 1),
        ("O_RDWR", 2),
        ("O_NONBLOCK", 4),
        ("O_APPEND", 8),
        ("O_CREAT", 0x0200),
        ("O_TRUNC", 0x0400),
        ("O_EXCL", 0x0800),
        ("O_CLOEXEC", 0x1000000),
    ],
};

// A missing target section must fail even when another platform's
// constants happen to be available. Cross-compiled archives are valid.
fn published_owner(
    receipt: &str,
    digest: blake3::Hash,
    sections: &[&str],
) -> Result<ConstantOwner, &'static str> {
    use verum_ast::cfg::TargetConfig;

    let mut targets = receipt.lines().filter_map(|line| line.strip_prefix("target="));
    let target = targets.next().ok_or("missing target")?;
    let mut archives = receipt.lines().filter_map(|line| line.strip_prefix("archive="));
    if receipt.lines().next() != Some("verum-stdlib-bake-v2")
        || targets.next().is_some()
        || archives.next() != Some(digest.to_hex().as_str())
        || archives.next().is_some()
    {
        return Err("ambiguous or mismatched archive receipt");
    }
    TargetConfig::check_source_target(target)?;
    let (owner, other) = match TargetConfig::for_target(target).target_os.as_str() {
        "linux" => (LINUX, DARWIN),
        "macos" => (DARWIN, LINUX),
        _ => return Err("no syscall constant fixture for this target"),
    };
    if sections.iter().filter(|&&name| name == owner.section).count() != 1
        || sections.contains(&other.section)
    {
        return Err("unexpected platform section");
    }
    Ok(owner)
}

#[test]
fn published_constants_require_the_unique_section_of_the_attested_target() {
    let digest = blake3::hash(b"test archive");
    for (target, selected, other) in [
        ("x86_64-unknown-linux-gnu", LINUX, DARWIN),
        ("aarch64-apple-darwin", DARWIN, LINUX),
    ] {
        let receipt = format!("verum-stdlib-bake-v2\ntarget={target}\narchive={digest}\n");
        let sections = [selected.section];
        assert_eq!(published_owner(&receipt, digest, &sections).unwrap().path, selected.path);
        for invalid in [&[][..], &[other.section], &[selected.section, other.section], &[selected.section; 2]] {
            assert!(published_owner(&receipt, digest, invalid).is_err());
        }
        let duplicate = format!("{receipt}target={target}\n");
        assert!(published_owner(&duplicate, digest, &sections).is_err());
        assert!(published_owner(&receipt, blake3::hash(b"other"), &sections).is_err());
    }
}

fn check_syscall_constants(
    module: verum_vbc::module::VbcModule,
    owner: &str,
    constants: &[(&str, i64)],
) {
    let module = Arc::new(module);
    let mut interpreter = Interpreter::new(module.clone());
    let mut ids = verum_common::Set::new();
    for &(name, expected) in constants {
        let qualified = format!("{owner}.{name}");
        let mut matches = module.functions.iter().filter(|f| module.get_string(f.name) == Some(&qualified));
        let accessor = matches.next().unwrap_or_else(|| panic!("missing {qualified}"));
        assert!(matches.next().is_none(), "multiple {qualified} accessors");
        assert!(accessor.is_const && ids.insert(accessor.id), "invalid {qualified} slot");
        let entry = module.find_function_by_name(&qualified).unwrap();
        assert_eq!(entry, accessor.id, "{qualified}");
        let value = interpreter.execute_function(entry).unwrap();
        assert!(value.is_int(), "{qualified}: {value:?} at {entry:?} (descriptor {:?})", accessor.id);
        assert_eq!(value.as_i64(), expected, "{qualified}");
    }
}

#[test]
fn short_syscalls_initialize_unused_words_and_vm_rejects_noninteger_arguments() {
    use verum_vbc::{Instruction, interpreter::InterpreterError};

    let source = r#"module raw_contract;
        fn one(n: Int, arg: Int) -> Int { @intrinsic("syscall1", n, arg) }
        fn bad() -> Int { @intrinsic("syscall1", -1, false) }"#;
    let ast = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
    let decoded = verum_vbc::deserialize::deserialize_module(&wire).unwrap();
    for module in [module, decoded] {
        let entry = module.find_function_by_name("raw_contract.one").unwrap();
        let body = &module.functions[entry.0 as usize];
        let start = body.bytecode_offset as usize;
        let mut pc = start;
        let mut zero = None;
        let mut words = None;
        while pc < start + body.bytecode_length as usize {
            match verum_vbc::bytecode::decode_instruction(&module.bytecode, &mut pc).unwrap() {
                Instruction::LoadI { dst, value: 0 } => zero = Some(dst),
                Instruction::SyscallLinux { num, a1, a2, a3, a4, a5, a6, .. } => {
                    assert_ne!(Some(num), zero);
                    assert_ne!(Some(a1), zero);
                    words = Some([a2, a3, a4, a5, a6]);
                }
                _ => {}
            }
        }
        assert_eq!(words.unwrap(), [zero.expect("initialized padding"); 5]);
        let bad = module.find_function_by_name("raw_contract.bad").unwrap();
        let mut vm = Interpreter::new(Arc::new(module));
        assert!(matches!(vm.execute_function(bad),
            Err(InterpreterError::TypeMismatch { operation: "raw syscall word", .. })));
    }
}

#[cfg(target_os = "linux")]
#[test]
fn raw_syscall_results_preserve_success_and_distinct_kernel_errors() {
    let source = format!(
        r#"module raw_contract;
           fn pid() -> Int {{ @intrinsic("syscall0", {}) }}
           fn bad_fd() -> Int {{ @intrinsic("syscall1", {}, -1) }}
           fn unknown() -> Int {{ @intrinsic("syscall0", -1) }}"#,
        libc::SYS_getpid, libc::SYS_close
    );
    let ast = Parser::new(&source).parse_module().unwrap();
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
    let decoded = verum_vbc::deserialize::deserialize_module(&wire).unwrap();
    for module in [module, decoded] {
        let module = Arc::new(module);
        let mut vm = Interpreter::new(module.clone());
        for (name, expected) in [
            ("pid", i64::from(std::process::id())),
            ("bad_fd", -i64::from(libc::EBADF)),
            ("unknown", -i64::from(libc::ENOSYS)),
        ] {
            let id = module.find_function_by_name(&format!("raw_contract.{name}")).unwrap();
            assert_eq!(
                vm.execute_function(id).unwrap().try_as_i64(),
                Some(expected),
                "{name}"
            );
        }
    }
}

fn compile_constant_import(
    declaration: &str,
    consumer: &str,
    target: &str,
) -> Result<verum_vbc::VbcModule, verum_vbc::codegen::CodegenError> {
    use std::fs;
    use verum_ast::cfg::TargetConfig;
    use verum_vbc::codegen::CodegenConfig;
    let scratch = tempfile::tempdir().unwrap();
    let root = scratch.path().join("core");
    fs::create_dir_all(root.join("prelude")).unwrap();
    fs::write(
        root.join("mod.vr"),
        "module core; public module owner; public module other; public module client;",
    )
    .unwrap();
    fs::write(root.join("prelude/mod.vr"), "module core.prelude;").unwrap();
    fs::write(
        root.join("owner.vr"),
        "module core.owner; public const TAG: Int = 31; public fn anchor() -> Int { 1 }",
    )
    .unwrap();
    fs::write(
        root.join("other.vr"),
        format!("module core.other; public const UNUSED: Int = 0; {declaration}"),
    )
    .unwrap();
    let source = format!(
        "module core.client; mount core.owner.anchor; mount core.other.TAG as chosen; public fn probe() -> Int {{ {consumer} }}"
    );
    let path = root.join("client.vr");
    fs::write(&path, &source).unwrap();
    let config = CodegenConfig::new("core.client")
        .with_target(TargetConfig::for_target(target))
        .with_validation();
    VbcCodegen::with_config(config).compile_module_with_mounts(
        &Parser::new(&source).parse_module().unwrap(),
        path.to_str().unwrap(),
        root.to_str().unwrap(),
    )
}

#[test]
fn a_constant_in_another_owner_cannot_rescue_an_unused_import() {
    use verum_vbc::codegen::CodegenErrorKind;
    for declaration in [
        "",
        "const TAG: Int = 73;",
        r#"@cfg(target_os = "linux") public const TAG: Int = 73;"#,
    ] {
        for body in ["anchor()", "chosen"] {
            let err = compile_constant_import(declaration, body, "x86_64-pc-windows-msvc")
                .err()
                .expect("only the selected owner may supply a constant");
            assert!(
                matches!(&err.kind, CodegenErrorKind::InvalidSourceMount(errors)
                if errors.iter().any(|detail| detail.contains("core.other.TAG"))),
                "{declaration} {body}: {err}"
            );
        }
    }
}

#[test]
fn an_active_constant_uses_its_selected_owner_despite_a_bare_collision() {
    for (target, declaration) in [
        ("x86_64-pc-windows-msvc", "public const TAG: Int = 73;"),
        (
            "x86_64-unknown-linux-gnu",
            r#"@cfg(target_os = "linux") public const TAG: Int = 73;"#,
        ),
    ] {
        let module = compile_constant_import(declaration, "chosen", target).unwrap();
        let wire = verum_vbc::deserialize::deserialize_module(
            &verum_vbc::serialize::serialize_module(&module).unwrap(),
        )
        .unwrap();
        for module in [module, wire] {
            verum_vbc::validate::validate_module(&module).unwrap();
            let entry = module.find_function_by_name("core.client.probe").unwrap();
            let value = Interpreter::new(module.into())
                .execute_function(entry)
                .unwrap();
            assert_eq!(value.try_as_i64(), Some(73), "{target}");
        }
    }
}
