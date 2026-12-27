//! Exercise the persisted interpreter path, including recovery before execution.
#[path = "../../verum_vbc/tests/support/wire_version.rs"]
mod wire_version;
use std::process::Command;
use verum_cli::script::cache::ScriptCache;
use verum_vbc::{
    FunctionDescriptor, Instruction, Reg, VbcModule,
    bytecode::encode_instructions,
    deserialize::deserialize_module_validated,
    interpreter::InterpreterImage,
    format::CUBICAL_GLUE_VERSION,
    instruction::CubicalSubOpcode,
    serialize::serialize_module,
    types::{TypeId, TypeRef},
};

// Both policies can compile this source. A hit under the opposite policy
// would skip its safety gate. Two spellings of the same effective restriction
// must share a key, while each distinct policy must get its own warm hit.
#[test]
fn interpreter_cache_separates_effective_language_features() {
    let root = tempfile::tempdir().unwrap();
    let home = root.path().join("home");
    std::fs::create_dir(&home).unwrap();
    std::fs::write(
        root.path().join("feature.vr"),
        "fn main() { print(\"hello\"); }\n",
    )
    .unwrap();
    let run = |flags: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_verum"))
            .args(["run", "--interp"])
            .args(flags)
            .arg("feature.vr")
            .current_dir(root.path())
            .env("HOME", &home)
            .env("USERPROFILE", &home)
            .env("XDG_CACHE_HOME", home.join(".cache"))
            .env("NO_COLOR", "1")
            .output()
            .unwrap()
    };
    let check = |flags: &[&str], hit: bool| {
        let output = run(flags);
        assert!(output.status.success(), "{flags:?}: {output:?}");
        assert_eq!(std::str::from_utf8(&output.stdout).unwrap().trim(), "hello");
        let stderr = std::str::from_utf8(&output.stderr).unwrap();
        assert_eq!(stderr.contains("(cached VBC)"), hit, "{flags:?}: {output:?}");
        assert_eq!(stderr.contains("(interpreter)"), !hit, "{flags:?}: {output:?}");
    };
    let permissive = ["-Z", "safety.unsafe_allowed=true"];
    let strict = ["-Z", "safety.unsafe_allowed=false"];
    check(&permissive, false);
    check(&permissive, true);
    check(&strict, false);
    check(&["--no-unsafe"], true);
    check(&permissive, true);
    check(&strict, true);

    // The same rejected declaration must still be rejected after another
    // invocation compiled it successfully with a more permissive policy.
    std::fs::write(
        root.path().join("feature.vr"),
        "unsafe fn gated() {} fn main() { print(\"hello\"); }\n",
    )
    .unwrap();
    let rejected = || {
        let output = run(&strict);
        let stderr = std::str::from_utf8(&output.stderr).unwrap();
        assert!(!output.status.success(), "{output:?}");
        assert!(output.stdout.is_empty(), "{output:?}");
        assert!(stderr.contains("safety gate rejected source"), "{output:?}");
        assert!(stderr.contains("unsafe fn gated"), "{output:?}");
        assert!(!stderr.contains("(cached VBC)"), "{output:?}");
    };
    rejected();
    check(&permissive, false);
    rejected();
}

// Test the instruction floor on an assembled module, then feed a retired
// header to the persisted cache. Both paths must reject before execution.
fn previous_revision_with_new_operation() -> verum_common::List<u8> {
    let mut module = VbcModule::new("graph".into());
    encode_instructions(
        &[
            Instruction::LoadI {
                dst: Reg(0),
                value: 0,
            },
            Instruction::LoadI {
                dst: Reg(1),
                value: 19,
            },
            Instruction::CubicalExtended {
                sub_op: CubicalSubOpcode::GlueEmpty.to_byte(),
                dst: Reg(2),
                args: [Reg(0), Reg(1)].into_iter().collect(),
            },
            Instruction::Ret { value: Reg(1) },
        ],
        &mut module.bytecode,
    );
    let mut main = FunctionDescriptor::new(module.intern_string("main"));
    main.register_count = 3;
    main.bytecode_length = module.bytecode.len() as u32;
    main.return_type = TypeRef::Concrete(TypeId::I64);
    module.add_function(main);
    let mut bytes = serialize_module(&module).unwrap();
    deserialize_module_validated(&bytes).unwrap();
    let floor = CUBICAL_GLUE_VERSION - 1;
    let error = wire_version::probe_floor(&bytes, floor).unwrap_err();
    assert!(error.to_string().contains("VBC 2.151"), "{error}");
    bytes[6..8].copy_from_slice(&floor.to_le_bytes());
    wire_version::assert_retired(&bytes);
    bytes.into()
}

#[test]
fn invalid_cache_recompiles_but_a_failure_after_start_does_not_replay() {
    let root = tempfile::tempdir().unwrap();
    let home = root.path().join("home");
    let cache = ScriptCache::at(home.join(".verum/script-cache")).unwrap();
    std::fs::write(
        root.path().join("once.vr"),
        r#"mount core.base.env.args_count;
           context Storage { fn read(index: Int) -> Int; }
           type Cache is { base: Int };
           implement Cache {
               fn read(&self, index: Int) -> Int { self.base + index }
           }
           type Offset is { value: Int };
           implement Offset {
               fn add(&self, x: Int) -> Int { self.value + x }
           }
           fn lookup() -> Int using [Storage] { Storage.read(3) }
           fn main() {
               provide Storage = Cache { base: 40 };
               let offset = Offset { value: 2 };
               assert_eq(offset.add(lookup()), 45);
               print("entered-once");
               if args_count() > 1 { panic("deliberate runtime failure"); }
           }"#,
    )
    .unwrap();
    let run = |fail: bool, hit: bool| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_verum"));
        command
            .args(["run", "--tier", "interpret", "once.vr"])
            .current_dir(root.path())
            .env("HOME", &home)
            .env("XDG_CACHE_HOME", home.join(".cache"));
        if fail {
            command.args(["--", "fail"]);
        }
        let output = command.output().unwrap();
        let stderr = std::str::from_utf8(&output.stderr).unwrap();
        assert_eq!(output.status.success(), !fail, "{output:?}");
        assert_eq!(
            std::str::from_utf8(&output.stdout).unwrap().trim(),
            "entered-once",
            "{output:?}"
        );
        assert_eq!(stderr.contains("(cached VBC)"), hit, "{output:?}");
        if fail {
            assert!(stderr.contains("deliberate runtime failure"), "{output:?}");
        }
        stderr.contains("cached VBC validation failed")
    };
    assert!(!run(false, false));
    let entries = cache.list().unwrap();
    assert_eq!(entries.len(), 1);
    let (key, meta) = &entries[0];
    let mut damaged = cache.lookup(*key).unwrap().unwrap().vbc;
    // Both methods execute on a hit. Only the structural provider still
    // needs its source implementation as an ownership witness.
    let admitted = InterpreterImage::decode_cache(&damaged).expect("fresh cache entry must be reusable");
    let image = admitted.module();
    for (name, retained) in [("Offset", false), ("Cache", true)] {
        let descriptor = image
            .types
            .iter()
            .find(|ty| image.get_string(ty.name) == Some(name))
            .unwrap_or_else(|| panic!("missing linked type {name}"));
        assert_eq!(
            !descriptor.source_inherent_implementations.is_empty(),
            retained,
            "{name}"
        );
    }
    // The content hash follows the first 72 bytes of the fixed header.
    damaged[72] ^= 1;
    assert!(matches!(
        InterpreterImage::decode_cache(&damaged),
        Err(verum_vbc::VbcError::ContentHashMismatch { .. })
    ));
    let old = previous_revision_with_new_operation();
    for invalid in [damaged.as_slice(), old.as_slice()] {
        cache
            .store(
                *key,
                invalid,
                meta.source_path.clone(),
                meta.source_len,
                meta.compiler_version.clone(),
                meta.deps.clone(),
            )
            .unwrap();
        assert!(
            run(false, false),
            "invalid entry must be diagnosed before execution"
        );
        let repaired = cache.lookup(*key).unwrap().unwrap();
        InterpreterImage::decode_cache(&repaired.vbc)
            .expect("ordinary compilation must repair the entry");
    }
    assert!(!run(true, true));
    assert!(!run(false, true));
}

#[cfg(unix)]
#[test]
fn standalone_compile_and_vbc_hit_skip_unrequested_git_metadata() {
    use std::os::unix::fs::PermissionsExt;
    let root = tempfile::tempdir().unwrap();
    let root = root.path();
    let git = root.join("git");
    std::fs::write(&git, "#!/bin/sh\necho called >> \"$HOME/probe\"\nexit 1\n").unwrap();
    std::fs::set_permissions(&git, std::fs::Permissions::from_mode(0o755)).unwrap();
    std::fs::write(root.join("standalone.vr"), "fn main() { print(42); }\n").unwrap();
    let command = |program: &str| {
        let mut cmd = Command::new(program);
        cmd.current_dir(root)
            .env("PATH", root)
            .env("HOME", root)
            .env("NO_COLOR", "1");
        cmd
    };
    // Exercise the probe through the same PATH. Neither execution route
    // should need a repository query to compile or run this script.
    let probe = root.join("probe");
    let control = command("git").args(["rev-parse", "HEAD"]).output().unwrap();
    assert_eq!(control.status.code(), Some(1));
    assert_eq!(std::fs::read(&probe).unwrap(), b"called\n");
    std::fs::remove_file(&probe).unwrap();
    let run = |expected: &str| {
        let result = command(env!("CARGO_BIN_EXE_verum"))
            .args(["run", "--interp"])
            .arg(root.join("standalone.vr"))
            .output()
            .unwrap();
        assert!(result.status.success(), "{result:?}");
        assert!(
            std::str::from_utf8(&result.stderr)
                .unwrap()
                .contains(expected),
            "{result:?}"
        );
        assert_eq!(result.stdout, b"42\n");
    };
    run("(interpreter)");
    assert!(!probe.exists(), "the cold path queried repository metadata");
    run("(cached VBC)");
    assert!(!probe.exists(), "the warm path queried repository metadata");
}
