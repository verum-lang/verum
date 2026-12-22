//! Exercise the persisted interpreter path, including recovery before execution.
use std::process::Command;
use verum_cli::script::cache::ScriptCache;
use verum_vbc::{
    FunctionDescriptor, Instruction, Reg, VbcModule,
    bytecode::encode_instructions,
    deserialize::{deserialize_module, deserialize_module_validated},
    format::CUBICAL_GLUE_VERSION,
    instruction::CubicalSubOpcode,
    serialize::serialize_module,
    types::{TypeId, TypeRef},
};

// A well-formed current module with a new operation. Rewriting only the
// minor revision leaves both hashes valid, isolating instruction validation.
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
    bytes[6..8].copy_from_slice(&(CUBICAL_GLUE_VERSION - 1).to_le_bytes());
    deserialize_module(&bytes).unwrap();
    let error = deserialize_module_validated(&bytes).unwrap_err();
    assert!(error.to_string().contains("VBC 2.151"), "{error}");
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
           fn lookup() -> Int using [Storage] { Storage.read(3) }
           fn main() {
               provide Storage = Cache { base: 40 };
               assert_eq(lookup(), 43);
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
    // Check the actual compact, compressed output before wrapper synthesis.
    deserialize_module_validated(&damaged).expect("fresh cache entry must be reusable");
    // The content hash follows the first 72 bytes of the fixed header.
    damaged[72] ^= 1;
    deserialize_module(&damaged).unwrap();
    assert!(matches!(
        deserialize_module_validated(&damaged),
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
        deserialize_module_validated(&repaired.vbc)
            .expect("ordinary compilation must repair the entry");
    }
    assert!(!run(true, true));
    assert!(!run(false, true));
}
