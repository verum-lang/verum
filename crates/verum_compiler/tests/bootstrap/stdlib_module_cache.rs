//! Unit tests for T5581 (M2B): sound `.vbcm` per-module caching, corruption
//! rejection, validation-mode key separation, staging-path normalization, and
//! 1-thread vs N-thread byte-for-byte archive determinism.

use super::*;
use crate::core_compiler::CoreConfig;
use crate::options::CompilerOptions;
use crate::pipeline::CompilationPipeline;
use crate::session::Session;
use std::path::PathBuf;
use verum_common::List;

#[test]
fn t5581_vbcm_roundtrip_corruption_and_key_invalidation() {
    let dir = tempfile::tempdir().expect("tempdir");
    let cache_dir = dir.path().join("module-cache");

    // Compile a tiny valid VbcModule with an unavailable op attached.
    let ast = verum_fast_parser::FastParser::new()
        .parse_module_str(
            "module core.cache_fixture;\npublic fn add1(x: Int) -> Int { x + 1 }\n",
            verum_ast::FileId::new(0),
        )
        .expect("parse fixture");
    let mut cg = verum_vbc::codegen::VbcCodegen::with_config(
        verum_vbc::codegen::CodegenConfig::new("core.cache_fixture"),
    );
    cg.collect_owned_unit_declarations(&[("core.cache_fixture", &ast)])
        .expect("decls");
    cg.compile_owned_unit_items(
        &[("core.cache_fixture", &ast)],
        verum_vbc::codegen::ItemFailurePolicy::Strict,
    )
    .expect("compile");
    let module = cg.finalize_module_from_state().expect("finalize");

    let mut unavailable = List::new();
    unavailable.push(UnavailableOperation {
        module: Text::from("core.cache_fixture"),
        offset: 42,
        operation: Text::from("verum.sample.op"),
        function: Text::from("add1"),
    });

    // Keys from two different ephemeral staging roots must normalize identically.
    let snap = blake3::hash(b"frozen-snapshot-a");
    let std_mod = StdlibModule {
        name: "cache_fixture".into(),
        source_files: vec![],
        dependencies: vec!["base".into()],
    };
    let root1 = PathBuf::from("/tmp/stage-aaa/core");
    let path1 = root1.join("cache_fixture/mod.vr");
    let root2 = PathBuf::from("/tmp/stage-bbb/core");
    let path2 = root2.join("cache_fixture/mod.vr");
    let src = b"module core.cache_fixture;\npublic fn add1(x: Int) -> Int { x + 1 }\n";

    let key1 = compute_module_cache_key(
        &snap,
        &std_mod,
        &[("core.cache_fixture", path1.as_path(), &ast, Some(src.as_slice()))],
        &root1,
        3,
    )
    .expect("key1");
    let key2 = compute_module_cache_key(
        &snap,
        &std_mod,
        &[("core.cache_fixture", path2.as_path(), &ast, Some(src.as_slice()))],
        &root2,
        3,
    )
    .expect("key2");
    assert_eq!(
        key1, key2,
        "staging root must be stripped so ephemeral tempdirs never poison .vbcm keys"
    );

    // Changing module_idx (Stage-5 sub-band) must invalidate the key.
    let key_diff_idx = compute_module_cache_key(
        &snap,
        &std_mod,
        &[("core.cache_fixture", path1.as_path(), &ast, Some(src.as_slice()))],
        &root1,
        4,
    )
    .expect("key_diff_idx");
    assert_ne!(key1, key_diff_idx);

    // Store & load roundtrip must match byte-for-byte and preserve unavailable ops.
    let stored = store_cached_module(&cache_dir, &key1, &module, &unavailable).expect("store");
    let (loaded_mod_opt, loaded, loaded_unavail) =
        load_cached_module(&cache_dir, &key1, true).expect("cache hit (retain=true)");
    let loaded_mod = loaded_mod_opt.expect("retain=true returns Arc<VbcModule>");
    assert_eq!(stored.compressed_data, loaded.compressed_data);
    assert_eq!(stored.content_hash, loaded.content_hash);
    assert_eq!(stored.dependencies, loaded.dependencies);
    assert_eq!(stored.func_count, loaded.func_count);
    assert_eq!(loaded_unavail, unavailable);
    assert_eq!(loaded_mod.functions.len(), module.functions.len());
    let expected_raw =
        verum_vbc::serialize::serialize_archive_member(&module).expect("serialize original");
    let reserialized =
        verum_vbc::serialize::serialize_archive_member(&loaded_mod).expect("re-serialize");
    assert_eq!(expected_raw, reserialized);

    // Streaming production mode (`retain_module = false`) drops VbcModule after
    // validation while returning the exact precompressed archive member.
    let (no_mod, streamed, streamed_unavail) =
        load_cached_module(&cache_dir, &key1, false).expect("cache hit (retain=false)");
    assert!(no_mod.is_none());
    assert_eq!(streamed.compressed_data, stored.compressed_data);
    assert_eq!(streamed.content_hash, stored.content_hash);
    assert_eq!(streamed_unavail, unavailable);

    // Negative control: flipping 1 byte in the persisted .vbcm file must cause a clean miss.
    let vbcm_path = cache_file_path(&cache_dir, &key1);
    let mut raw = std::fs::read(&vbcm_path).expect("read vbcm");
    let mid = raw.len() / 2;
    raw[mid] ^= 0x55;
    std::fs::write(&vbcm_path, &raw).expect("write corrupted vbcm");
    assert!(
        load_cached_module(&cache_dir, &key1, false).is_none(),
        "1-byte corruption in .vbcm must be rejected cleanly as a cache miss"
    );
}

#[test]
fn t5581_snapshot_digest_separates_validation_mode() {
    let config = CoreConfig::new(".");
    let target = TargetConfig::host();
    let features = LanguageFeatures::default();
    let fn_registry = FunctionRegistry::new();
    let protocols = HashMap::new();
    let layouts = HashMap::new();
    let field_names = HashMap::new();
    let aliases = HashMap::new();
    let newtypes = HashSet::new();
    let blankets = Vec::new();
    let mod_registry = ModuleRegistry::new();

    use verum_vbc::target_layout::TargetLayout;
    let digest = |mode, abi| compute_snapshot_digest(
        &[], &fn_registry, &protocols, &layouts, &field_names, &aliases, &newtypes,
        &blankets, &mod_registry, &config, &target, abi, mode, &features,
    ).expect("snapshot digest");
    let d_default = digest("", Some(TargetLayout::VBC));
    let d_strict = digest("strict", Some(TargetLayout::VBC));
    // Width and cfg are unchanged. Only the code pointer or i64 alignment differs.
    for abi in [
        None,
        Some(TargetLayout::new((8, 8), (4, 4), [1, 2, 4, 8, 16], [4, 8], 1).unwrap()),
        Some(TargetLayout::new((8, 8), (8, 8), [1, 2, 4, 4, 16], [4, 8], 1).unwrap()),
    ] {
        assert_ne!(d_default, digest("", abi));
    }
    assert_ne!(
        d_default, d_strict,
        "unvalidated cache entries must never satisfy strict/verify validation modes"
    );
}

#[test]
fn t5581_parallel_step4_and_vbcm_cache_are_byte_for_byte_identical_to_serial() {
    // Multi-module fixture with cross-module type, method, and protocol usage.
    let tmp = tempfile::tempdir().expect("tempdir");
    let core_dir = tmp.path().join("core");
    std::fs::create_dir_all(core_dir.join("base")).unwrap();
    std::fs::create_dir_all(core_dir.join("alpha")).unwrap();
    std::fs::create_dir_all(core_dir.join("beta")).unwrap();
    std::fs::create_dir_all(core_dir.join("gamma")).unwrap();

    std::fs::write(
        core_dir.join("base/mod.vr"),
        r#"
module core.base;
public type Counter is { value: Int };
implement Counter {
    public fn new(v: Int) -> Counter { Counter { value: v } }
    public fn get(&self) -> Int { self.value }
}
public fn add_base(a: Int, b: Int) -> Int { a + b }
"#,
    )
    .unwrap();
    std::fs::write(
        core_dir.join("alpha/mod.vr"),
        r#"
module core.alpha;
mount core.base.{Counter, add_base};
public fn alpha_val(x: Int) -> Int {
    let c = Counter.new(x);
    add_base(c.get(), 10)
}
"#,
    )
    .unwrap();
    std::fs::write(
        core_dir.join("beta/mod.vr"),
        r#"
module core.beta;
mount core.base.Counter;
mount core.alpha.alpha_val;
public fn beta_val(x: Int) -> Int {
    let c = Counter.new(alpha_val(x));
    c.get() * 2
}
"#,
    )
    .unwrap();
    std::fs::write(
        core_dir.join("gamma/mod.vr"),
        r#"
module core.gamma;
mount core.beta.beta_val;
public fn gamma_val(x: Int) -> Int { beta_val(x) + 1 }
"#,
    )
    .unwrap();

    let run_bake = |threads: usize, parallel: bool, cache_dir: Option<PathBuf>, out: PathBuf| -> Vec<u8> {
        let mut opts = CompilerOptions::default();
        opts.num_threads = threads;
        let mut session = Session::new(opts);
        let mut cfg = CoreConfig::new(&core_dir).with_output(&out);
        cfg.parallel = parallel;
        cfg.module_cache_dir = cache_dir;
        let mut pipeline = CompilationPipeline::new_core(&mut session, cfg);
        pipeline.compile_core().expect("compile_core succeeds");
        std::fs::read(&out).expect("read archive")
    };

    let cache_dir = tmp.path().join("vbcm-cache");
    let serial_bytes = run_bake(1, false, None, tmp.path().join("serial.vbca"));
    let par_cold_bytes = run_bake(
        4,
        true,
        Some(cache_dir.clone()),
        tmp.path().join("par-cold.vbca"),
    );
    let cold_entries: Vec<(PathBuf, std::time::SystemTime)> = std::fs::read_dir(&cache_dir)
        .expect("read cache dir")
        .map(|entry| {
            let entry = entry.expect("entry");
            let mtime = entry.metadata().expect("meta").modified().expect("mtime");
            (entry.path(), mtime)
        })
        .collect();
    assert_eq!(
        cold_entries.len(),
        4,
        "cold parallel bake must populate one .vbcm file per module"
    );
    // Sleep slightly so any accidental re-write on warm run would change mtime/count.
    std::thread::sleep(std::time::Duration::from_millis(20));
    let par_warm_bytes = run_bake(
        4,
        true,
        Some(cache_dir.clone()),
        tmp.path().join("par-warm.vbca"),
    );
    let warm_entries: Vec<(PathBuf, std::time::SystemTime)> = std::fs::read_dir(&cache_dir)
        .expect("read cache dir")
        .map(|entry| {
            let entry = entry.expect("entry");
            let mtime = entry.metadata().expect("meta").modified().expect("mtime");
            (entry.path(), mtime)
        })
        .collect();
    assert_eq!(
        cold_entries, warm_entries,
        "warm bake across separate CompilationPipeline instances must hit 4/4 .vbcm entries with zero rewrites"
    );

    assert_eq!(
        serial_bytes, par_cold_bytes,
        "4-thread parallel Step-4 archive must be byte-for-byte identical to 1-thread serial archive"
    );
    assert_eq!(
        serial_bytes, par_warm_bytes,
        "warm .vbcm-cached archive must be byte-for-byte identical to 1-thread serial archive"
    );
}
