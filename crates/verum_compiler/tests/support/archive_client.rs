use std::{
    borrow::Cow,
    fs::{self, File, Metadata},
    io::{self, BufReader},
    path::{Path, PathBuf},
    sync::{Arc, OnceLock},
    time::SystemTime,
};
use verum_compiler::archive_ctx_loader::ArchiveCtxCache;
use verum_fast_parser::Parser;
use verum_vbc::{
    archive::{VbcArchive, read_archive, read_archive_from_file},
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
};

const FROZEN: &str = "VERUM_TEST_FROZEN_STDLIB";

/// Direct archive inspection must still read the selected file afresh.
/// Only an absent override selects the embedded archive.
pub fn selected_archive() -> Cow<'static, VbcArchive> {
    match std::env::var_os(FROZEN) {
        Some(path) => Cow::Owned(read_archive_from_file(path).expect("read selected .vbca")),
        None => Cow::Borrowed(
            verum_compiler::embedded_stdlib_vbc::get_runtime_archive()
                .expect("missing embedded stdlib archive"),
        ),
    }
}

#[derive(PartialEq)]
struct Revision {
    size: u64,
    modified: SystemTime,
    #[cfg(unix)]
    identity: (u64, u64, i64, i64),
}

fn revision(meta: &Metadata) -> io::Result<Revision> {
    #[cfg(unix)]
    use std::os::unix::fs::MetadataExt;

    Ok(Revision {
        size: meta.len(),
        modified: meta.modified()?,
        #[cfg(unix)]
        identity: (meta.dev(), meta.ino(), meta.ctime(), meta.ctime_nsec()),
    })
}

struct FrozenArchive {
    path: PathBuf,
    revision: Revision,
    cache: ArchiveCtxCache<'static>,
}

// A test process selects one immutable artifact. Share its bytes and the
// graph derived from them. A different selection must start a new process.
fn frozen_cache<'a>(
    slot: &'a OnceLock<io::Result<FrozenArchive>>,
    path: &Path,
) -> io::Result<&'a ArchiveCtxCache<'static>> {
    let path = std::path::absolute(path)?;
    let file = File::open(&path)?;
    let frozen = slot
        .get_or_init(|| {
            let before = revision(&file.metadata()?)?;
            let archive = read_archive(BufReader::new(&file))?;
            Ok(FrozenArchive {
                path: path.clone(),
                revision: before,
                cache: ArchiveCtxCache::from_shared(Arc::new(archive)),
            })
        })
        .as_ref()
        .map_err(|error| io::Error::new(error.kind(), error.to_string()))?;
    // Recheck the path after decoding, including atomic replacements.
    if frozen.path != path || frozen.revision != revision(&fs::metadata(&path)?)? {
        return Err(io::Error::other("frozen stdlib selection changed"));
    }
    Ok(&frozen.cache)
}

pub fn compile_from_archive(source: &str) -> verum_vbc::module::VbcModule {
    compile_from_archive_with_seed(source, |_| {})
}

pub fn compile_from_archive_with_seed(
    source: &str,
    seed: impl FnOnce(&mut VbcCodegen),
) -> verum_vbc::module::VbcModule {
    static SNAPSHOT: OnceLock<io::Result<FrozenArchive>> = OnceLock::new();
    if let Some(path) = std::env::var_os(FROZEN) {
        let cache = frozen_cache(&SNAPSHOT, Path::new(&path))
            .unwrap_or_else(|error| panic!("read frozen stdlib {path:?}: {error}"));
        return compile_client(source, cache, seed);
    }
    assert!(SNAPSHOT.get().is_none(), "frozen stdlib selection removed");
    let archive = selected_archive();
    compile_client(source, &ArchiveCtxCache::new(&archive), seed)
}

fn compile_client(
    source: &str,
    cache: &ArchiveCtxCache<'_>,
    seed: impl FnOnce(&mut VbcCodegen),
) -> verum_vbc::module::VbcModule {
    let app = Parser::new(source).parse_module().unwrap();
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("app"));
    cache
        .apply_lazy_with_types(&mut codegen, &app, &[])
        .expect("valid archive");
    seed(&mut codegen);
    codegen.collect_unit_declarations(&[&app]).unwrap();
    codegen.resolve_pending_imports();
    codegen
        .compile_unit_items(&[&app], ItemFailurePolicy::Strict)
        .unwrap();
    // Finish a client as the compiler does. The library producer defers
    // cross-module references until a consumer selects the corresponding bodies.
    let dispatch = codegen.collect_post_codegen_dispatch_names();
    if !dispatch.is_empty() {
        cache
            .apply_lazy_supplemental(&mut codegen, dispatch)
            .unwrap();
    }
    let mut module = codegen.finalize_module().unwrap();
    module.synthesize_intrinsic_band_wrappers();
    module.resolve_protocol_dispatch();
    module
}

#[test]
fn frozen_clients_share_only_one_unchanged_archive() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("first.vbca");
    let other = dir.path().join("second.vbca");
    verum_vbc::archive::write_archive_to_file(&VbcArchive::new(), &path).unwrap();
    fs::copy(&path, &other).unwrap();
    let slot = OnceLock::new();
    let first = frozen_cache(&slot, &path).unwrap();
    assert!(std::ptr::eq(first, frozen_cache(&slot, &path).unwrap()));
    assert!(frozen_cache(&slot, &other).is_err());
    fs::write(&path, b"truncated").unwrap();
    assert!(frozen_cache(&slot, &path).is_err());
    assert!(frozen_cache(&OnceLock::new(), &path).is_err());
    fs::remove_file(&path).unwrap();
    assert!(frozen_cache(&slot, &path).is_err());
}
