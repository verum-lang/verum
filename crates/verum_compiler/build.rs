//! Build script for verum_compiler
//!
//! Embeds the Verum standard library (core/*.vr) into the compiler binary
//! as a zstd-compressed archive. This enables single-binary distribution
//! without external stdlib dependencies.
//!
//! Archive format:
//!  [file_count: u32]
//!  [index: (path_len: u16, path: utf8, content_offset: u32, content_len: u32) × file_count]
//!  [data: concatenated .vr source texts]
//!
//! A separate directory permits module listing without source decompression.
//! A frame boundary around the protocol companion also allows direct reads
//! without changing a single byte of the decoded archive.

use std::env;
use std::fs;
use std::path::Path;

#[path = "build_support/stdlib_cache.rs"]
mod stdlib_cache;
// The shared receipt also exposes producer-only publication and repair methods.
#[allow(dead_code)]
#[path = "build_support/bake_receipt.rs"]
pub(crate) mod bake_receipt;

#[allow(dead_code)] // Writer lives in the nested precompiler.
#[path = "build_support/availability.rs"]
pub(crate) mod availability;

/// Read the previous producer and source identity only for the explicit stale
/// development override. Reuse normal verification for the target, complete
/// receipt format and exact bytes that are about to be embedded.
pub(crate) fn verify_previous_copy(
    archive: &Path,
    copy: &Path,
    target: &str,
) -> std::io::Result<bake_receipt::VerifiedCopy> {
    use self::bake_receipt::{Inputs, SourceDigests};
    use std::io;

    let receipt = fs::read_to_string(bake_receipt::path(archive))?;
    let digest = |field: &str| {
        receipt
            .lines()
            .find_map(|line| line.strip_prefix(field))
            .and_then(|hex| blake3::Hash::from_hex(hex).ok())
            .ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, format!("invalid receipt field {field}"))
            })
    };
    let producer = digest("producer=")?.to_hex();
    Inputs {
        producer: producer.as_str(),
        target,
        source: SourceDigests {
            fingerprint: digest("source=")?,
            sdk: digest("sdk=")?,
        },
    }
    .verify_copy(archive, copy)
}

/// A failed or older producer may leave the summary absent. Never let an
/// older summary stand in for a missing one, even for a byte-identical bake.
pub(crate) fn publish_availability(staged: &Path, archive: &Path) -> bool {
    let destination = availability::path(archive);
    if fs::rename(availability::path(staged), &destination).is_ok() {
        return true;
    }
    let _ = fs::remove_file(destination);
    false
}

pub(crate) fn availability_warning(
    archive: &Path,
    verified: &bake_receipt::VerifiedCopy,
    published: bool,
) -> verum_common::Text {
    let counts = published.then(|| {
        availability::Counts::read(archive, verified.receipt.as_bytes(), |data| *blake3::hash(data).as_bytes())
    }).flatten();
    let message = match counts {
        Some(counts) => format!(
            "unavailable_operations={} affected_modules={}",
            counts.operations, counts.modules,
        ),
        None => "unavailable_operations=unknown affected_modules=unknown (missing or invalid availability summary)".into(),
    };
    format!("cargo:warning=Stdlib availability archive={} {message}", verified.archive).into()
}

/// Publish a verified staged stdlib bundle into `precompile_dir` with the
/// receipt renamed last so concurrent readers never observe a torn update.
fn publish_staged_bundle(
    staging_dir: &Path,
    precompile_dir: &Path,
    precompile_archive: &Path,
    checksum_path: &Path,
    current_hash: &str,
) -> bool {
    let staged = staging_dir.join("runtime.vbca");
    let summary_published = publish_availability(&staged, precompile_archive);
    // Publish the receipt last. Readers must reject a partial
    // update even if interrupted between two file renames.
    for source in [
        staged.with_extension("core_metadata"),
        staged.with_extension("symbol_graph"),
        staged.clone(),
        bake_receipt::path(&staged),
    ] {
        let destination = precompile_dir.join(source.file_name().unwrap());
        fs::rename(&source, &destination)
            .unwrap_or_else(|error| panic!("publish {}: {error}", destination.display()));
    }
    let _ = fs::remove_dir_all(staging_dir);
    fs::write(
        checksum_path.with_extension("schema"),
        PRECOMPILE_SCHEMA_VERSION,
    )
    .expect("write published stdlib schema");
    fs::write(checksum_path, current_hash).expect("write published stdlib checksum");
    summary_published
}

/// Read-only seed directories checked before spawning a cold stdlib bake.
/// Setting `VERUM_STDLIB_SEED_DIR=""` explicitly opts out of seeding.
pub(crate) fn seed_candidates(project_root: &Path) -> Vec<std::path::PathBuf> {
    let mut candidates = Vec::new();
    match env::var_os("VERUM_STDLIB_SEED_DIR") {
        Some(val) if val.is_empty() => return candidates,
        Some(val) => {
            let path = std::path::PathBuf::from(val);
            candidates.push(if path.is_relative() {
                project_root.join(path)
            } else {
                path
            });
        }
        None => {}
    }
    candidates.push(project_root.join("target").join("precompiled-stdlib"));
    candidates
}

/// Attempt to populate `precompile_dir` from a distinct read-only seed
/// directory whose receipt, target triple, producer hash, source digest, and
/// payload digests all verify cryptographically both before and after copying
/// into a private staging directory. Never locks `seed_dir` and never panics
/// on concurrent mutation — any mismatch falls back to the next candidate or a
/// normal bake.
pub(crate) fn try_seed_from_dir(
    seed_dir: &Path,
    precompile_dir: &Path,
    precompile_archive: &Path,
    checksum_path: &Path,
    current_hash: &str,
    inputs: &bake_receipt::Inputs<'_>,
) -> Option<bool> {
    if !seed_dir.is_dir() {
        return None;
    }
    let seed_canon = fs::canonicalize(seed_dir).ok()?;
    let dest_canon = fs::canonicalize(precompile_dir).ok()?;
    if seed_canon == dest_canon {
        return None;
    }
    if !fs::read_to_string(seed_dir.join("runtime.vbca.checksum"))
        .is_ok_and(|hash| hash.trim() == current_hash)
    {
        return None;
    }
    let seed_archive = seed_dir.join("runtime.vbca");
    let required = [
        seed_archive.with_extension("core_metadata"),
        seed_archive.with_extension("symbol_graph"),
        seed_archive.clone(),
        bake_receipt::path(&seed_archive),
    ];
    if !required.iter().all(|path| path.is_file()) {
        return None;
    }
    if inputs.verify_file(&seed_archive).is_err() {
        return None;
    }
    let staging_dir = precompile_dir.join(format!(".seed-staging-{}", std::process::id()));
    if staging_dir.exists() && fs::remove_dir_all(&staging_dir).is_err() {
        return None;
    }
    if fs::create_dir(&staging_dir).is_err() {
        return None;
    }
    for source in &required {
        let Some(name) = source.file_name() else {
            let _ = fs::remove_dir_all(&staging_dir);
            return None;
        };
        if fs::copy(source, staging_dir.join(name)).is_err() {
            let _ = fs::remove_dir_all(&staging_dir);
            return None;
        }
    }
    let staged = staging_dir.join("runtime.vbca");
    let seed_availability = availability::path(&seed_archive);
    if seed_availability.is_file() {
        let _ = fs::copy(&seed_availability, availability::path(&staged));
    }
    // Re-verify the private staged copy so any concurrent mutation in `seed_dir`
    // during `fs::copy` is rejected cryptographically before publication.
    if inputs.verify_file(&staged).is_err() {
        let _ = fs::remove_dir_all(&staging_dir);
        return None;
    }
    Some(publish_staged_bundle(
        &staging_dir,
        precompile_dir,
        precompile_archive,
        checksum_path,
        current_hash,
    ))
}

fn try_seed_precompiled_stdlib(
    project_root: &Path,
    precompile_dir: &Path,
    precompile_archive: &Path,
    checksum_path: &Path,
    current_hash: &str,
    inputs: &bake_receipt::Inputs<'_>,
) -> Option<(std::path::PathBuf, bool)> {
    for seed_dir in seed_candidates(project_root) {
        if let Some(published) = try_seed_from_dir(
            &seed_dir,
            precompile_dir,
            precompile_archive,
            checksum_path,
            current_hash,
            inputs,
        ) {
            return Some((seed_dir, published));
        }
    }
    None
}

/// Keep the inode stable. The OS releases this lock on close or process exit,
/// including a failed bake. A slow publisher cannot lose its lock to a timer.
pub(crate) fn acquire_bake_lock(path: &Path) -> fs::File {
    let file = fs::OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(path)
        .unwrap_or_else(|error| panic!("open {}: {error}", path.display()));
    file.lock().unwrap_or_else(|error| panic!("lock {}: {error}", path.display()));
    file
}

/// Keep the compressed copy byte-for-byte equivalent to the sidecar covered
/// by the bake receipt. Verify the file that rustc will actually embed.
fn compress_metadata_for_embed(raw_path: &Path, zst_path: &Path) -> (u64, u64) {
    let source = fs::File::open(raw_path).expect("open stdlib metadata for embedding");
    let compressed = fs::File::create(zst_path).expect("create compressed stdlib metadata");
    zstd::stream::copy_encode(source, compressed, 3).expect("compress stdlib metadata");
    let embedded = fs::File::open(zst_path).expect("reopen compressed stdlib metadata");
    let decoded = zstd::Decoder::new(embedded).expect("read compressed stdlib metadata");
    let digest = blake3::Hasher::new()
        .update_reader(decoded)
        .expect("decompress stdlib metadata")
        .finalize();
    assert_eq!(
        digest,
        bake_receipt::file_digest(raw_path).expect("hash stdlib metadata"),
        "compressed metadata differs from the verified sidecar",
    );
    (artifact_size(raw_path), artifact_size(zst_path))
}

fn artifact_size(path: &Path) -> u64 {
    fs::metadata(path).unwrap_or_else(|e| panic!("stat {}: {e}", path.display())).len()
}

fn assert_embedded_budget(vbc_len: u64, meta_len: u64, sym_len: u64) {
    // Leave room for the rest of the binary on platforms with 32-bit file offsets.
    const MAX_EMBEDDED_STDLIB_BYTES: u64 = 1_500_000_000;
    let total = vbc_len.saturating_add(meta_len).saturating_add(sym_len);
    assert!(
        total <= MAX_EMBEDDED_STDLIB_BYTES,
        "embedded stdlib exceeds {MAX_EMBEDDED_STDLIB_BYTES} bytes \
         (archive={vbc_len}, metadata={meta_len}, symbols={sym_len})",
    );
}

pub(crate) fn main() {
    // The outer Cargo process exports its CARGO_FEATURE_* environment to
    // the nested precompiler. That compiler must bootstrap without an archive.
    // Select the feature compiled into this build script for this Cargo unit.
    build(cfg!(feature = "stdlib-sidecar"));
}

pub(crate) fn build(sidecar: bool) {
    // Policy-only environment changes must rerun this script even when its
    // source, output paths and archive checksum are unchanged.
    println!("cargo:rerun-if-env-changed=VERUM_NO_AUTO_PRECOMPILE");
    println!("cargo:rerun-if-env-changed=VERUM_PRECOMPILE_THREADS");
    println!("cargo:rerun-if-env-changed=VERUM_ALLOW_STALE_STDLIB");
    println!("cargo:rerun-if-env-changed=VERUM_STDLIB_SEED_DIR");
    println!("cargo:rerun-if-env-changed=DOCS_RS");
    let out_dir = env::var("OUT_DIR").unwrap();
    let manifest_dir = env::var("CARGO_MANIFEST_DIR").unwrap();

    // Locate core/ directory (two levels up from crates/verum_compiler/)
    let project_root = Path::new(&manifest_dir).parent().unwrap().parent().unwrap();
    let core_dir = project_root.join("core");

    let producer_hasher =
        stdlib_cache::producer_hasher(project_root, PRECOMPILE_SCHEMA_VERSION, |path| {
            println!("cargo:rerun-if-changed={}", path.display());
        })
        .unwrap_or_else(|error| panic!("cannot identify stdlib producer inputs: {error}"));
    let producer = producer_hasher.finalize().to_hex();
    // This identity belongs to the compiled producer, even when invoked
    // later from a different checkout or with a different source directory.
    let target = env::var("TARGET").expect("Cargo target triple");
    println!("cargo:rustc-env=VERUM_BAKE_PRODUCER={producer}");
    println!("cargo:rustc-env=VERUM_BAKE_TARGET={target}");

    let source_paths = Path::new(&out_dir).join("stdlib_source_paths.nul");
    let protocol_frame = Path::new(&out_dir).join("stdlib_protocol_frame.rs");
    if !core_dir.exists() {
        assert!(!sidecar, "stdlib-sidecar requires the source tree for bake verification");
        // No core/ directory — skip embedding (for CI or minimal builds)
        let archive_path = Path::new(&out_dir).join("stdlib_archive.bin");
        fs::write(&archive_path, &[] as &[u8]).unwrap();
        fs::write(&source_paths, []).unwrap();
        fs::write(&protocol_frame, "None").unwrap();
        println!(
            "cargo:rustc-env=STDLIB_ARCHIVE_PATH={}",
            archive_path.display()
        );
        println!("cargo:warning=core/ directory not found — embedded stdlib disabled");
        return;
    }

    // Collect all .vr files
    let mut files = bake_receipt::source_files(&core_dir).expect("read stdlib source inputs");
    let source_digest =
        bake_receipt::source_digests(files.iter().map(|(p, b)| (p.as_str(), b.as_slice())));

    // Drop files backing `@cfg(runtime = "embedded"|"none")` module
    // declarations from the DEFAULT bake (task #44 —
    // CFG-RUNTIME-PRECOMPILE-FILTER-1).  Filtering here — the single file
    // list every downstream derivation (source archive, mount dep-graph,
    // symbol manifest, prelude seeds) reads from — keeps all four artefacts
    // consistent.  The twin authority
    // `module_utils::runtime_gated_modules` filters the VBC-compilation
    // walk in `core_compiler::discover_modules`; the standalone copy below
    // mirrors it (build scripts cannot import crate code).  `target_os` /
    // `target_arch` gates are intentionally NOT filtered — those modules
    // are needed for cross-target codegen.
    let runtime_excluded = runtime_gated_module_files(&core_dir);
    if !runtime_excluded.is_empty() {
        let before = files.len();
        files.retain(|(rel, _)| !runtime_excluded.excludes(rel));
        println!(
            "cargo:warning=Stdlib default bake: excluded {} runtime-gated file(s) ({})",
            before - files.len(),
            runtime_excluded.excluded_paths().join(", "),
        );
    }

    // Use the same filtered snapshot even when the VBC bake is disabled.
    let (archive, paths, protocols) = build_archive(&files);
    fs::write(&source_paths, paths.as_bytes()).expect("write stdlib source directory");

    let compressed = compress_sources(&archive, protocols, &protocol_frame)
        .expect("compress stdlib sources and locate protocol frame");

    // Write to OUT_DIR
    let archive_path = Path::new(&out_dir).join("stdlib_archive.zst");
    fs::write(&archive_path, &compressed).unwrap();

    println!(
        "cargo:rustc-env=STDLIB_ARCHIVE_PATH={}",
        archive_path.display()
    );
    println!(
        "cargo:warning=Embedded stdlib: {} files, {:.1}KB compressed (from {:.1}KB)",
        files.len(),
        compressed.len() as f64 / 1024.0,
        archive.len() as f64 / 1024.0,
    );

    // === Mount dependency graph =============================================
    //

    // For each stdlib file, extract the set of `mount`/`public mount` paths
    // it references. The graph lets the runtime walk only the modules
    // transitively reachable from a user entry point's mount set, instead
    // of registering all 2266 stdlib modules upfront.
    //

    // Cost at build time: ~150-300ms scan + ~50KB compressed archive.
    // Cost at runtime: ~5ms decompress + ~1ms BFS for typical entry point.
    //

    // The scanner is regex-light (line-oriented match on `mount …;`); the
    // grammar is constrained enough that this avoids dragging the full
    // verum_fast_parser into the build script (which would create a build
    // cycle since this script *belongs* to verum_compiler).
    let (dep_archive, edge_count) = build_dep_graph(&files);
    let dep_compressed = zstd::encode_all(dep_archive.as_slice(), 19).unwrap();
    let dep_path = Path::new(&out_dir).join("stdlib_dep_graph.zst");
    fs::write(&dep_path, &dep_compressed).unwrap();
    println!(
        "cargo:rustc-env=STDLIB_DEP_GRAPH_PATH={}",
        dep_path.display()
    );
    println!(
        "cargo:warning=Stdlib dependency graph: {} edges, {:.1}KB compressed (from {:.1}KB)",
        edge_count,
        dep_compressed.len() as f64 / 1024.0,
        dep_archive.len() as f64 / 1024.0,
    );

    // === Symbol manifest (#102) ============================================
    //

    // Per-module table of top-level declarations: `type X`, `public fn Y`,
    // `public const Z`, `public theorem W`. Target-independent (no AST,
    // no platform-specific lowering) — just a textual scan that records
    // {kind, name, visibility} triples. Lets the type-checker resolve
    // `mount core.shell.{exec}` → list of items in `core.shell.exec`
    // WITHOUT actually parsing the file. Critical for the on-demand
    // loader's late-resolution path.
    //

    // Build-time cost: ~50-100ms textual scan, ~80KB compressed archive.
    // Runtime cost: ~1ms decompress + O(1) HashMap lookup per symbol.
    let manifest_archive = build_symbol_manifest(&files);
    let manifest_compressed = zstd::encode_all(manifest_archive.as_slice(), 19).unwrap();
    let manifest_path = Path::new(&out_dir).join("stdlib_symbol_manifest.zst");
    fs::write(&manifest_path, &manifest_compressed).unwrap();
    println!(
        "cargo:rustc-env=STDLIB_SYMBOL_MANIFEST_PATH={}",
        manifest_path.display()
    );
    println!(
        "cargo:warning=Stdlib symbol manifest: {} symbols, {:.1}KB compressed (from {:.1}KB)",
        symbol_count(&files),
        manifest_compressed.len() as f64 / 1024.0,
        manifest_archive.len() as f64 / 1024.0,
    );

    // === Prelude seeds (#102) =============================================
    //
    // `core/mod.vr` contains a series of `public mount super.X.{…}`
    // declarations whose targets are auto-imported into every user
    // compilation.  The runtime `stdlib_reachability::prelude_seeds`
    // path used to read `core/mod.vr` source from `embedded_stdlib`
    // and parse it on every compile to extract this seed list — the
    // last load-bearing reason to embed gzipped .vr sources in the
    // production binary.
    //
    // Precompute the seed list at build time by parsing `core/mod.vr`
    // here, serialise as one path per line, embed via `include_bytes!`.
    // Runtime decoder: split by '\n'.  Cost: ~1KB embedded (vs the
    // ≈200KB embedded_stdlib gzip archive whose only consumers were
    // dev tools).
    let prelude_seeds = build_prelude_seeds(&files);
    let prelude_serialized = prelude_seeds.join("\n");
    let prelude_path = Path::new(&out_dir).join("stdlib_prelude_seeds.txt");
    fs::write(&prelude_path, &prelude_serialized).unwrap();
    println!(
        "cargo:rustc-env=STDLIB_PRELUDE_SEEDS_PATH={}",
        prelude_path.display()
    );
    println!(
        "cargo:warning=Stdlib prelude seeds: {} paths, {} bytes",
        prelude_seeds.len(),
        prelude_serialized.len(),
    );

    // Rerun if any .vr file changes
    println!("cargo:rerun-if-changed={}", core_dir.display());
    for (path, _) in &files {
        println!("cargo:rerun-if-changed={}", core_dir.join(path).display());
    }

    // ========================================================================
    // Precompiled-stdlib VBC archive + CoreMetadata sidecar
    // (T2/T3 of single-path archive-driven epic).
    //
    // Architecture: the embedded `runtime.vbca` + `runtime.core_metadata`
    // are the single source of truth for stdlib at runtime — the
    // typecheck and codegen phases consume them directly, no source-
    // driven fallback.  This build step ensures both files are FRESH:
    //
    //   1. Compute a content-addressed key. It is NOT blake3(core/**/*.vr)
    //      alone: the key also mixes in PRECOMPILE_SCHEMA_VERSION and a
    //      curated list of compiler source files (parser, VBC codegen,
    //      intrinsic dispatch, well-known types) — see `stdlib_cache::producer_hasher`, which
    //      documents why. A Rust-side codegen change therefore invalidates
    //      the cache on purpose; describing the key as core/-only made a
    //      reader predict a cache HIT for exactly that edit.
    //   2. Compare against `target/precompiled-stdlib/runtime.vbca.checksum`.
    //   3. Match → reuse existing artefacts (skip 7-min precompile).
    //   4. Mismatch (or artefacts missing) → invoke
    //      `cargo run -p verum_stdlib_precompiler --release` to refresh
    //      both files, then write the new checksum.
    //
    // The verum_stdlib_precompiler binary (T4) breaks the
    // chicken-and-egg cycle: build.rs runs as part of `cargo build verum_compiler`,
    // and `cargo build verum_cli` (which would normally drive the
    // precompile via `verum stdlib precompile`) depends on
    // `verum_compiler`.  T4 doesn't depend on `verum_cli` so it can
    // be invoked from this build script without recursion.
    //
    // Env vars consumed downstream:
    //   * STDLIB_RUNTIME_VBC_PATH — `embedded_stdlib_vbc.rs`
    //   * STDLIB_RUNTIME_CORE_METADATA_PATH — `embedded_stdlib_metadata.rs`
    // ========================================================================
    // Per-target-dir isolation (fixes concurrent-build archive clobbering):
    // derive the ACTIVE target root from OUT_DIR so a build with a distinct
    // CARGO_TARGET_DIR (e.g. an isolated `verum` build) gets its OWN
    // precompiled-stdlib archive instead of racing on / clobbering the
    // shared `<project_root>/target/precompiled-stdlib/runtime.vbca`. For
    // the default build (no custom target dir) this resolves to exactly
    // `<project_root>/target`, so concurrent default-target sessions see
    // ZERO behavior change. Without this, an in-source codegen fix that
    // re-bakes a correct archive in one target dir can be invisible to a
    // build embedding the stale archive a sibling build left behind.
    let precompile_dir = derive_target_root(&out_dir)
        .unwrap_or_else(|| project_root.join("target"))
        .join("precompiled-stdlib");
    let precompile_archive = precompile_dir.join("runtime.vbca");
    let checksum_path = precompile_dir.join("runtime.vbca.checksum");

    // T3: blake3 checksum + auto-refresh.
    //
    // Either environment variable disables automatic refresh by presence.
    // Dependency reporting below still runs, including during the nested
    // precompiler build, which sets VERUM_NO_AUTO_PRECOMPILE to stop recursion.
    let auto_precompile_disabled =
        std::env::var("VERUM_NO_AUTO_PRECOMPILE").is_ok()
            || std::env::var("DOCS_RS").is_ok();

    // COMPUTED UNCONDITIONALLY, and it must stay that way.
    //
    // `stdlib_cache::producer_hasher` does two things: it derives the cache key, and it
    // emits `cargo:rerun-if-changed` for the producer dependency closure. The second is not part of the work the flag skips — it is the
    // CONTRACT stating when this script must run again.
    //
    // While this call sat inside the `if` below, a build with
    // `VERUM_NO_AUTO_PRECOMPILE=1` completed without ever declaring those
    // paths, cargo recorded the TRUNCATED dependency set as this script's
    // fingerprint, and the NEXT build — flag unset, and intended as real
    // verification — did not re-run the script at all. It replayed cached
    // output and reported success in 5.58s against ~12 minutes for a genuine
    // bake, having verified nothing. Measured: the archive checksum was
    // 31 minutes older than the compiler source it supposedly covered.
    //
    // The general shape, worth recognising elsewhere: a cache-invalidation
    // input registered INSIDE the work it guards stops being registered
    // whenever that work is skipped. Hashing when disabled costs a blake3
    // pass over already-read bytes; getting this wrong costs a false green.
    //
    // Measured against cargo's own record of the contract
    // (`target/debug/build/verum_compiler-*/output`): a normal run declared
    // 2564 paths, a run with the flag declared 2550 — the 13 curated codegen
    // paths plus the checksum file below, gone.
    let source_files = files.iter().map(|(path, bytes)| (path.as_str(), bytes.as_slice()));
    let current_hash = stdlib_cache::finish_archive_key(producer_hasher, source_files)
        .to_hex().to_string();

    // Watch the publication boundary, including absent artifacts. Watching a
    // nonexistent checksum keeps every Cargo invocation dirty; watching only
    // present files misses first publication and repair of an invalid cache.
    fs::create_dir_all(&precompile_dir)
        .unwrap_or_else(|error| panic!("create stdlib publication directory {}: {error}", precompile_dir.display()));
    println!("cargo:rerun-if-changed={}", precompile_dir.display());

    let inputs = bake_receipt::Inputs {
        producer: &producer,
        target: &target,
        source: source_digest,
    };
    let cache_matches = || {
        fs::read_to_string(&checksum_path).is_ok_and(|hash| hash.trim() == current_hash)
            && inputs.verify_file(&precompile_archive).is_ok()
    };

    // Keep the lock beside the watched directory. Creating it inside a
    // populated cache would invalidate even the first read-only cache hit.
    // Hold it through publication and the verified private copy.
    let _publication = (!auto_precompile_disabled)
        .then(|| acquire_bake_lock(&precompile_dir.with_extension("lock")));
    let mut previous_bake = false;
    let mut summary_published = true;
    if !auto_precompile_disabled {
        if !cache_matches() {
            if let Some((seed_dir, published)) = try_seed_precompiled_stdlib(
                project_root,
                &precompile_dir,
                &precompile_archive,
                &checksum_path,
                &current_hash,
                &inputs,
            ) {
                summary_published = published;
                println!(
                    "cargo:warning=Stdlib precompile seeded from {} (blake3 {})",
                    seed_dir.display(),
                    &current_hash[..16]
                );
            } else {
            println!(
                "cargo:warning=Refreshing stdlib precompile artefacts (blake3 changed or archive missing)"
            );
            // **Cargo deadlock avoidance**: the outer cargo holds the
            // target directory's `.cargo-lock` while running build.rs.
            // If the nested `cargo run` shared the same target dir,
            // it would block forever waiting for the same lock.
            // Direct it at a sibling target dir
            // (`target/precompile-bootstrap/`) so the two cargos
            // operate on disjoint locks.  The precompiler binary is
            // tiny (one bin crate) — the ~30s extra build cost on
            // first run pays for itself by eliminating the multi-
            // hour stalls we hit when the outer build invalidates
            // the precompile checksum.
            // …and PER TARGET DIR, for the same reason the archive above is
            // (`derive_target_root`, ~110 lines up). The sibling-dir trick
            // solves the ONE-outer-cargo case and creates an N-outer-cargo
            // case: the path was `<project_root>/target/...` regardless of
            // where the outer build lives, so every concurrent cargo on the
            // machine funnelled its nested bake into one lock.
            //
            // MEASURED 2026-08-31 (T1031). A release build in a private
            // CARGO_TARGET_DIR sat 11 minutes without compiling anything.
            // `rust-analyzer`'s background `cargo check --workspace` had
            // reached this same line first, and its nested cargo held
            // `precompile-bootstrap/release/.cargo-build-lock` — while
            // itself accumulating 0.83s of CPU in 17 minutes, i.e. not
            // working either. Stopping MY build gave the holder a working
            // `rustc` within seconds: a queue would have had it busy all
            // along, so the two were blocking each other, not queueing.
            //
            // Deriving the bootstrap from the ACTIVE target root gives each
            // outer cargo its own, and leaves the default build resolving to
            // exactly the old path — so a single-session tree sees no change.
            // Cost: one small bin crate rebuilt per distinct target dir,
            // which this comment block already prices at ~30s.
            let nested_target = derive_target_root(&out_dir)
                .unwrap_or_else(|| project_root.join("target"))
                .join("precompile-bootstrap");
            // BAKE-RACE-LOCK-1(3): stage, then atomically publish.
            let staging_dir = precompile_dir.join(format!(".staging-{}", std::process::id()));
            if staging_dir.exists() {
                fs::remove_dir_all(&staging_dir).expect("clear abandoned stdlib staging directory");
            }
            fs::create_dir(&staging_dir).expect("create stdlib staging directory");
            let status = std::process::Command::new("cargo")
                .args([
                    "run",
                    "--release",
                    "-p",
                    "verum_stdlib_precompiler",
                    "--target-dir",
                ])
                .arg(&nested_target)
                .arg("--")
                .arg(project_root)
                .current_dir(project_root)
                .env(bake_receipt::REQUEST_ENV, inputs.request())
                .env(availability::REQUEST, "1")
                .env("VERUM_NO_AUTO_PRECOMPILE", "1") // prevent recursion
                .env("CARGO_TARGET_DIR", &nested_target) // belt-and-braces
                // Fast bootstrap build: avoid single-unit codegen and multi-GB
                // dsymutil pauses on the throwaway precompiler executable (T5584).
                .env("CARGO_PROFILE_RELEASE_DEBUG", "0")
                .env("CARGO_PROFILE_RELEASE_CODEGEN_UNITS", "16")
                // LINT-POLICY ISOLATION: the OUTER build's RUSTFLAGS
                // (CI exports `-D warnings`) must not leak into this
                // nested compile — the bake's job is to produce the
                // stdlib artifact, not to enforce lint policy (the
                // dedicated Lint job does that).  Measured on CI:
                // ordinary `missing documentation` / `unused variable`
                // warnings in verum_vbc/verum_verification became hard
                // errors HERE, the bake died, and build.rs:1749
                // panicked 'stdlib precompile FAILED' on every
                // ubuntu Unit-tests job.
                .env_remove("RUSTFLAGS")
                .env_remove("CARGO_ENCODED_RUSTFLAGS")
                // Bake into THIS build's private staging dir; the publish
                // below renames the pair into the shared location only on
                // success (readers never see a torn/partial archive).
                // Persist per-module `.vbcm` cache outside `staging_dir` so
                // removing `staging_dir` does not discard the module cache.
                .env("VERUM_PRECOMPILE_OUT_DIR", &staging_dir)
                .env(
                    "VERUM_STDLIB_MODULE_CACHE_DIR",
                    env::var_os("VERUM_STDLIB_MODULE_CACHE_DIR")
                        .map(std::path::PathBuf::from)
                        .unwrap_or_else(|| precompile_dir.join("module-cache")),
                )
                .status();
            match status {
                Ok(status) if status.success() => {
                    let staged = staging_dir.join("runtime.vbca");
                    inputs.verify_file(&staged).unwrap_or_else(|error| {
                        panic!("refusing to publish an inconsistent stdlib bake: {error}")
                    });
                    summary_published = publish_staged_bundle(
                        &staging_dir,
                        &precompile_dir,
                        &precompile_archive,
                        &checksum_path,
                        &current_hash,
                    );
                    println!(
                        "cargo:warning=Stdlib precompile refreshed; checksum updated to {}",
                        &current_hash[..16]
                    );
                }
                failed => {
                    let _ = fs::remove_dir_all(&staging_dir);
                    let reason = match failed {
                        Ok(status) => format!("verum_stdlib_precompiler exited with {status}"),
                        Err(error) => format!("verum_stdlib_precompiler invocation failed: {error}"),
                    };
                    if !stale_stdlib_fallback_allowed() {
                        panic!("stdlib precompile FAILED: {reason}. Refusing to embed stale artefacts.");
                    }
                    let schema = fs::read_to_string(checksum_path.with_extension("schema"));
                    if !schema.is_ok_and(|s| s.trim() == PRECOMPILE_SCHEMA_VERSION) {
                        panic!("stdlib precompile FAILED: {reason}. No previous bake with compatible schema.");
                    }
                    println!("cargo:warning={reason}. Using STALE stdlib because VERUM_ALLOW_STALE_STDLIB is set.");
                    previous_bake = true;
                }
            }
            }
        } else {
            println!(
                "cargo:warning=Stdlib precompile cache HIT (blake3 {})",
                &current_hash[..16]
            );
        }
    }
    let precompile_metadata = precompile_dir.join("runtime.core_metadata");
    let precompile_symbol_graph = precompile_dir.join("runtime.symbol_graph");
    let runtime_vbc_path = Path::new(&out_dir).join("stdlib_runtime.vbca");
    let runtime_metadata_path = Path::new(&out_dir).join("stdlib_runtime.core_metadata");
    let runtime_metadata_zst_path = Path::new(&out_dir).join("stdlib_runtime.core_metadata.zst");
    let runtime_symbol_graph_path = Path::new(&out_dir).join("stdlib_runtime.symbol_graph");
    let artifacts = [
        (&precompile_archive, &runtime_vbc_path, "STDLIB_RUNTIME_VBC_PATH"),
        (&precompile_metadata, &runtime_metadata_path, "STDLIB_RUNTIME_CORE_METADATA_PATH"),
        (&precompile_symbol_graph, &runtime_symbol_graph_path, "STDLIB_SYMBOL_GRAPH_PATH"),
    ];
    if auto_precompile_disabled && !cache_matches() {
        assert!(
            !sidecar,
            "stdlib-sidecar requires a matching verified bake. Build with automatic precompilation enabled."
        );
        // A bootstrap build must be able to produce the next archive even if
        // its target directory still contains a previous compiler's files.
        fs::write(&runtime_metadata_zst_path, []).expect("clear stale compressed stdlib metadata");
        for (_, destination, variable) in artifacts {
            fs::write(destination, []).unwrap_or_else(|e| panic!("clear {}: {e}", destination.display()));
            println!("cargo:rustc-env={variable}={}", destination.display());
        }
        println!("cargo:rustc-env=STDLIB_RUNTIME_VBC_BLAKE3=");
        println!("cargo:rustc-env=STDLIB_RUNTIME_RECEIPT_BLAKE3=");
        println!("cargo:warning=Source-only stdlib bootstrap: automatic refresh disabled and no matching stdlib receipt and checksum");
        return;
    }
    assert!(
        !sidecar || !previous_bake,
        "stdlib-sidecar cannot ship a stale precompiled stdlib"
    );
    // Verify the exact private OUT_DIR copy used for embedding or packaging.
    // A concurrent cache replacement cannot substitute an index after this check.
    for (source, destination, _) in artifacts {
        fs::copy(source, destination).unwrap_or_else(|e| panic!("copy {}: {e}", source.display()));
    }
    let verified = if previous_bake {
        verify_previous_copy(&precompile_archive, &runtime_vbc_path, &target)
    } else {
        inputs.verify_copy(&precompile_archive, &runtime_vbc_path)
    }
    .expect("copied stdlib archive, metadata and symbol graph must match one bake");
    let is_sharded_v2 = fs::File::open(&runtime_metadata_path)
        .ok()
        .and_then(|mut f| {
            use std::io::Read;
            let mut magic = [0u8; 8];
            f.read_exact(&mut magic).ok()?;
            Some(&magic == b"VRMETA2\0")
        })
        .unwrap_or(false);
    assert!(
        !sidecar || is_sharded_v2,
        "stdlib-sidecar requires sharded VRMETA2 metadata"
    );
    let (embed_meta_path, embed_meta_len, meta_desc) = if is_sharded_v2 {
        // VRMETA2\0 is already per-shard zstd-compressed; embed directly so
        // consumers mmap/slice `.rodata` zero-copy without whole-file zstd.
        let _ = fs::remove_file(&runtime_metadata_zst_path);
        let len = artifact_size(&runtime_metadata_path);
        (
            &runtime_metadata_path,
            len,
            format!("{:.1} MiB (sharded VRMETA2)", len as f64 / (1024.0 * 1024.0)),
        )
    } else {
        let (raw_meta_len, zst_meta_len) =
            compress_metadata_for_embed(&runtime_metadata_path, &runtime_metadata_zst_path);
        fs::remove_file(&runtime_metadata_path).expect("remove temporary raw metadata copy");
        (
            &runtime_metadata_zst_path,
            zst_meta_len,
            format!(
                "{:.1} MiB (zstd from {:.1} MiB)",
                zst_meta_len as f64 / (1024.0 * 1024.0),
                raw_meta_len as f64 / (1024.0 * 1024.0),
            ),
        )
    };
    let vbc_len = artifact_size(&runtime_vbc_path);
    let sym_len = artifact_size(&runtime_symbol_graph_path);
    assert_embedded_budget(vbc_len, embed_meta_len, sym_len);
    println!("{}", availability_warning(&precompile_archive, &verified, summary_published));
    println!("cargo:rustc-env=STDLIB_RUNTIME_VBC_PATH={}", runtime_vbc_path.display());
    println!("cargo:rustc-env=STDLIB_RUNTIME_VBC_BLAKE3={}", verified.archive.to_hex());
    println!("cargo:rustc-env=STDLIB_RUNTIME_RECEIPT_BLAKE3={}", verified.receipt.to_hex());
    if sidecar {
        // These digests come from the same verification as the embedded
        // symbol graph. A runtime file can never supply its own trust anchor.
        println!("cargo:rustc-env=STDLIB_RUNTIME_METADATA_BLAKE3={}", verified.metadata.to_hex());
        println!("cargo:rustc-env=STDLIB_RUNTIME_VBC_LEN={vbc_len}");
        println!("cargo:rustc-env=STDLIB_RUNTIME_METADATA_LEN={embed_meta_len}");
    }
    println!("cargo:rustc-env=STDLIB_RUNTIME_CORE_METADATA_PATH={}", embed_meta_path.display());
    println!("cargo:rustc-env=STDLIB_SYMBOL_GRAPH_PATH={}", runtime_symbol_graph_path.display());
    println!(
        "cargo:warning={} precompiled stdlib: vbca={:.1} MiB, core_metadata={}, symbol_graph={:.1} MiB",
        if sidecar { "Sidecar" } else { "Embedded" },
        vbc_len as f64 / (1024.0 * 1024.0),
        meta_desc,
        sym_len as f64 / (1024.0 * 1024.0),
    );
}

// =============================================================================
// Mount dependency graph extraction
// =============================================================================
//

// Archive layout (mirrors stdlib_archive but smaller):
//  [module_count: u32]
//  per module:
//  [path_len: u16] [path: utf8]
//  [edge_count: u16]
//  per edge:
//  [edge_kind: u8] // 0=Path, 1=Glob, 2=Nested-leaf
//  [path_len: u16] [path: utf8]
//

// All paths are pre-normalised to module-path form (`core.shell.exec`).
// The archive is consumed by `crate::stdlib_dep_graph::DepGraph` at runtime.

const EDGE_PATH: u8 = 0;
const EDGE_GLOB: u8 = 1;
const EDGE_NESTED: u8 = 2;
/// A DOTTED CROSS-MODULE CALL (`super.darwin.libsystem.safe_getentropy(…)`).
/// Recorded in ADDITION to the `EDGE_PATH` copy A165 already writes, so a
/// consumer that needs only "which module does this body NAME" can walk
/// these alone.  Mount edges describe what a file may SEE; call edges
/// describe what it actually REACHES. Measured over `core/` by replaying
/// this extractor: 5567 nested mount edges against 595 dotted calls in
/// 149 modules, and the closures they generate differ by far more than
/// that ratio — see `reachable_through_calls`.
const EDGE_CALL: u8 = 3;

/// Convert a stdlib file-relative path to its canonical module path.
/// Mirrors `crate::stdlib_index::file_path_to_module_path` — the two
/// must stay in sync.
fn file_to_module(rel: &str) -> String {
    let normalised = rel.replace('\\', "/");
    let mut parts: Vec<&str> = vec!["core"];
    for component in normalised.split('/') {
        if component.is_empty() {
            continue;
        }
        let trimmed = component.strip_suffix(".vr").unwrap_or(component);
        parts.push(trimmed);
    }
    let joined = parts.join(".");
    joined
        .strip_suffix(".mod")
        .map(str::to_string)
        .unwrap_or(joined)
}

/// Strip line and block comments so a `mount` token inside a comment
/// isn't picked up as an edge. Kept simple: handles `//` line comments
/// and `/* … */` block comments (non-nested — sufficient for stdlib).
fn strip_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(bytes.len());
    let mut i = 0;
    let mut in_block = false;
    let mut in_string = false;
    let mut in_line = false;
    while i < bytes.len() {
        let c = bytes[i];
        if in_line {
            if c == b'\n' {
                in_line = false;
                out.push('\n');
            }
            i += 1;
            continue;
        }
        if in_block {
            if c == b'*' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                in_block = false;
                i += 2;
                continue;
            }
            if c == b'\n' {
                out.push('\n');
            }
            i += 1;
            continue;
        }
        if in_string {
            if c == b'\\' && i + 1 < bytes.len() {
                out.push(c as char);
                out.push(bytes[i + 1] as char);
                i += 2;
                continue;
            }
            if c == b'"' {
                in_string = false;
            }
            out.push(c as char);
            i += 1;
            continue;
        }
        if c == b'/' && i + 1 < bytes.len() {
            if bytes[i + 1] == b'/' {
                in_line = true;
                i += 2;
                continue;
            }
            if bytes[i + 1] == b'*' {
                in_block = true;
                i += 2;
                continue;
            }
        }
        if c == b'"' {
            in_string = true;
        }
        out.push(c as char);
        i += 1;
    }
    out
}

/// Edge kinds extracted from a single source file.
struct Edges {
    /// `mount core.shell.exec` — load this module directly
    path: Vec<String>,
    /// `mount core.shell.*` — load this module + all its submodules
    glob: Vec<String>,
    /// `mount core.shell.{exec, jobs}` — flattened to per-leaf module paths
    nested: Vec<String>,
    /// Modules named by a DOTTED CALL in this module's body. A superset
    /// duplicate of the call-derived entries in `path` — see `EDGE_CALL`.
    call: Vec<String>,
}

/// Walk `mount … ;` statements in a single source.
///
/// Only `mount` statements are recorded as edges. `module X;` submodule
/// declarations are deliberately NOT recorded: they declare that a
/// child `X.vr` exists, but importing the parent should NOT pull in
/// every child — that would re-collapse the reachable set to "the whole
/// stdlib" via the implicit parent → children chain in every `mod.vr`.
/// Children that the user actually consumes are reached through the
/// parent's `public mount .child.{Item}` re-exports, which DO appear
/// as edges.
///
/// `current_module` is the module path of the file being scanned. It
/// is currently unused but reserved for future relative-path edges
/// (e.g. resolving a stray `super` reference inside a stdlib module).
fn extract_mounts(src: &str, current_module: &str) -> Edges {
    let stripped = strip_comments(src);
    let mut edges = Edges {
        path: Vec::new(),
        glob: Vec::new(),
        nested: Vec::new(),
        call: Vec::new(),
    };

    let bytes = stripped.as_bytes();
    let mut i = 0;
    while i + 5 < bytes.len() {
        // Look for "mount" keyword on a token boundary.
        if bytes[i..].starts_with(b"mount") {
            let preceded_ok = i == 0 || matches!(bytes[i - 1], b' ' | b'\t' | b'\n' | b'\r');
            let followed_ok = matches!(bytes.get(i + 5), Some(b' ' | b'\t' | b'\n'));
            if preceded_ok && followed_ok {
                let stmt_end = stripped[i..]
                    .find(';')
                    .map(|p| i + p)
                    .unwrap_or(stripped.len());
                let body = &stripped[i + 5..stmt_end];
                parse_mount_body(body.trim(), current_module, &mut edges);
                i = stmt_end + 1;
                continue;
            }
        }
        i += 1;
    }
    edges
}

/// Parse the body of a `mount` statement: everything between `mount`
/// and `;`, with leading/trailing whitespace already stripped.
///
/// `current_module` is used to resolve relative-leading-dot imports
/// (`public mount .submodule.{Item}` inside `core/foo/mod.vr` resolves
/// to `core.foo.submodule.Item`). Without this, the relative form
/// drops information and produces bogus root-level edges.
/// Record an edge for every DOTTED cross-module CALL (A165, second gap).
///
/// The dep-graph was built from `mount` statements alone, and `core/` makes
/// 185 calls that name their target inline instead:
///
/// ```text
/// super.darwin.libsystem.safe_getentropy(raw, chunk)?;   // sys/common.vr
/// core.sys.common.random_bytes(buf)                      // id/uuid.vr
/// ```
///
/// 83 of those name a module no `mount` in the same file covers, so the
/// dependency existed in the code and not in the graph. The graph decides
/// which modules the bake MERGES; an unmerged callee leaves its stage-3
/// stub unresolved at run time, which is how `Uuid.new_v4()` came to panic
/// with `stub to 'safe_getentropy' never resolved` (A164).
///
/// Deliberately conservative: only `super.` and `core.`-rooted paths with at
/// least two segments before the function name, and the LAST segment (the
/// function) is dropped — what is recorded is the module that owns it. A
/// candidate that names no real module is discarded downstream, the same way
/// `parse_mount_body`'s nested leaves are.
fn extract_dotted_call_edges(src: &str, current_module: &str, edges: &mut Edges) {
    let stripped = strip_comments(src);
    let bytes = stripped.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        // BYTE slices, not `&str[i..]`: `core/` is full of non-ASCII in
        // comments and string literals, and slicing a str at a byte that
        // is not a char boundary PANICS. The first version did exactly
        // that and took the build script down at `'Â'`. `strip_comments`
        // removes comment text but not literals.
        let head_len = if bytes[i..].starts_with(b"super.") {
            6
        } else if bytes[i..].starts_with(b"core.") {
            5
        } else {
            i += 1;
            continue;
        };
        // Must start on a token boundary.
        if i > 0 {
            let prev = bytes[i - 1];
            if prev.is_ascii_alphanumeric() || prev == b'_' || prev == b'.' {
                i += 1;
                continue;
            }
        }
        // Walk the dotted path.
        let start = i;
        // The root's dot is already consumed. One further dot is enough:
        // core.io.read_text() targets module core.io, but core.read() has
        // no intervening module. Require nonempty segments on both sides.
        let mut j = i + head_len;
        let mut segment_start = j;
        let mut last_dot = None;
        while j < bytes.len() {
            let c = bytes[j];
            if c.is_ascii_alphanumeric() || c == b'_' {
                j += 1;
            } else if c == b'.' && j > segment_start {
                last_dot = Some(j);
                j += 1;
                segment_start = j;
            } else {
                break;
            }
        }
        // A call: the path is immediately followed by `(`.
        let is_call = bytes.get(j) == Some(&b'(');
        if is_call
            && j > segment_start
            && let Some(last_dot) = last_dot
            && let Ok(module_part) = std::str::from_utf8(&bytes[start..last_dot])
            && let Ok(whole) = std::str::from_utf8(&bytes[start..j])
        {
            // TWO LISTS, TWO GRANULARITIES, and the difference is the
            // whole point of the second one.
            //
            // `path` keeps the MODULE, which is what A165 added and what
            // the bake's merge closure reads; removing it there would
            // un-merge the callee again.
            //
            // `call` keeps the WHOLE dotted name, function segment and
            // all, because the archive loader's per-function filter
            // accepts a FULLY-QUALIFIED name (arm 1) without touching
            // the module — whereas naming the module puts it in the
            // wanted set, where `is_wholesale_module_mount` registers
            // every function it declares. Measured: with modules,
            // `hello world` took over six minutes against 1.7 seconds.
            edges.call.push(resolve_path(whole, current_module));
            edges.path.push(resolve_path(module_part, current_module));
        }
        i = j.max(start + 1);
    }
}

fn parse_mount_body(body: &str, current_module: &str, edges: &mut Edges) {
    // Drop any trailing `as Alias` clause — doesn't affect dep edges.
    let body = match body.find(" as ") {
        Some(p) => &body[..p],
        None => body,
    }
    .trim();

    if body.starts_with("./") || body.starts_with("../") {
        // Relative file mount — not a stdlib dependency.
        return;
    }

    if let Some(brace_open) = body.find('{') {
        // Nested mount: prefix.{a, b, c, …}
        let prefix_raw = body[..brace_open].trim_end_matches('.').trim();
        let prefix_path = resolve_path(prefix_raw, current_module);
        let inner = &body[brace_open + 1..];
        let close = inner.rfind('}').unwrap_or(inner.len());
        let leaves = &inner[..close];
        for leaf in split_top_level_commas(leaves) {
            let leaf = leaf.trim();
            if leaf.is_empty() {
                continue;
            }
            // The leaf may itself be a nested expression — strip aliases
            // and brace groups.
            let leaf_head = leaf.split_whitespace().next().unwrap_or("");
            let leaf_head = leaf_head.split('{').next().unwrap_or(leaf_head);
            if leaf_head == "*" {
                // mount p.{*} — equivalent to glob on prefix
                edges.glob.push(prefix_path.clone());
            } else if !leaf_head.is_empty() {
                // The leaf may be a sub-module *or* an item — we record it
                // as a candidate module path; the runtime resolver will
                // discard non-existent module candidates.
                let candidate = format!("{}.{}", prefix_path, leaf_head);
                edges.nested.push(candidate);
                // Also record the prefix itself — it's the module that
                // owns the items.
                edges.nested.push(prefix_path.clone());
            }
        }
    } else if let Some(p) = body.strip_suffix(".*") {
        let resolved = resolve_path(p, current_module);
        // Suppress prelude-style globs.
        //

        // `mount core.*;` is the canonical "import the implicit prelude"
        // pattern in stdlib + user code (~1019 occurrences). The
        // compiler always preloads the prelude subset, so emitting an
        // explicit edge here would expand to *every* stdlib module and
        // defeat reachability pruning entirely. Identifiers actually
        // referenced via the prelude are resolved by the existing
        // late-resolution path during type-check.
        if !is_prelude_glob(&resolved) {
            edges.glob.push(resolved);
        }
    } else {
        // Plain `mount path`. The path may name a module OR an item
        // within a module — record both the path and its parent.
        let p = resolve_path(body, current_module);
        edges.path.push(p.clone());
        if let Some(dot) = p.rfind('.') {
            edges.path.push(p[..dot].to_string());
        }
    }
}

/// Resolve a possibly-relative mount path to its absolute module path.
///
/// `public mount .list.List` inside `core/collections/mod.vr` (current
/// module = `core.collections`) resolves to `core.collections.list.List`.
/// `public mount super.base.X` inside `core/mod.vr` (current = `core`)
/// resolves to `core.base.X` (the `super` form is rewritten the same
/// way; pragma-level `super` refers to the same crate root).
///
/// Absolute paths (no leading `.` and no `super.`) pass through
/// unchanged.
fn resolve_path(raw: &str, current_module: &str) -> String {
    let trimmed = raw.trim();
    if let Some(rest) = trimmed.strip_prefix('.') {
        let rest = rest.trim_start_matches('.');
        if rest.is_empty() {
            return current_module.to_string();
        }
        if current_module.is_empty() {
            return rest.to_string();
        }
        return format!("{}.{}", current_module, rest);
    }
    // `super.X` IS THE PARENT MODULE, NOT THE CRATE ROOT (A165).
    //
    // This returned `core.<rest>` and said so in a comment --
    // "`super` refers to the crate root in stdlib headers". The language
    // means the enclosing module's parent, and the two agree only at depth
    // one. Measured 2026-09-13 by resolving every `mount super.` in
    // `core/` both ways and asking which target exists on disk: 23 of 594
    // resolve under the root rule, 571 do not. `core/net/tcp.vr`'s
    // `mount super.addr.{...}` is `core.net.addr`; `core/async/task.vr`'s
    // `super.poll` / `super.waker` / `super.future` are all `core.async.*`.
    //
    // Those 571 edges named modules that do not exist, so the dependency
    // they record was dropped -- and the dep-graph decides which modules
    // the bake MERGES, which decides which archive names get indexed,
    // which is why `Uuid.new_v4()` died on an unresolved `safe_getentropy`
    // stub (A164).
    //
    // A module at depth one keeps its old answer: the parent of
    // `core.foo` is `core`, which is what the root rule gave.
    if let Some(rest) = trimmed.strip_prefix("super.") {
        let parent = match current_module.rsplit_once('.') {
            Some((head, _)) => head,
            None => current_module,
        };
        let parent = if parent.is_empty() { "core" } else { parent };
        return format!("{}.{}", parent, rest);
    }
    if trimmed == "super" {
        let parent = match current_module.rsplit_once('.') {
            Some((head, _)) => head,
            None => current_module,
        };
        return if parent.is_empty() {
            "core".to_string()
        } else {
            parent.to_string()
        };
    }
    trimmed.to_string()
}

/// Split a comma-separated list while respecting brace/paren nesting.
fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut start = 0usize;
    let bytes = s.as_bytes();
    for (i, &c) in bytes.iter().enumerate() {
        match c {
            b'{' | b'(' | b'[' => depth += 1,
            b'}' | b')' | b']' => depth -= 1,
            b',' if depth == 0 => {
                out.push(&s[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    if start < s.len() {
        out.push(&s[start..]);
    }
    out
}

/// Whether a glob path should be treated as the implicit prelude (and
/// therefore NOT emitted as a graph edge — see `parse_mount_body`).
///
/// Three forms are recognised:
///  * `core` — `mount core.*` from user code
///  * `super` — `mount super.*` from inside a stdlib module
///  * the empty string — defensive guard; `mount .*;` would be
///  malformed but should not crash the scanner.
fn is_prelude_glob(p: &str) -> bool {
    matches!(p, "core" | "super" | "")
}

pub(crate) fn build_dep_graph(files: &[(String, Vec<u8>)]) -> (Vec<u8>, usize) {
    // Build module path → edges
    let mut entries: Vec<(String, Edges)> = Vec::with_capacity(files.len());
    for (rel, bytes) in files {
        let module = file_to_module(rel);
        let src = std::str::from_utf8(bytes).unwrap_or("");
        let mut edges = extract_mounts(src, &module);
        extract_dotted_call_edges(src, &module, &mut edges);
        entries.push((module, edges));
    }
    // Sort for deterministic on-disk layout
    entries.sort_by(|a, b| a.0.cmp(&b.0));

    let mut out = Vec::with_capacity(64 * 1024);
    let module_count: u32 = entries.len().try_into().expect("too many modules for u32");
    out.extend_from_slice(&module_count.to_le_bytes());

    let mut edge_count = 0usize;
    for (module, edges) in &entries {
        write_str(&mut out, module);
        let total = edges.path.len() + edges.glob.len() + edges.nested.len() + edges.call.len();
        let total: u16 = total.try_into().expect("module has too many dependency edges");
        edge_count += usize::from(total);
        out.extend_from_slice(&total.to_le_bytes());
        for p in &edges.path {
            out.push(EDGE_PATH);
            write_str(&mut out, p);
        }
        for p in &edges.glob {
            out.push(EDGE_GLOB);
            write_str(&mut out, p);
        }
        for p in &edges.call {
            out.push(EDGE_CALL);
            write_str(&mut out, p);
        }
        for p in &edges.nested {
            out.push(EDGE_NESTED);
            write_str(&mut out, p);
        }
    }
    (out, edge_count)
}

/// #102 — Extract the prelude seed module-paths from `core/mod.vr`.
///
/// The prelude consists of every `public mount super.X.{…}` (or
/// `mount super.X.{…}`) declaration in `core/mod.vr`; the targets
/// are auto-imported into every user compilation via the
/// re-export chain.  Pre-fix this scan ran at runtime against
/// `embedded_stdlib`; post-fix it runs once at build time and the
/// result is embedded as a tiny newline-separated text artefact.
///
/// Mirror of `stdlib_reachability::extract_prelude_paths` —
/// intentional duplication to avoid pulling the runtime crate
/// into the build script.  Drift contract: pin tests in
/// `stdlib_reachability` validate the runtime decoder against
/// representative inputs; the build-time scanner follows the
/// same conventions.
fn build_prelude_seeds(files: &[(String, Vec<u8>)]) -> Vec<String> {
    // Find `core/mod.vr` (or just `mod.vr` if we're rooted at core/).
    let core_mod = files.iter().find_map(|(rel, bytes)| {
        if rel == "mod.vr" || rel == "core/mod.vr" {
            std::str::from_utf8(bytes).ok()
        } else {
            None
        }
    });
    let src = match core_mod {
        Some(s) => s,
        None => return Vec::new(),
    };

    // Strip line + block comments so commented-out `// public mount
    // super.foo;` declarations don't seed the prelude.
    let stripped = strip_vr_comments(src);
    let mut out: Vec<String> = Vec::new();
    let mut cursor = 0usize;
    let bytes = stripped.as_bytes();

    while cursor < bytes.len() {
        let Some(rel) = stripped[cursor..].find("mount") else {
            break;
        };
        let kw_pos = cursor + rel;
        let preceded_ok = kw_pos == 0
            || matches!(bytes[kw_pos - 1], b' ' | b'\t' | b'\n' | b'\r');
        let followed_ok = matches!(bytes.get(kw_pos + 5), Some(b' ' | b'\t' | b'\n'));
        if !preceded_ok || !followed_ok {
            cursor = kw_pos + 5;
            continue;
        }
        let stmt_end = stripped[kw_pos..]
            .find(';')
            .map(|p| kw_pos + p)
            .unwrap_or(stripped.len());
        let body = stripped[kw_pos + 5..stmt_end].trim();
        cursor = stmt_end + 1;

        if !body.starts_with("super.") && body != "super" {
            continue;
        }
        let rewritten = body.replacen("super", "core", 1);
        accumulate_prelude_paths(&rewritten, &mut out);
    }

    // De-duplicate while preserving order.
    let mut seen = std::collections::HashSet::new();
    out.retain(|p| seen.insert(p.clone()));
    out.sort();
    out
}

fn accumulate_prelude_paths(body: &str, out: &mut Vec<String>) {
    let body = match body.find(" as ") {
        Some(p) => &body[..p],
        None => body,
    }
    .trim();

    if let Some(brace_open) = body.find('{') {
        let prefix = body[..brace_open].trim_end_matches('.').trim();
        out.push(prefix.to_string());
        let inner = &body[brace_open + 1..];
        let close = inner.rfind('}').unwrap_or(inner.len());
        let leaves = &inner[..close];
        for leaf in leaves.split(',') {
            let leaf = leaf.trim();
            if leaf.is_empty() {
                continue;
            }
            let leaf_head = leaf.split_whitespace().next().unwrap_or("");
            let leaf_head = leaf_head.split('{').next().unwrap_or(leaf_head);
            if leaf_head == "*" || leaf_head.is_empty() {
                continue;
            }
            out.push(format!("{}.{}", prefix, leaf_head));
        }
    } else if let Some(p) = body.strip_suffix(".*") {
        out.push(p.trim().to_string());
    } else {
        out.push(body.trim().to_string());
    }
}

/// Strip `//` line comments and `/* */` block comments from .vr
/// source while preserving string literals.  Used by the prelude-
/// seed scanner to avoid commented-out `mount` directives.
fn strip_vr_comments(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    let bytes = src.as_bytes();
    let mut i = 0;
    let mut in_str: Option<u8> = None; // ' or "
    while i < bytes.len() {
        if let Some(q) = in_str {
            out.push(bytes[i] as char);
            if bytes[i] == q && (i == 0 || bytes[i - 1] != b'\\') {
                in_str = None;
            }
            i += 1;
            continue;
        }
        if bytes[i] == b'"' || bytes[i] == b'\'' {
            in_str = Some(bytes[i]);
            out.push(bytes[i] as char);
            i += 1;
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            // Skip to newline (preserve newline so line counting stays).
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                if bytes[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            if i + 1 < bytes.len() {
                i += 2; // skip closing */
            }
            continue;
        }
        out.push(bytes[i] as char);
        i += 1;
    }
    out
}

fn write_str(out: &mut Vec<u8>, s: &str) {
    let len: u16 = s.len().try_into().expect("path too long for u16");
    out.extend_from_slice(&len.to_le_bytes());
    out.extend_from_slice(s.as_bytes());
}

// === Runtime-gated module filter (task #44) ============================
//
// Standalone mirror of `crate::module_utils::runtime_gated_modules` — the
// two MUST stay in lockstep so the embedded source archive (this file) and
// the VBC-compilation walk (`core_compiler::discover_modules`) drop exactly
// the same set of files.  Build scripts cannot `use` crate code, so the
// logic is duplicated here (same pattern as `file_to_module`, which mirrors
// `stdlib_index::file_path_to_module_path`).
//
// Only `runtime = "embedded"` / `"none"` module declarations are filtered;
// `target_os` / `target_arch` gates are kept for cross-target codegen.
const DEFAULT_EXCLUDED_RUNTIMES: [&str; 2] = ["embedded", "none"];

#[derive(Default)]
struct RuntimeGatedFiles {
    files: std::collections::HashSet<String>,
    dirs: Vec<String>,
}

impl RuntimeGatedFiles {
    fn excludes(&self, rel_path: &str) -> bool {
        self.files.contains(rel_path)
            || self.dirs.iter().any(|d| rel_path.starts_with(d.as_str()))
    }
    fn is_empty(&self) -> bool {
        self.files.is_empty() && self.dirs.is_empty()
    }
    fn excluded_paths(&self) -> Vec<String> {
        let mut v: Vec<String> = self.files.iter().cloned().collect();
        v.extend(self.dirs.iter().cloned());
        v.sort();
        v.dedup();
        v
    }
}

fn runtime_gated_module_files(core_root: &Path) -> RuntimeGatedFiles {
    let mut out = RuntimeGatedFiles::default();
    collect_runtime_gates(core_root, core_root, &mut out);
    out
}

fn collect_runtime_gates(core_root: &Path, dir: &Path, out: &mut RuntimeGatedFiles) {
    let entries = match fs::read_dir(dir) {
        Ok(e) => e,
        Err(_) => return,
    };
    for entry in entries.flatten() {
        let path = entry.path();
        let name = entry.file_name().to_string_lossy().to_string();
        if path.is_dir() {
            if name.starts_with('.') || name.starts_with('_') || name == "target" {
                continue;
            }
            collect_runtime_gates(core_root, &path, out);
        } else if name == "mod.vr"
            && let Ok(content) = fs::read_to_string(&path) {
                let rel_dir = dir
                    .strip_prefix(core_root)
                    .ok()
                    .map(|p| p.to_string_lossy().replace('\\', "/"))
                    .unwrap_or_default();
                scan_mod_vr_runtime_gates(&content, &rel_dir, out);
            }
    }
}

fn scan_mod_vr_runtime_gates(content: &str, rel_dir: &str, out: &mut RuntimeGatedFiles) {
    let mut pending_gate = false;
    for line in content.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with("//") {
            continue;
        }
        if let Some(value) = parse_runtime_cfg_value(trimmed) {
            pending_gate = DEFAULT_EXCLUDED_RUNTIMES.contains(&value.as_str());
            continue;
        }
        if pending_gate
            && let Some(name) = parse_module_decl_name(trimmed) {
                let base = if rel_dir.is_empty() {
                    name
                } else {
                    format!("{}/{}", rel_dir, name)
                };
                out.files.insert(format!("{}.vr", base));
                out.dirs.push(format!("{}/", base));
            }
        pending_gate = false;
    }
}

fn parse_runtime_cfg_value(trimmed: &str) -> Option<String> {
    let inner = trimmed.strip_prefix("@cfg(")?.strip_suffix(')')?;
    let rest = inner.trim().strip_prefix("runtime")?.trim();
    let rest = rest.strip_prefix('=')?.trim();
    Some(rest.trim_matches('"').to_string())
}

fn parse_module_decl_name(trimmed: &str) -> Option<String> {
    let rest = trimmed.strip_prefix("public ").unwrap_or(trimmed).trim_start();
    let rest = rest.strip_prefix("module ")?;
    if !rest.contains(';') || rest.trim_start().starts_with('{') {
        return None;
    }
    let head = rest
        .split(&['{', ';', '/', ' ', '\t'][..])
        .next()
        .unwrap_or("")
        .trim();
    if head.is_empty() {
        None
    } else {
        Some(head.to_string())
    }
}



fn build_archive(
    files: &[(String, Vec<u8>)],
) -> (Vec<u8>, verum_common::Text, Option<std::ops::Range<usize>>) {
    let mut archive = Vec::new();
    let file_count: u32 = files
        .len()
        .try_into()
        .expect("too many stdlib files to fit in u32");

    // Header: file count
    archive.extend_from_slice(&file_count.to_le_bytes());

    // Calculate data section offset using checked arithmetic to prevent overflow.
    // path.len() is cast safely via try_into, and the sum uses checked_add.
    let mut index_size = 0u32;
    for (path, _) in files {
        let path_len: u32 = path
            .len()
            .try_into()
            .unwrap_or_else(|_| panic!("stdlib path too long: {}", path));
        // 2 (path_len field) + path bytes + 4 (offset) + 4 (content_len)
        let entry_size = 2u32
            .checked_add(path_len)
            .and_then(|s| s.checked_add(4 + 4))
            .expect("stdlib archive index entry too large");
        index_size = index_size
            .checked_add(entry_size)
            .expect("stdlib archive index too large");
    }
    let data_offset = 4u32
        .checked_add(index_size)
        .expect("stdlib archive header + index too large"); // after header + index

    // Build index and data
    let mut data_section = Vec::new();
    let mut index_section = Vec::new();
    let mut paths = verum_common::Text::new();
    let mut protocols = None;

    for (path, content) in files {
        let data_section_len: u32 = data_section
            .len()
            .try_into()
            .expect("stdlib archive data section too large");
        let content_offset = data_offset
            .checked_add(data_section_len)
            .expect("stdlib archive content offset overflow");
        let content_len: u32 = content
            .len()
            .try_into()
            .expect("stdlib file content too large");

        // Append each path at the same point as its archive entry. A file
        // name may contain newlines, but cannot contain a NUL on any host.
        write_str(&mut index_section, path);
        index_section.extend_from_slice(&content_offset.to_le_bytes());
        index_section.extend_from_slice(&content_len.to_le_bytes());
        paths.push_str(path);
        paths.push('\0');
        if path == "base/protocols.vr" {
            let start = content_offset as usize;
            let end = start
                .checked_add(content.len())
                .expect("protocol range overflow");
            assert!(
                protocols.replace(start..end).is_none(),
                "duplicate protocol source path"
            );
        }

        // Data
        data_section.extend_from_slice(content);
    }

    archive.extend_from_slice(&index_section);
    archive.extend_from_slice(&data_section);
    (archive, paths, protocols)
}

/// Every frame comes from the same filtered byte stream. Only numeric
/// offsets, lengths and digests are emitted outside the archive.
fn compress_sources(
    archive: &[u8],
    protocols: Option<std::ops::Range<usize>>,
    descriptor: &Path,
) -> std::io::Result<verum_common::List<u8>> {
    let Some(range) = protocols else {
        fs::write(descriptor, "None")?;
        return zstd::encode_all(archive, 19).map(Into::into);
    };
    let source = &archive[range.clone()];
    let mut compressed = zstd::encode_all(&archive[..range.start], 19)?;
    let start = compressed.len();
    zstd::stream::copy_encode(source, &mut compressed, 19)?;
    let end = compressed.len();
    let frame_hash = blake3::hash(&compressed[start..end]);
    let source_hash = blake3::hash(source);
    fs::write(
        descriptor,
        format!(
            "Some(ProtocolFrame {{ start: {start}, end: {end}, size: {}, frame_hash: {:?}, source_hash: {:?} }})",
            source.len(),
            frame_hash.as_bytes(),
            source_hash.as_bytes(),
        ),
    )?;
    if range.end < archive.len() {
        zstd::stream::copy_encode(&archive[range.end..], &mut compressed, 19)?;
    }
    Ok(compressed.into())
}

// =============================================================================
// Symbol manifest extraction (#102)
// =============================================================================
//

// Archive layout:
//  [module_count: u32]
//  per module:
//  [path_len: u16] [path: utf8]
//  [symbol_count: u16]
//  per symbol:
//  [kind: u8] // 0=type, 1=fn, 2=const, 3=theorem, 4=axiom, 5=lemma, 6=protocol
//  [visibility: u8] // 0=private, 1=public
//  [name_len: u16] [name: utf8]
//

// Consumed at runtime by `verum_compiler::stdlib_symbol_manifest`.

const SYM_TYPE: u8 = 0;
const SYM_FN: u8 = 1;
const SYM_CONST: u8 = 2;
const SYM_THEOREM: u8 = 3;
const SYM_AXIOM: u8 = 4;
const SYM_LEMMA: u8 = 5;
const SYM_PROTOCOL: u8 = 6;

const VIS_PRIVATE: u8 = 0;
const VIS_PUBLIC: u8 = 1;

#[derive(Debug, Clone)]
struct Symbol {
    kind: u8,
    visibility: u8,
    name: String,
}

/// Scan a stdlib source for top-level declarations.
///
/// Recognises the seven canonical declaration shapes in the Verum
/// grammar: `type X is`, `fn Y`, `const Z`, `theorem W`, `axiom A`,
/// `lemma L`, `protocol P` (the last via `type X is protocol`).
/// Visibility is taken from the leading `public ` modifier.
///
/// Comment-aware (line + block comments stripped). String-literal-aware
/// (skips `"..."` content). Multi-line declarations handled by reading
/// only the first line of each declaration — sufficient because the
/// declaration head (kind + name) always appears in the first line of
/// a Verum top-level item.
fn extract_symbols(src: &str) -> Vec<Symbol> {
    let stripped = strip_comments(src);
    let mut out = Vec::new();
    for line in stripped.lines() {
        let trimmed = line.trim_start();
        if trimmed.is_empty() {
            continue;
        }

        let (rest, vis) = if let Some(r) = trimmed.strip_prefix("public ") {
            (r.trim_start(), VIS_PUBLIC)
        } else {
            (trimmed, VIS_PRIVATE)
        };

        // Recognise each declaration head. Order matters because
        // `theorem` and `type` start with `t` — we match the longer
        // keyword first.
        if let Some(name) = parse_decl_head(rest, "protocol") {
            out.push(Symbol {
                kind: SYM_PROTOCOL,
                visibility: vis,
                name,
            });
        } else if let Some(name) = parse_type_decl_head(rest) {
            // `type X is protocol { ... }` is the canonical Verum
            // protocol-declaration shape (the bare `protocol X` form is
            // rare). When we detect it, emit BOTH a Type and a
            // Protocol symbol — the type-checker treats protocols as
            // bound type names too, so dual-classification matches the
            // language semantics.
            let is_protocol = rest
                .strip_prefix("type ")
                .map(|tail| {
                    let after_name =
                        tail.trim_start_matches(|c: char| c.is_alphanumeric() || c == '_');
                    after_name
                        .trim_start()
                        .strip_prefix("is")
                        .map(|after_is| after_is.trim_start().starts_with("protocol"))
                        .unwrap_or(false)
                })
                .unwrap_or(false);
            if is_protocol {
                out.push(Symbol {
                    kind: SYM_PROTOCOL,
                    visibility: vis,
                    name: name.clone(),
                });
            }
            out.push(Symbol {
                kind: SYM_TYPE,
                visibility: vis,
                name,
            });
        } else if let Some(name) = parse_decl_head(rest, "theorem") {
            out.push(Symbol {
                kind: SYM_THEOREM,
                visibility: vis,
                name,
            });
        } else if let Some(name) = parse_decl_head(rest, "axiom") {
            out.push(Symbol {
                kind: SYM_AXIOM,
                visibility: vis,
                name,
            });
        } else if let Some(name) = parse_decl_head(rest, "lemma") {
            out.push(Symbol {
                kind: SYM_LEMMA,
                visibility: vis,
                name,
            });
        } else if let Some(name) = parse_decl_head(rest, "fn") {
            out.push(Symbol {
                kind: SYM_FN,
                visibility: vis,
                name,
            });
        } else if let Some(name) = parse_decl_head(rest, "async fn") {
            out.push(Symbol {
                kind: SYM_FN,
                visibility: vis,
                name,
            });
        } else if let Some(name) = parse_decl_head(rest, "const") {
            out.push(Symbol {
                kind: SYM_CONST,
                visibility: vis,
                name,
            });
        }
    }
    out
}

/// `type X is { ... }` — `type` head, then `X` name, then `is`.
/// Distinguishes from `typedef` style by requiring whitespace after
/// `type`. Special-cases `type X is protocol` to also surface as a
/// `Protocol` symbol — this is a single-statement two-symbol case.
fn parse_type_decl_head(line: &str) -> Option<String> {
    let after = line.strip_prefix("type ")?;
    extract_ident(after)
}

/// Generic decl head parser: `<keyword> <name>...` returns the name.
fn parse_decl_head(line: &str, keyword: &str) -> Option<String> {
    let after = line.strip_prefix(keyword)?;
    if !after.starts_with(' ') && !after.starts_with('\t') {
        return None;
    }
    extract_ident(after.trim_start())
}

fn extract_ident(s: &str) -> Option<String> {
    let mut end = 0usize;
    for (i, ch) in s.char_indices() {
        if ch.is_alphanumeric() || ch == '_' {
            end = i + ch.len_utf8();
        } else if i == 0 {
            return None;
        } else {
            break;
        }
    }
    if end == 0 {
        return None;
    }
    let name = &s[..end];
    if name.is_empty() {
        None
    } else {
        Some(name.to_string())
    }
}

fn build_symbol_manifest(files: &[(String, Vec<u8>)]) -> Vec<u8> {
    let mut entries: Vec<(String, Vec<Symbol>)> = Vec::with_capacity(files.len());
    for (rel, bytes) in files {
        let module = file_to_module(rel);
        let src = std::str::from_utf8(bytes).unwrap_or("");
        let syms = extract_symbols(src);
        entries.push((module, syms));
    }
    entries.sort_by(|a, b| a.0.cmp(&b.0));

    let mut out = Vec::with_capacity(64 * 1024);
    let module_count: u32 = entries.len().try_into().expect("too many modules for u32");
    out.extend_from_slice(&module_count.to_le_bytes());

    for (module, syms) in &entries {
        write_str(&mut out, module);
        let count: u16 = syms.len().try_into().expect("module has too many symbols");
        out.extend_from_slice(&count.to_le_bytes());
        for s in syms {
            out.push(s.kind);
            out.push(s.visibility);
            write_str(&mut out, &s.name);
        }
    }
    out
}

fn symbol_count(files: &[(String, Vec<u8>)]) -> usize {
    let mut total = 0;
    for (_, bytes) in files {
        let src = std::str::from_utf8(bytes).unwrap_or("");
        total += extract_symbols(src).len();
    }
    total
}

/// Schema version string mixed into the precompile cache key
/// alongside the source hash.  **Bump this any time the wire format
/// of `verum_vbc::module::FunctionDescriptor`,
/// `verum_vbc::types::TypeDescriptor`, or
/// `verum_types::core_metadata::CoreMetadata` changes** — without a
/// bump, the build cache keeps a stale `.vbca`/`.core_metadata` and
/// every downstream binary fails to decode the embedded artefacts at
/// startup with a misleading bincode error (e.g. "invalid u8 while
/// decoding bool, expected 0 or 1, found 16").
///
/// The cache key covers the schema, curated compiler/metadata producer
/// sources and core files. A change to any of these inputs invalidates
/// the cached bake.  Format: free-form ASCII;
/// readable strings make `git log` of this constant tell the story.
pub(crate) const PRECOMPILE_SCHEMA_VERSION: &str =
    // v60: VBC2.32/CoreMetadata4 retain declaration-owned lexical type bindings.
    // v59: VBC2.31 carries complete typed nominal declarations.
    // v58: VBC2.30 and CoreMetadata2 preserve body-free universe signatures.
    // v57: VBC2.29 adds typed destruction; closures retain declaration evidence.
    // v56: VBC2.27 retains source result facts across declaration/archive boundaries.
    // v55: VBC2.26 adds declaration-based resource queries with generic witnesses.
    // v54: VBC2.25 and metadata carry complete declared field visibility.
    // Missing legacy policy is Unknown; bincode sidecars must be rebuilt.
    // v53: VBC2.24 carries source body presence; a legacy RetV stub cannot
    // establish declaration authority, even under an explicit stale fallback.
    // v52: source-owned semantic formal parameters require the VBC2.23 tail.
    // v50: List storage access opcodes require VBC2.21, including the v20 receipt tail.
    // Do not reuse a last-good archive with only the previous memory family.
    // v47: declaration-owned resource discipline changes VBC and bincode metadata.
    // Old sidecars must be rebuilt; serde defaults do not version a bincode struct.
    // v46: the sidecar gained `statics` — module-level `public static`
    // declarations, which had no channel at all and so did not appear in
    // any module surface (T1088). Same reasoning as v45: the curated file
    // list mixed into the cache key does not include precompile.rs, so the
    // new scanner is invisible to the cache and the field would stay empty
    // behind a "precompile cache HIT".
    //
    // v45: the sidecar gained `blanket_impls` and `associated_types`
    // bounds, both written by source walks in `precompile.rs`. The
    // curated file list mixed into the key does NOT include
    // precompile.rs, so editing a scanner there is invisible to the
    // cache — measured: the scan was added, the build reported
    // "precompile cache HIT", and the new field stayed empty while the
    // reader had nothing to read. Bumping here is what invalidates it.
    // v61: retain source parameter kinds for mixed type/meta protocols.
    // v62: VBC2.33 and CoreMetadata5 preserve declared protocol method dispatch.
    // v115: CoreMetadata47 carries declaration-bound destructive reads.
    // v116: VBC 2.147 carries bounded integer operands and preserves
    // runtime forward borrows. A stale bake can lack both contracts.
    // v117: CoreMetadata49 carries archive-bound receiver field projections.
    // v118: CoreMetadata50 deduplicates descriptor tables and encodes source
    // signatures as depth-bounded binary payloads (M2C-5 / T5591).
    // v119: VRMETA2\0 sharded demand-loaded metadata with per-shard zstd +
    // BLAKE3 integrity and zero-copy `.rodata` embedding (M4A / T5584).
    // v120: VBC 2.155 preserves GPU-only declarations. Earlier members
    // lost the partition, so even a last-good archive must be rebuilt.
    // v121: function signatures in VBC 2.156 use checked, table-local references.
    // An archive of earlier members cannot be reused, even on bake failure.
    // v122: VBC 2.157 stores bounded binary implementation declarations.
    // v123: the standard hasher now emits ArithExtended.FxHashBytes.
    // v124: Text.push_str uses TextExtended.AppendReserved in VBC 2.159.
    // v125: bytes_find_byte and bytes_cmp use MemExtended 0x38/0x39 in VBC 2.160.
    // v126: list_storage_transfer uses MemExtended 0x3A in VBC 2.161.
    // v127: map_storage_probe_hash uses MemExtended 0x3B in VBC 2.162.
    "v127-map-probe-hash-vbc2.162-vrmeta2-v51";

/// T3: blake3 hash of every `core/**/*.vr` file's content, sorted
/// by relative path, mixed with [`PRECOMPILE_SCHEMA_VERSION`].
/// Stable across runs (sorted iteration), so two build script
/// invocations on the same `core/` produce the same hex digest.
/// Derive the active cargo target root from `OUT_DIR`.
///
/// `OUT_DIR` has the shape
/// `<target_root>[/<triple>]/<profile>/build/<pkg-hash>/out`, so the
/// target root is the directory just above `<profile>`, stepping over
/// an optional `--target <triple>` directory. Returns `None` when the
/// shape is unrecognised; callers fall back to `<project_root>/target`.
///
/// This isolates the precompiled-stdlib archive per target dir: a build
/// with a custom `CARGO_TARGET_DIR` gets its own archive instead of
/// racing on the shared workspace `target/`. For the default build the
/// result is exactly `<project_root>/target` (verified: `build` sits at
/// `.../target/<profile>/build/...`, so the dir above `<profile>` is
/// `.../target`).
fn derive_target_root(out_dir: &str) -> Option<std::path::PathBuf> {
    // An explicit CARGO_TARGET_DIR IS the target root — no heuristics.
    // The OUT_DIR walk below must not run for custom target dirs: its
    // triple step-over used to mis-classify a custom dir whose NAME
    // contains >=2 dashes (`/tmp/verum-net-target`) as a target-triple
    // component and return its PARENT (`/tmp`), silently landing every
    // isolated build's precompiled-stdlib in one shared directory —
    // exactly the cross-session clobbering this isolation exists to
    // prevent. Only absolute paths are honoured (cargo resolves a
    // relative CARGO_TARGET_DIR against the invocation cwd, which a
    // build script no longer observes).
    if let Ok(dir) = std::env::var("CARGO_TARGET_DIR") {
        let p = std::path::PathBuf::from(&dir);
        if p.is_absolute() {
            return Some(p);
        }
    }
    let comps: Vec<std::ffi::OsString> = Path::new(out_dir)
        .components()
        .map(|c| c.as_os_str().to_os_string())
        .collect();
    // Locate the cargo build-script dir component (`.../build/<pkg>/out`).
    let build_idx = comps.iter().rposition(|c| c == "build")?;
    // `build_idx - 1` is `<profile>`; everything strictly above it is
    // `<target_root>` or `<target_root>/<triple>`. Guard against underflow.
    if build_idx < 2 {
        return None;
    }
    let mut root = std::path::PathBuf::new();
    for c in &comps[..build_idx - 1] {
        root.push(c);
    }
    // Step over an optional target-triple directory (e.g.
    // `aarch64-apple-darwin`). Recognise a REAL triple by its leading
    // architecture token — dash-counting alone false-positives on
    // custom target-dir names like `verum-net-target`.
    if let Some(name) = root.file_name().and_then(|n| n.to_str())
        && name != "target"
        && is_target_triple_dir(name)
        && let Some(parent) = root.parent()
    {
        return Some(parent.to_path_buf());
    }
    Some(root)
}

/// `true` when a directory name looks like a rustc target triple
/// (`<arch>-<vendor>-<os>[-<abi>]`). The leading token must be a known
/// architecture — the dash count alone is not evidence (custom target
/// roots like `verum-net-target` carry two dashes).
fn is_target_triple_dir(name: &str) -> bool {
    if name.matches('-').count() < 2 {
        return false;
    }
    let arch = name.split('-').next().unwrap_or("");
    matches!(
        arch,
        "x86_64"
            | "i686"
            | "i586"
            | "aarch64"
            | "arm64"
            | "arm64e"
            | "arm64ec"
            | "arm"
            | "armv5te"
            | "armv6"
            | "armv7"
            | "armv7a"
            | "armv7s"
            | "armebv7r"
            | "thumbv6m"
            | "thumbv7em"
            | "thumbv7m"
            | "thumbv7neon"
            | "riscv32"
            | "riscv32i"
            | "riscv32imac"
            | "riscv32imc"
            | "riscv64"
            | "riscv64gc"
            | "riscv64imac"
            | "wasm32"
            | "wasm64"
            | "powerpc"
            | "powerpc64"
            | "powerpc64le"
            | "s390x"
            | "sparc"
            | "sparc64"
            | "sparcv9"
            | "loongarch64"
            | "mips"
            | "mips64"
            | "mips64el"
            | "mipsel"
            | "hexagon"
            | "bpfeb"
            | "bpfel"
    )
}

/// An explicit development override may relax freshness only. The target,
/// schema and all three payloads must still agree with a single receipt.
fn stale_stdlib_fallback_allowed() -> bool {
    std::env::var("VERUM_ALLOW_STALE_STDLIB").is_ok_and(|v| v != "0")
}
