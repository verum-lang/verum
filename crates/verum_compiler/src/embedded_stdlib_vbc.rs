//! Single process-wide runtime archive. A sidecar build admits the exact
//! byte pair attested during compilation before exposing either reader.
//! Only an embedded source bootstrap can have no precompiled runtime.

use std::sync::OnceLock;

use verum_vbc::archive::{VbcArchive, read_archive_from_file};
use verum_vbc::error::VbcResult;

#[cfg(feature = "stdlib-sidecar")]
mod sidecar;

/// The verified bake identity covers producer, target, source, SDK, archive,
/// metadata and symbol graph. This query does no I/O and does not admit data.
pub fn runtime_bake_identity() -> Option<&'static str> {
    option_env!("STDLIB_RUNTIME_RECEIPT_BLAKE3").filter(|value| !value.is_empty())
}

#[cfg(feature = "stdlib-sidecar")]
fn expected_sidecar_pair() -> (sidecar::Expected, sidecar::Expected) {
    let expected = |len: &str, hash: &str| sidecar::Expected {
        len: len.parse().expect("build-time runtime length"),
        digest: blake3::Hash::from_hex(hash).expect("build-time runtime digest"),
    };
    (
        expected(env!("STDLIB_RUNTIME_VBC_LEN"), env!("STDLIB_RUNTIME_VBC_BLAKE3")),
        expected(
            env!("STDLIB_RUNTIME_METADATA_LEN"),
            env!("STDLIB_RUNTIME_METADATA_BLAKE3"),
        ),
    )
}

#[cfg(feature = "stdlib-sidecar")]
fn format_sidecar_error(e: &std::io::Error) -> std::io::Error {
    std::io::Error::new(
        e.kind(),
        format!(
            "cannot load Verum stdlib for {} (bake {}): {e}. Reinstall the matching runtime package beside the executable.",
            env!("VERUM_BAKE_TARGET"),
            env!("STDLIB_RUNTIME_RECEIPT_BLAKE3"),
        ),
    )
}

#[cfg(feature = "stdlib-sidecar")]
fn installed() -> std::io::Result<&'static sidecar::Pack> {
    use sidecar::Pack;
    use std::io;
    static PACK: OnceLock<io::Result<Pack>> = OnceLock::new();
    PACK.get_or_init(|| {
        let exe = std::env::current_exe()?;
        if !exe.is_absolute() {
            return Err(io::Error::other("expected an absolute executable path"));
        }
        let (archive, metadata) = expected_sidecar_pair();
        Pack::open(&exe.canonicalize()?, archive, metadata)
    })
    .as_ref()
    .map_err(format_sidecar_error)
}

/// Fast metadata-only sidecar preflight (T6608): rejects missing, redirected,
/// non-regular, or wrong-length sidecar packs without reading or allocating
/// 40+ MiB before a verified cache hit or sibling-worker exec. Callers that
/// proceed to compile must call [`prepare_runtime`] for full BLAKE3 admission.
pub fn preflight_runtime() -> std::io::Result<()> {
    #[cfg(feature = "stdlib-sidecar")]
    {
        use std::io;
        let exe = std::env::current_exe().map_err(|e| format_sidecar_error(&e))?;
        if !exe.is_absolute() {
            return Err(format_sidecar_error(&io::Error::other(
                "expected an absolute executable path",
            )));
        }
        let canonical = exe.canonicalize().map_err(|e| format_sidecar_error(&e))?;
        let (archive, metadata) = expected_sidecar_pair();
        sidecar::Pack::preflight(&canonical, archive, metadata)
            .map_err(|e| format_sidecar_error(&e))?;
    }
    Ok(())
}

/// Admit the local runtime with full BLAKE3 verification before cold stdlib use.
/// Embedded releases and source bootstraps require no filesystem lookup.
/// Queries such as version and help need not prepare the runtime.
pub fn prepare_runtime() -> std::io::Result<()> {
    #[cfg(feature = "stdlib-sidecar")]
    installed()?;
    Ok(())
}

#[cfg(feature = "stdlib-sidecar")]
pub(crate) fn installed_metadata() -> &'static [u8] {
    installed()
        .unwrap_or_else(|e| panic!("{e}"))
        .metadata
        .as_slice()
}

#[cfg(feature = "stdlib-sidecar")]
fn runtime_bytes() -> &'static [u8] {
    installed()
        .unwrap_or_else(|e| panic!("{e}"))
        .archive
        .as_slice()
}

#[cfg(not(feature = "stdlib-sidecar"))]
fn runtime_bytes() -> &'static [u8] {
    include_bytes!(env!("STDLIB_RUNTIME_VBC_PATH"))
}

/// Parse the index once. The archive borrows immutable process storage
/// until the loader selects a member.
static RUNTIME_ARCHIVE: OnceLock<Option<VbcArchive>> = OnceLock::new();

/// Both cache tiers use the build-time digest. Using `embedded_size_bytes()`
/// avoids forcing 40+ MiB sidecar I/O during cache-key construction when
/// `STDLIB_RUNTIME_VBC_BLAKE3` is already baked at compile time (T6608).
pub(crate) fn embedded_archive_digest() -> Option<&'static blake3::Hash> {
    static DIGEST: OnceLock<blake3::Hash> = OnceLock::new();
    (embedded_size_bytes() != 0).then(|| {
        DIGEST.get_or_init(|| {
            if let Some(hex) = option_env!("STDLIB_RUNTIME_VBC_BLAKE3")
                && !hex.is_empty()
                && let Ok(parsed) = blake3::Hash::from_hex(hex)
            {
                return parsed;
            }
            blake3::hash(runtime_bytes())
        })
    })
}

/// Identity of the stdlib THIS process will actually execute against
/// (T0523) — a stable string suitable as a cache-key contributor:
///
/// * `emb:<blake3>` — digest of the embedded `.vbca` bytes (the normal
///   `verum run` path). Changes exactly when a rebuilt binary embeds a
///   different bake.
/// * `src:<blake3>` — when `VERUM_STDLIB_PATH` overrides the stdlib with
///   a source tree: a content hash over every `*.vr` file (sorted
///   relative path + content), so editing
///   ANY stdlib source changes the identity.
/// * `none` — no embedded archive and no override (legacy source path).
///
/// The script VBC cache folds this into its key; without it, a core/
/// edit silently reran bytecode compiled against the OLD stdlib and
/// reported green — the instrument-reports-unverified-success class.
pub fn resolved_stdlib_identity() -> String {
    if let Ok(root) = std::env::var("VERUM_STDLIB_PATH") {
        let root = std::path::PathBuf::from(root);
        if root.is_dir() {
            let mut files: Vec<std::path::PathBuf> = walkdir_vr(&root);
            files.sort();
            let mut hasher = blake3::Hasher::new();
            hasher.update(&(files.len() as u64).to_le_bytes());
            for f in &files {
                let rel = f.strip_prefix(&root).unwrap_or(f);
                let rel_s = rel.to_string_lossy();
                hasher.update(&(rel_s.len() as u64).to_le_bytes());
                hasher.update(rel_s.as_bytes());
                let content = std::fs::read(f).unwrap_or_default();
                hasher.update(&(content.len() as u64).to_le_bytes());
                hasher.update(&content);
            }
            return format!("src:{}", hasher.finalize().to_hex());
        }
    }
    match embedded_archive_digest() {
        Some(digest) => format!("emb:{}", digest.to_hex()),
        None => "none".to_string(),
    }
}

/// Minimal recursive `*.vr` walk (no external walkdir dependency).
fn walkdir_vr(root: &std::path::Path) -> Vec<std::path::PathBuf> {
    let mut out = Vec::new();
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else {
            continue;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().and_then(|e| e.to_str()) == Some("vr") {
                out.push(path);
            }
        }
    }
    out
}

/// Returns the admitted runtime VBC archive, or `None` when the
/// compiler binary was built without one (`target/precompiled-stdlib/
/// runtime.vbca` missing at build time).
///
/// Decoded once per process via `OnceLock`. Subsequent calls are
/// O(1) pointer reads.
pub fn get_runtime_archive() -> Option<&'static VbcArchive> {
    RUNTIME_ARCHIVE
        .get_or_init(|| {
            let bytes = runtime_bytes();
            if bytes.is_empty() {
                tracing::debug!(
                    target: "embedded_stdlib_vbc",
                    "no precompiled stdlib archive embedded — falling back to source compile"
                );
                return None;
            }
            let t0 = std::time::Instant::now();
            match decode_archive(bytes) {
                Ok(archive) => {
                    let elapsed = t0.elapsed().as_secs_f64() * 1000.0;
                    if std::env::var("VERUM_TRACE_CODEGEN_PATH").is_ok() {
                        eprintln!(
                            "[embedded_stdlib_vbc] decode_archive: {:.2}ms ({} modules, {} KB compressed)",
                            elapsed,
                            archive.module_count(),
                            bytes.len() / 1024,
                        );
                    }
                    tracing::info!(
                        target: "embedded_stdlib_vbc",
                        "loaded precompiled stdlib archive ({} modules, {:.1} KB compressed) in {:.2}ms",
                        archive.module_count(),
                        bytes.len() as f64 / 1024.0,
                        elapsed,
                    );
                    Some(archive)
                }
                Err(e) => {
                    // #45: an EMBEDDED archive that fails to decode is a
                    // build-system inconsistency (stale archive vs current
                    // serialization format — the varint incident surfaced
                    // as a silent source-compile fallback plus a misleading
                    // "no archive embedded" downstream).  The architecture
                    // directive is ONE stdlib source — the embedded archive
                    // — so this must be loud and actionable, not a silent
                    // fallback that masks the format drift.
                    if cfg!(feature = "stdlib-sidecar") {
                        panic!("invalid verified Verum stdlib runtime.vbca: {e}");
                    }
                    if std::env::var("VERUM_ALLOW_STDLIB_SOURCE_FALLBACK").is_ok() {
                        tracing::warn!(
                            target: "embedded_stdlib_vbc",
                            "failed to decode embedded stdlib archive: {} — \
                             VERUM_ALLOW_STDLIB_SOURCE_FALLBACK set, falling back to source compile",
                            e
                        );
                        None
                    } else {
                        panic!(
                            "FATAL: this compiler binary embeds a precompiled stdlib archive \
                             ({} KB) that failed to decode: {}\n\
                             This is a build-system inconsistency — the embedded archive was \
                             generated with an older serialization format than this reader.\n\
                             Fix: regenerate and re-embed the archive:\n\
                             \x20   verum stdlib precompile --out <CARGO_TARGET_DIR>/precompiled-stdlib/runtime.vbca\n\
                             \x20   touch crates/verum_compiler/build.rs && cargo build -p verum_cli\n\
                             Escape hatch (slow, compiles stdlib from source): \
                             VERUM_ALLOW_STDLIB_SOURCE_FALLBACK=1",
                            bytes.len() / 1024,
                            e,
                        );
                    }
                }
            }
        })
        .as_ref()
}

/// Only this archive may use the symbol graph, metadata and import edges
/// embedded beside it. Checking an independent archive needs no decoder I/O.
pub(crate) fn is_embedded_runtime_archive(archive: &VbcArchive) -> bool {
    RUNTIME_ARCHIVE
        .get()
        .and_then(Option::as_ref)
        .is_some_and(|embedded| std::ptr::eq(embedded, archive))
}

/// True when this compiler binary ships a precompiled stdlib
/// archive. Used by callers that need to choose between hot-path
/// (load embedded VBC) and slow-path (re-compile sources) at
/// process startup.
pub fn has_runtime_archive() -> bool {
    embedded_size_bytes() != 0
}

/// Returns the expected size in bytes of the archive (compressed,
/// pre-decode). Useful for telemetry / `verum --version`-style
/// output without paying the deserialise cost.
pub fn embedded_size_bytes() -> usize {
    #[cfg(feature = "stdlib-sidecar")]
    return env!("STDLIB_RUNTIME_VBC_LEN")
        .parse()
        .expect("build-time runtime length");
    #[cfg(not(feature = "stdlib-sidecar"))]
    runtime_bytes().len()
}

fn decode_archive(bytes: &'static [u8]) -> VbcResult<VbcArchive> {
    verum_vbc::archive::read_embedded_archive(bytes)
        .map_err(|e| verum_vbc::error::VbcError::ArchiveError(e.to_string()))
}

// Suppress dead-code warnings on a helper that is only kept for
// callers that prefer the file-based loader (e.g. tests that want
// to swap in a fixture archive).
#[doc(hidden)]
pub fn read_archive_from_path(path: &std::path::Path) -> VbcResult<VbcArchive> {
    read_archive_from_file(path).map_err(|e| {
        verum_vbc::error::VbcError::ArchiveError(format!("read archive {}: {}", path.display(), e))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn embedded_or_empty() {
        // Either the build script embedded a real archive (and
        // get_runtime_archive returns Some), or it embedded an empty
        // placeholder (returns None). Both are valid outcomes.
        let archive = get_runtime_archive();
        if archive.is_some() {
            assert!(has_runtime_archive());
            assert!(embedded_size_bytes() > 0);
        } else {
            assert!(!has_runtime_archive() || embedded_size_bytes() == 0);
        }
    }

    /// End-to-end Phase 6b smoke test: deserialise the embedded
    /// stdlib archive, hand it to a fresh `VbcLinker`, and verify
    /// the merge succeeds without panicking. Skipped when the
    /// compiler binary was built without a precompiled archive
    /// (early bootstrap, minimal-features build).
    #[test]
    fn linker_round_trip_through_embedded_archive() {
        use verum_vbc::linker::VbcLinker;

        let archive = match get_runtime_archive() {
            Some(a) => a,
            None => return, // archive missing — minimal-features build
        };

        let mut linker = VbcLinker::new("aarch64-apple-darwin");
        let added = linker.add_archive(archive).expect("add_archive");
        assert!(
            added > 0,
            "expected at least one module merged from archive"
        );

        let merged = linker.finalize();
        // Merged module should carry the union of every contained
        // module's strings/types/functions. Lower bound: at least
        // the count from archive.
        assert!(
            merged.strings.len() > 0,
            "merged module has no strings — likely an integration regression"
        );
        assert!(
            merged.functions.len() > 0,
            "merged module has no functions — archive contained only empty modules?"
        );
    }
}
