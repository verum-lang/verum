//! Persistent CLI `verum check` result cache keyed on BLAKE3 project fingerprint (T5637 / M4C).
//!
//! Stores clean (`errors == 0`) project check outcomes alongside any serialized
//! warning diagnostics in `<project_root>/target/.verum-check-cache/v1.bin`.
//!
//! Soundness invariants:
//! - Keyed on compiler binary identity (`cache_identity::executable()`), stdlib
//!   environment/archive overrides, compiler target/cfg/verify/language options,
//!   manifest content, and every sorted `(module_path, physical_path, content_blake3)`
//!   across both project files and external path-dependency cogs.
//! - Errors are NEVER cached (`errors == 0 && user_errors == 0 && !had_collision`).
//! - Clean runs with warnings store the exact `Diagnostic` values and replay them
//!   faithfully into `Session` on warm hits.
//! - Disabled cleanly via `VERUM_NO_CHECK_CACHE=1`.
//! - All disk I/O failures degrade silently (cache is pure acceleration).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};
use verum_common::{Map, Text};
use verum_diagnostics::Diagnostic;

use super::BuildMode;

const CHECK_CACHE_MAGIC: [u8; 8] = *b"VCHK0001";
const CHECK_CACHE_REL_PATH: &str = "target/.verum-check-cache/v1.bin";

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(super) struct CachedCheckEntry {
    pub magic: [u8; 8],
    pub fingerprint: [u8; 32],
    pub files_checked: usize,
    pub types_inferred: usize,
    pub warnings: Vec<Diagnostic>,
}

impl CachedCheckEntry {
    pub(super) fn new(
        fingerprint: [u8; 32],
        files_checked: usize,
        types_inferred: usize,
        warnings: Vec<Diagnostic>,
    ) -> Self {
        Self {
            magic: CHECK_CACHE_MAGIC,
            fingerprint,
            files_checked,
            types_inferred,
            warnings,
        }
    }
}

pub(super) fn compute_check_cache_key(
    sources: &Map<Text, Text>,
    path_to_source: &BTreeMap<String, PathBuf>,
    session: &crate::session::Session,
    build_mode: &BuildMode,
    manifest_path: Option<&Path>,
) -> Option<[u8; 32]> {
    if std::env::var_os("VERUM_NO_CHECK_CACHE").is_some() {
        return None;
    }
    let compiler_id = crate::cache_identity::executable().ok()?;

    let mut hasher = blake3::Hasher::new();
    hasher.update(b"verum-check-cache-v1\0");
    // A previous successful check under -A must not authorize a -D build.
    let lint = &session.options().lint_config;
    hasher.update(b"documentation-policy-v1");
    for code in ["DOC001", "DOC002", "DOC004"] {
        hasher.update(&[lint.documentation_level(code) as u8]);
    }
    hasher.update(b"compiler:");
    hasher.update(compiler_id.as_bytes());
    hasher.update(b"\0stdlib:");
    hasher.update(crate::embedded_stdlib_vbc::resolved_stdlib_identity().as_bytes());
    hasher.update(b"\0");

    // Environment overrides that affect stdlib resolution or checking semantics.
    for env_key in [
        "VERUM_STDLIB_ARCHIVE",
        "VERUM_CORE_DIR",
        "VERUM_STDLIB_PATH",
        "VERUM_FULL_STDLIB",
        "VERUM_NO_STDLIB_SCOPE",
        "VERUM_VERIFY_MODE",
    ] {
        hasher.update(env_key.as_bytes());
        hasher.update(b"=");
        if let Ok(val) = std::env::var(env_key) {
            hasher.update(val.as_bytes());
            if matches!(env_key, "VERUM_STDLIB_ARCHIVE" | "VERUM_STDLIB_PATH")
                && let Ok(meta) = std::fs::metadata(&val)
            {
                hasher.update(b"#len=");
                hasher.update(&meta.len().to_le_bytes());
                if let Ok(mtime) = meta.modified()
                    && let Ok(dur) = mtime.duration_since(std::time::UNIX_EPOCH)
                {
                    hasher.update(b"#mtime=");
                    hasher.update(&dur.as_nanos().to_le_bytes());
                }
            }
        }
        hasher.update(b"\0");
    }

    // Compiler options, target cfg, verification mode, language features, build mode.
    let opts = session.options();
    hasher.update(format!("build_mode={build_mode:?}\0").as_bytes());
    hasher.update(format!("verify_mode={:?}\0", opts.verify_mode).as_bytes());
    hasher.update(format!("target_triple={:?}\0", opts.target_triple).as_bytes());
    hasher.update(format!("target_cpu={:?}\0", opts.target_cpu).as_bytes());
    hasher.update(format!("target_features={:?}\0", opts.target_features).as_bytes());
    hasher.update(format!("cfg={:?}\0", session.cfg_evaluator().config()).as_bytes());
    hasher.update(format!("features={:?}\0", opts.language_features).as_bytes());

    // Manifest bytes if present.
    if let Some(manifest) = manifest_path {
        hasher.update(b"manifest:");
        hasher.update(manifest.to_string_lossy().as_bytes());
        hasher.update(b":");
        if let Ok(bytes) = std::fs::read(manifest) {
            hasher.update(blake3::hash(&bytes).as_bytes());
        }
        hasher.update(b"\0");
    }

    // All discovered project + external cog sources in deterministic BTreeMap order.
    hasher.update(&(path_to_source.len() as u64).to_le_bytes());
    for (module_path, physical_path) in path_to_source {
        let Some(source_text) = sources.get(&Text::from(module_path.as_str())) else {
            return None;
        };
        hasher.update(module_path.as_bytes());
        hasher.update(b"\0");
        hasher.update(physical_path.to_string_lossy().as_bytes());
        hasher.update(b"\0");
        hasher.update(blake3::hash(source_text.as_bytes()).as_bytes());
        hasher.update(b"\0");
    }

    Some(*hasher.finalize().as_bytes())
}

pub(super) fn cache_file_path(cache_root: &Path) -> PathBuf {
    cache_root.join(CHECK_CACHE_REL_PATH)
}

pub(super) fn load_check_cache(
    cache_root: &Path,
    expected_fingerprint: &[u8; 32],
) -> Option<CachedCheckEntry> {
    let path = cache_file_path(cache_root);
    let bytes = std::fs::read(path).ok()?;
    let entry: CachedCheckEntry = bincode::deserialize(&bytes).ok()?;
    if entry.magic != CHECK_CACHE_MAGIC || entry.fingerprint != *expected_fingerprint {
        return None;
    }
    Some(entry)
}

pub(super) fn store_check_cache(cache_root: &Path, entry: &CachedCheckEntry) {
    let path = cache_file_path(cache_root);
    let Some(parent) = path.parent() else {
        return;
    };
    if std::fs::create_dir_all(parent).is_err() {
        return;
    }
    let Ok(bytes) = bincode::serialize(entry) else {
        return;
    };
    let tmp = parent.join(format!("v1.bin.tmp.{}", std::process::id()));
    if std::fs::write(&tmp, &bytes).is_ok() {
        let _ = std::fs::rename(&tmp, &path);
    }
}
