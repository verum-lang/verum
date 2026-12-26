//! The sharded metadata index borrows a process-stable byte slice from
//! either the executable or the verified runtime pack. Only the embedded
//! bootstrap also supports the original compressed format.

use std::io::Read;
use std::sync::{Arc, OnceLock};
use verum_common::List;
use verum_types::core_metadata::{CoreMetadata, MAX_CORE_METADATA_BYTES};
use verum_types::core_metadata_index::{
    CORE_METADATA_V2_MAGIC, CoreMetadataIndex, read_v2_content_hash,
};

#[cfg(feature = "stdlib-sidecar")]
use crate::embedded_stdlib_vbc::installed_metadata as stored_bytes;

#[cfg(not(feature = "stdlib-sidecar"))]
fn stored_bytes() -> &'static [u8] {
    include_bytes!(env!("STDLIB_RUNTIME_CORE_METADATA_PATH"))
}
static DECOMPRESSED_RUNTIME_METADATA: OnceLock<List<u8>> = OnceLock::new();

/// Lazily opened demand-loaded metadata index. Opening `VRMETA2\0` decodes
/// ONLY the compact directory (<2 ms, 0 module AST shards).
static RUNTIME_METADATA_INDEX: OnceLock<Option<Arc<CoreMetadataIndex>>> = OnceLock::new();

fn decompress_metadata() -> List<u8> {
    // The wire envelope adds eight magic bytes and a four-byte version.
    const MAX_WIRE_BYTES: u64 = MAX_CORE_METADATA_BYTES as u64 + 12;
    let mut bytes = Default::default();
    zstd::Decoder::with_buffer(stored_bytes())
        .and_then(|decoder| decoder.take(MAX_WIRE_BYTES + 1).read_to_end(&mut bytes))
        .unwrap_or_else(|error| panic!("failed to decompress embedded stdlib metadata: {error}"));
    assert!(
        !bytes.is_empty() && bytes.len() as u64 <= MAX_WIRE_BYTES,
        "invalid uncompressed stdlib metadata size: {}",
        bytes.len()
    );
    bytes.into()
}

/// Original versioned sidecar bytes. Zero-copy for `VRMETA2\0` sidecars.
/// Bootstrap compilers have no sidecar.
pub fn runtime_metadata_bytes() -> &'static [u8] {
    let bytes = stored_bytes();
    if bytes.is_empty() || bytes.starts_with(CORE_METADATA_V2_MAGIC) {
        return bytes;
    }
    DECOMPRESSED_RUNTIME_METADATA
        .get_or_init(decompress_metadata)
        .as_slice()
}

pub use verum_types::core_metadata::{decode_metadata, encode_metadata};
pub use verum_types::core_metadata_index::encode_metadata_v2;

/// Read the 32-byte embedded `content_hash` in O(1) without decoding anything.
pub fn embedded_content_hash() -> Option<[u8; 32]> {
    let bytes = stored_bytes();
    if bytes.is_empty() {
        return None;
    }
    if let Some(hash) = read_v2_content_hash(bytes) {
        return Some(hash);
    }
    get_runtime_metadata_index().map(|idx| idx.content_hash())
}

/// Return the demand-loaded embedded metadata index, or None when no sidecar
/// is embedded. Opening a `VRMETA2\0` sidecar decodes only the directory (<2 ms)
/// and zero module AST shards.
pub fn get_runtime_metadata_index() -> Option<Arc<CoreMetadataIndex>> {
    RUNTIME_METADATA_INDEX
        .get_or_init(|| {
            let wire_bytes = runtime_metadata_bytes();
            if wire_bytes.is_empty() {
                tracing::debug!(
                    target: "embedded_stdlib_metadata",
                    "no precompiled stdlib metadata embedded — typecheck falls back to source"
                );
                return None;
            }
            match CoreMetadataIndex::open_static(wire_bytes) {
                Ok(index) => {
                    index.bind_runtime_archive(crate::embedded_stdlib_vbc::get_runtime_archive);
                    tracing::info!(
                        target: "embedded_stdlib_metadata",
                        "opened precompiled stdlib metadata index ({} types, {} functions, {} protocols, sharded={}, loaded_shards={}, {:.1} KB embedded)",
                        index.type_count(),
                        index.function_count(),
                        index.protocol_count(),
                        index.is_sharded(),
                        index.loaded_shard_count(),
                        stored_bytes().len() as f64 / 1024.0,
                    );
                    Some(Arc::new(index))
                }
                Err(e) => {
                    if cfg!(feature = "stdlib-sidecar") {
                        panic!("invalid verified Verum stdlib runtime.core_metadata: {e}");
                    }
                    if std::env::var("VERUM_ALLOW_STDLIB_SOURCE_FALLBACK").is_ok() {
                        tracing::warn!(
                            target: "embedded_stdlib_metadata",
                            "failed to decode embedded stdlib metadata: {} — \
                             VERUM_ALLOW_STDLIB_SOURCE_FALLBACK set, typecheck falls back to source",
                            e
                        );
                        None
                    } else {
                        panic!(
                            "FATAL: this compiler binary embeds stdlib typecheck metadata \
                             ({} KB) that failed to decode: {}\n\
                             Fix: regenerate and re-embed:\n\
                             \x20   verum stdlib precompile --out <CARGO_TARGET_DIR>/precompiled-stdlib/runtime.vbca\n\
                             \x20   touch crates/verum_compiler/build.rs && cargo build -p verum_cli\n\
                             Escape hatch (slow, typechecks stdlib from source): \
                             VERUM_ALLOW_STDLIB_SOURCE_FALLBACK=1",
                            stored_bytes().len() / 1024,
                            e,
                        );
                    }
                }
            }
        })
        .clone()
}

/// Return the full materialized embedded metadata, or None when no sidecar is
/// embedded. Prefer [`get_runtime_metadata_index`] on hot paths.
pub fn get_runtime_metadata() -> Option<Arc<CoreMetadata>> {
    let index = get_runtime_metadata_index()?;
    match index.materialize_full() {
        Ok(meta) => Some(meta),
        Err(e) => panic!("FATAL: failed to materialize embedded stdlib metadata: {e}"),
    }
}

/// True when this compiler binary ships a precompiled stdlib
/// `CoreMetadata` blob.  Used by callers that need to gate the
/// archive-driven typecheck on its availability before paying the
/// decode cost.
pub fn has_runtime_metadata() -> bool {
    embedded_metadata_size_bytes() != 0
}

/// Expected stored size, without loading or decompressing the metadata.
pub fn embedded_metadata_size_bytes() -> usize {
    #[cfg(feature = "stdlib-sidecar")]
    return env!("STDLIB_RUNTIME_METADATA_LEN")
        .parse()
        .expect("build-time metadata length");
    #[cfg(not(feature = "stdlib-sidecar"))]
    stored_bytes().len()
}
