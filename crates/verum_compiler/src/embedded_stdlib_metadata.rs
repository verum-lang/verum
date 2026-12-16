//! The compiler embeds the compressed copy of the verified metadata sidecar.
//! Type checking retains only the decoded declarations. Consumers of the
//! original wire bytes, such as the language server, request them separately.

use std::io::Read;
use std::sync::{Arc, OnceLock};
use verum_common::List;
use verum_types::core_metadata::{CoreMetadata, MAX_CORE_METADATA_BYTES};

static EMBEDDED_RUNTIME_METADATA: &[u8] = include_bytes!(env!("STDLIB_RUNTIME_CORE_METADATA_PATH"));
static DECOMPRESSED_RUNTIME_METADATA: OnceLock<List<u8>> = OnceLock::new();

/// Lazily decoded metadata.  First reader pays the bincode decode
/// cost; every subsequent reader gets `Arc::clone`.
static RUNTIME_METADATA: OnceLock<Option<Arc<CoreMetadata>>> = OnceLock::new();

fn decompress_metadata() -> List<u8> {
    // The wire envelope adds eight magic bytes and a four-byte version.
    const MAX_WIRE_BYTES: u64 = MAX_CORE_METADATA_BYTES as u64 + 12;
    let mut bytes = Default::default();
    zstd::Decoder::with_buffer(EMBEDDED_RUNTIME_METADATA)
        .and_then(|decoder| decoder.take(MAX_WIRE_BYTES + 1).read_to_end(&mut bytes))
        .unwrap_or_else(|error| panic!("failed to decompress embedded stdlib metadata: {error}"));
    assert!(
        !bytes.is_empty() && bytes.len() as u64 <= MAX_WIRE_BYTES,
        "invalid uncompressed stdlib metadata size: {}",
        bytes.len()
    );
    bytes.into()
}

/// Original versioned sidecar bytes. Bootstrap compilers have no sidecar.
pub fn runtime_metadata_bytes() -> &'static [u8] {
    if EMBEDDED_RUNTIME_METADATA.is_empty() {
        return &[];
    }
    DECOMPRESSED_RUNTIME_METADATA
        .get_or_init(decompress_metadata)
        .as_slice()
}

pub use verum_types::core_metadata::{decode_metadata, encode_metadata};

/// Return the embedded metadata, or None when no sidecar is embedded.
/// The current-schema artifact is decoded once per process.
pub fn get_runtime_metadata() -> Option<Arc<CoreMetadata>> {
    RUNTIME_METADATA
        .get_or_init(|| {
            if EMBEDDED_RUNTIME_METADATA.is_empty() {
                tracing::debug!(
                    target: "embedded_stdlib_metadata",
                    "no precompiled stdlib metadata embedded — typecheck falls back to source"
                );
                return None;
            }
            let unpacked;
            let wire_bytes = match DECOMPRESSED_RUNTIME_METADATA.get() {
                Some(bytes) => bytes.as_slice(),
                None => {
                    unpacked = decompress_metadata();
                    unpacked.as_slice()
                }
            };
            match decode_metadata(wire_bytes) {
                Ok(mut meta) => {
                    meta.bind_receiver_projections(crate::embedded_stdlib_vbc::get_runtime_archive);
                    tracing::info!(
                        target: "embedded_stdlib_metadata",
                        "loaded precompiled stdlib metadata ({} types, {} functions, {} protocols, {:.1} KB embedded / {:.1} KB wire)",
                        meta.types.len(),
                        meta.functions.len(),
                        meta.protocols.len(),
                        EMBEDDED_RUNTIME_METADATA.len() as f64 / 1024.0,
                        wire_bytes.len() as f64 / 1024.0
                    );
                    Some(Arc::new(meta))
                }
                Err(e) => {
                    // #45: same loud-failure contract as the VBC archive
                    // (embedded_stdlib_vbc.rs). An EMBEDDED metadata blob
                    // that fails to decode is a build-system inconsistency
                    // (stale blob vs current CoreMetadata layout), and the
                    // silent source fallback runs a semantically DIFFERENT
                    // typecheck path — measured flipping suites from 7 to 14
                    // failures with zero visible signal.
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
                            EMBEDDED_RUNTIME_METADATA.len() / 1024,
                            e,
                        );
                    }
                }
            }
        })
        .clone()
}

/// True when this compiler binary ships a precompiled stdlib
/// `CoreMetadata` blob.  Used by callers that need to gate the
/// archive-driven typecheck on its availability before paying the
/// decode cost.
pub fn has_runtime_metadata() -> bool {
    !EMBEDDED_RUNTIME_METADATA.is_empty()
}

/// Stored size in the executable, without decompressing the sidecar.
pub fn embedded_metadata_size_bytes() -> usize {
    EMBEDDED_RUNTIME_METADATA.len()
}
