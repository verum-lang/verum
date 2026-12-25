//! Embedded standard library loader.
//!
//! Provides access to the Verum stdlib (core/*.vr) source files that are
//! embedded directly in the compiler binary at build time.
//!
//! This enables single-binary distribution: `verum` contains all stdlib
//! sources and doesn't need a separate `core/` directory at runtime.
//!
//! # Architecture
//!
//! ```text
//! Build time: core/*.vr → zstd compress → include_bytes! → binary
//! Runtime: protocol seed → one verified zstd frame
//!          general source read → zstd decompress → in-memory archive → path lookup
//!          module listing → separate static directory in stdlib_index
//! ```
//!
//! # Performance
//!
//! - Lookup: expected O(1) by file path.
//! - The protocol seed and the full archive initialize independently.
//! - Module listing does not initialize the source reader.

use std::collections::HashMap;
use std::sync::OnceLock;
use verum_common::Text;

/// The compressed stdlib archive embedded at build time.
static STDLIB_COMPRESSED: &[u8] = include_bytes!(env!("STDLIB_ARCHIVE_PATH"));

/// An exact range in the same compressed stream that backs the SDK.
struct ProtocolFrame {
    start: usize,
    end: usize,
    size: usize,
    frame_hash: [u8; 32],
    source_hash: [u8; 32],
}

static PROTOCOL_FRAME: Option<ProtocolFrame> =
    include!(concat!(env!("OUT_DIR"), "/stdlib_protocol_frame.rs"));

impl ProtocolFrame {
    fn checked_slice<'a>(&self, archive: &'a [u8]) -> Result<&'a [u8], &'static str> {
        let frame = archive
            .get(self.start..self.end)
            .ok_or("frame outside the source archive")?;
        if blake3::hash(frame).as_bytes() != &self.frame_hash {
            return Err("compressed frame digest mismatch");
        }
        Ok(frame)
    }

    fn check_source(&self, bytes: &[u8]) -> Result<(), &'static str> {
        if bytes.len() != self.size || blake3::hash(bytes).as_bytes() != &self.source_hash {
            return Err("source length or digest mismatch");
        }
        Ok(())
    }

    fn decode(&self, archive: &[u8]) -> Result<Text, &'static str> {
        let frame = self.checked_slice(archive)?;
        // The capacity is the original file size from the build, never
        // a length obtained from the compressed input.
        let bytes = zstd::bulk::decompress(frame, self.size).map_err(|_| "invalid zstd frame")?;
        self.check_source(&bytes)?;
        Text::from_utf8(bytes).map_err(|_| "invalid UTF-8")
    }
}

/// Reuse the source text across parses at different selected FileIds.
/// Corruption is an error, never permission to substitute the local SDK.
pub(crate) fn protocol_source() -> anyhow::Result<Option<&'static str>> {
    static SOURCE: OnceLock<Result<Text, &'static str>> = OnceLock::new();
    let Some(frame) = &PROTOCOL_FRAME else {
        return Ok(None);
    };
    match SOURCE.get_or_init(|| frame.decode(STDLIB_COMPRESSED)) {
        Ok(source) => Ok(Some(source.as_str())),
        Err(reason) => anyhow::bail!("invalid embedded base/protocols.vr: {reason}"),
    }
}

/// Source identity for tools that must open a document from this exact SDK.
/// Reading the compressed archive does not initialize the source reader.
pub fn source_archive_bytes() -> &'static [u8] {
    STDLIB_COMPRESSED
}

/// Lazily decompressed and indexed stdlib archive.
static STDLIB_INDEX: OnceLock<StdlibArchive> = OnceLock::new();

#[cfg(test)]
pub(crate) fn source_reader_initialized() -> bool {
    STDLIB_INDEX.get().is_some()
}

/// Decompressed stdlib archive with fast path-based lookup.
pub struct StdlibArchive {
    /// Raw decompressed data
    data: Vec<u8>,
    /// File entries: path → (offset_in_data, length)
    files: HashMap<String, (usize, usize)>,
}

impl StdlibArchive {
    /// Decompress and index the embedded archive.
    fn from_compressed(compressed: &[u8]) -> Option<Self> {
        if compressed.is_empty() {
            return None;
        }

        if let Some(frame) = &PROTOCOL_FRAME {
            frame.checked_slice(compressed).ok()?;
        }
        // decode_all reads consecutive frames to EOF, preserving the normal
        // SDK header, file offsets and every source byte.
        let data = zstd::decode_all(compressed).ok()?;

        if data.len() < 4 {
            return None;
        }

        // Parse header
        let file_count = u32::from_le_bytes([data[0], data[1], data[2], data[3]]) as usize;
        let mut files = HashMap::with_capacity(file_count);
        let mut cursor = 4usize;

        for _ in 0..file_count {
            if cursor + 2 > data.len() {
                break;
            }
            let path_len = u16::from_le_bytes([data[cursor], data[cursor + 1]]) as usize;
            cursor += 2;

            if cursor + path_len > data.len() {
                break;
            }
            let path = String::from_utf8_lossy(&data[cursor..cursor + path_len]).to_string();
            cursor += path_len;

            if cursor + 8 > data.len() {
                break;
            }
            let content_offset = u32::from_le_bytes([
                data[cursor],
                data[cursor + 1],
                data[cursor + 2],
                data[cursor + 3],
            ]) as usize;
            cursor += 4;
            let content_len = u32::from_le_bytes([
                data[cursor],
                data[cursor + 1],
                data[cursor + 2],
                data[cursor + 3],
            ]) as usize;
            cursor += 4;

            files.insert(path, (content_offset, content_len));
        }

        let archive = Self { data, files };
        if let Some(frame) = &PROTOCOL_FRAME {
            frame
                .check_source(archive.get_file("base/protocols.vr")?.as_bytes())
                .ok()?;
        }
        Some(archive)
    }

    /// Get a file's source text by its relative path (e.g., "base/maybe.vr").
    pub fn get_file(&self, path: &str) -> Option<&str> {
        let (offset, len) = self.files.get(path)?;
        if *offset + *len > self.data.len() {
            return None;
        }
        std::str::from_utf8(&self.data[*offset..*offset + *len]).ok()
    }

    /// List all embedded file paths.
    pub fn file_paths(&self) -> impl Iterator<Item = &str> {
        self.files.keys().map(|s| s.as_str())
    }

    /// Number of embedded files.
    pub fn file_count(&self) -> usize {
        self.files.len()
    }

    /// Total decompressed size in bytes.
    pub fn total_size(&self) -> usize {
        self.data.len()
    }
}

/// Get the global embedded stdlib archive.
/// Returns None if the archive is empty (no core/ at build time).
pub fn get_embedded_stdlib() -> Option<&'static StdlibArchive> {
    STDLIB_INDEX
        .get_or_init(|| {
            StdlibArchive::from_compressed(STDLIB_COMPRESSED).unwrap_or_else(|| StdlibArchive {
                data: Vec::new(),
                files: HashMap::new(),
            })
        })
        .file_count()
        .gt(&0)
        .then(|| STDLIB_INDEX.get().unwrap())
}

/// Check if embedded stdlib is available.
pub fn has_embedded_stdlib() -> bool {
    !STDLIB_COMPRESSED.is_empty()
}

/// Get compressed archive size (for diagnostics).
pub fn compressed_size() -> usize {
    STDLIB_COMPRESSED.len()
}

#[cfg(test)]
#[path = "../tests/unit/embedded_protocol_frame.rs"]
mod protocol_frame_tests;
