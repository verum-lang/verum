//! Sharded, demand-loaded `VRMETA2\0` representation of [`CoreMetadata`] (M4A / T5584).
//!
//! Layout on wire:
//! - 64-byte header:
//!   - `[0..8]`:   `CORE_METADATA_V2_MAGIC` (`b"VRMETA2\0"`)
//!   - `[8..12]`:  `version: u32` LE (`CORE_METADATA_VERSION`)
//!   - `[12..16]`: `flags: u32` LE (`0`)
//!   - `[16..48]`: `content_hash: [u8; 32]` (readable in O(1) without decoding)
//!   - `[48..56]`: `dir_offset: u64` LE (`64`)
//!   - `[56..60]`: `dir_comp_len: u32` LE
//!   - `[60..64]`: `dir_uncomp_len: u32` LE
//! - `[dir_offset .. dir_offset + dir_comp_len]`: zstd-compressed [`MetadataDirectory`]
//! - Contiguous zstd-compressed [`ModuleMetadataShard`] frames addressed by
//!   `MetadataDirectory::shards`.
//!
//! Opening a `VRMETA2\0` sidecar decodes ONLY the compact directory (<2 ms) and
//! zero module AST shards. Individual module shards are verified against their
//! per-shard BLAKE3 digest, bounded-zstd decompressed, bincode decoded, and
//! cached lock-free in `OnceLock` on first access.

use crate::core_metadata::{
    CORE_METADATA_VERSION, CoreMetadata, FunctionDescriptor, GenericParam,
    ImplementationDescriptor, MAX_CORE_METADATA_BYTES, MonomorphizedType, ProjectionArchive,
    ProtocolDescriptor, ReceiverExchange, ReceiverProjection, StaticDescriptor, SynchronousBody,
    TypeDescriptor, TypeDescriptorKind, VariantCase, compute_nominal_source_digest,
    dedup_ordered_map, nominal_declaring_key, validate_archive_array_spelling,
    validate_archive_callable_spelling, validate_metadata_descriptors,
};
use crate::module_projection::compute_surfaces;
use bincode::Options;
use serde::{Deserialize, Serialize};
use std::io::Read;
use std::sync::{Arc, Mutex, OnceLock};
use verum_ast::Visibility;
use verum_ast::source_implementation::AssociatedImplementationSource;
use verum_common::{List, Map, OrderedMap, OrderedSet, Set, Text};
use verum_modules::ExportKind;

/// Wire magic for sharded demand-loaded metadata sidecars (Schema v51+ / M4A).
pub const CORE_METADATA_V2_MAGIC: &[u8; 8] = b"VRMETA2\0";

/// Fixed 64-byte header size for `VRMETA2\0`.
pub const CORE_METADATA_V2_HEADER_LEN: usize = 64;

/// Maximum uncompressed directory size (16 MiB).
pub const MAX_DIRECTORY_BYTES: usize = 16 * 1024 * 1024;

/// Maximum uncompressed single-shard size (32 MiB).
pub const MAX_SHARD_BYTES: usize = 32 * 1024 * 1024;

const SHARD_FLAG_HAS_EXCHANGES: u8 = 1 << 0;
const SHARD_FLAG_HAS_PROJECTIONS: u8 = 1 << 1;
const SHARD_FLAG_HAS_SYNC: u8 = 1 << 2;

/// Coercion marker protocol kinds pre-extracted into the directory so
/// `TypeChecker::new_with_core_index` never scans thousands of impls at startup.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CoercionMarkerKind {
    IntCoercible,
    TensorLike,
    RangeLike,
    BytewiseFfi,
    SizedNumeric,
    ArrayCoercible,
}

/// Table-of-contents entry for one zstd-compressed module shard.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ShardTocEntry {
    pub module_path: Text,
    pub offset: u64,
    pub compressed_len: u32,
    pub uncompressed_len: u32,
    pub blake3: [u8; 32],
    pub flags: u8,
}

/// Compact directory metadata for one type lookup key in `CoreMetadata::types`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypeDirEntry {
    pub key: Text,
    pub name: Text,
    pub declaring_key: Text,
    pub module_path: Text,
    pub shard_id: u16,
    pub generic_arity: u16,
    pub is_public: bool,
    pub is_alias: bool,
    pub alias_target: Option<Text>,
    pub has_source_decl: bool,
}

/// Pre-projected public export entry stored in `MetadataDirectory::module_exports`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct DirectoryExport {
    pub name: Text,
    pub kind: ExportKind,
    pub visibility: Visibility,
    pub owner: Text,
    pub original: Text,
}

/// Pre-extracted ABI-only variant summary in exact `stdlib_iteration_order` so
/// constructor registration never scans all types or decodes AST shards.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct DirectoryVariantSummary {
    pub type_name: Text,
    pub generic_params: List<GenericParam>,
    pub cases: List<VariantCase>,
    pub module_path: Text,
    pub origin_module_path: Option<Text>,
}

/// Pre-extracted public constant summary so startup const registration never
/// scans 50k functions or decodes AST shards.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DirectoryConstSummary {
    pub qualified_name: Text,
    pub return_type: Text,
    pub module_path: Text,
    pub origin_module_path: Option<Text>,
    pub shard_id: u16,
}

/// Compact alias summary so startup alias registration runs in 0 shards.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DirectoryAliasSummary {
    pub key: Text,
    pub declaring_key: Text,
    pub target: Text,
    pub generic_param_names: List<Text>,
    pub has_source_decl: bool,
    pub shard_id: u16,
}

/// Compact directory decoded once on `CoreMetadataIndex::open_*` (<2 ms).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MetadataDirectory {
    pub version: u32,
    pub content_hash: [u8; 32],
    pub total_types: u32,
    pub total_functions: u32,
    pub total_protocols: u32,
    pub total_implementations: u32,
    pub shards: List<ShardTocEntry>,
    pub type_declaration_order: List<Text>,
    pub type_directory: List<TypeDirEntry>,
    pub protocol_shards: List<(Text, u16)>,
    pub bare_fn_shards: List<(Text, u16)>,
    pub extra_fn_shards: List<(Text, u16)>,
    pub free_fn_by_leaf: OrderedMap<Text, List<Text>>,
    pub coercion_markers: List<(CoercionMarkerKind, Text)>,
    pub variant_ctors: List<DirectoryVariantSummary>,
    pub public_consts: List<DirectoryConstSummary>,
    pub alias_summaries: List<DirectoryAliasSummary>,
    pub module_exports: OrderedMap<Text, List<DirectoryExport>>,
    pub module_reexports: OrderedMap<Text, List<(Text, Text, Text)>>,
    pub impl_owner_shards: OrderedMap<Text, List<u16>>,
    pub inherent_owner_shards: OrderedMap<Text, u16>,
    pub binding_owner_shards: OrderedMap<Text, u16>,
    pub fn_leaf_display_heads: OrderedMap<Text, List<Text>>,
    pub protocol_companion_blankets: List<(u32, u32, Text, Option<(usize, Text)>)>,
    pub nominal_source_owner_digests: OrderedMap<Text, Option<[u8; 32]>>,
    pub module_roots: List<Text>,
    pub defaulted_fns: List<(Text, usize)>,
    pub own_surface_types: OrderedMap<Text, List<Text>>,
    pub own_surface_free_fns: OrderedMap<Text, List<Text>>,
    pub fn_key_prefixes: OrderedSet<Text>,
    pub type_key_prefixes: OrderedSet<Text>,
    pub owned_module_namespaces: OrderedSet<Text>,
    pub has_receiver_exchanges: bool,
    pub has_receiver_projections: bool,
    pub statics: OrderedMap<Text, StaticDescriptor>,
    pub monomorphizations: OrderedMap<Text, MonomorphizedType>,
    pub context_declarations: List<Text>,
    pub context_decl_nodes: OrderedMap<Text, verum_ast::decl::ContextDecl>,
    pub context_declaring_modules: OrderedMap<Text, Text>,
    pub declared_context_owners: OrderedSet<Text>,
    pub blanket_impls: List<(Text, Text, Text)>,
    pub nullary_record_factories: OrderedMap<Text, verum_ast::Span>,
    pub count_constants: OrderedMap<Text, i64>,
    pub receiver_projection_members: List<(Text, u64)>,
}

mod shard;

/// One module's owned declarations. See also the borrowed per-key index queries.
pub type ModuleMetadataShard = shard::ModuleMetadataShard<
    OrderedMap<Text, TypeDescriptor>, OrderedMap<Text, FunctionDescriptor>,
>;

/// Precomputed in-memory hash indexes derived once from `MetadataDirectory`.
struct DirectoryLookup {
    module_to_shard: Map<Text, u16>,
    type_key_to_idx: Map<Text, usize>,
    listed_types: List<usize>,
    variant_by_type_idx: List<Option<usize>>,
    type_leaf_to_idxs: Map<Text, List<usize>>,
    protocol_to_shard: Map<Text, u16>,
    bare_fn_to_shard: Map<Text, u16>,
    extra_fn_to_shard: Map<Text, u16>,
    listed_functions: List<usize>,
    module_ancestors: Set<Text>,
}

impl DirectoryLookup {
    fn build(dir: &MetadataDirectory) -> Result<Self, Text> {
        let mut module_to_shard = Map::with_capacity(dir.shards.len());
        let mut module_ancestors = Set::new();
        for (idx, shard) in dir.shards.iter().enumerate() {
            module_to_shard.insert(shard.module_path.clone(), idx as u16);
            record_ancestors(&shard.module_path, &mut module_ancestors);
        }
        for module in dir.module_reexports.keys().chain(dir.module_exports.keys()) {
            record_ancestors(module, &mut module_ancestors);
        }

        let mut type_key_to_idx = Map::with_capacity(dir.type_directory.len());
        let mut type_leaf_to_idxs: Map<Text, List<usize>> = Map::new();
        if dir.type_directory.len() != dir.total_types as usize {
            return Err("VRMETA2 type directory count mismatch".into());
        }
        let mut listed_types = List::with_capacity(dir.shards.len());
        listed_types.resize(dir.shards.len(), 0usize);
        for (idx, entry) in dir.type_directory.iter().enumerate() {
            let count = listed_types.get_mut(entry.shard_id as usize)
                .ok_or_else(|| Text::from("VRMETA2 type directory shard out of bounds"))?;
            *count += 1;
            if type_key_to_idx.insert(entry.key.clone(), idx).is_some() {
                return Err("VRMETA2 duplicate type directory key".into());
            }
            if let Some((_, leaf)) = entry.key.as_str().rsplit_once('.') {
                type_leaf_to_idxs
                    .entry(Text::from(leaf))
                    .or_default()
                    .push(idx);
            }
        }

        // Use the original key, including any qualification. A leaf can be
        // shared by several different variants in the same archive.
        let mut variant_by_type_idx = List::with_capacity(dir.type_directory.len());
        variant_by_type_idx.resize(dir.type_directory.len(), None);
        for (i, variant) in dir.variant_ctors.iter().enumerate() {
            if let Some(&slot) = type_key_to_idx.get(&variant.type_name) {
                variant_by_type_idx[slot] = Some(i);
            }
        }

        let mut protocol_to_shard = Map::with_capacity(dir.protocol_shards.len());
        for (key, sid) in &dir.protocol_shards {
            protocol_to_shard.insert(key.clone(), *sid);
        }

        let mut bare_fn_to_shard = Map::with_capacity(dir.bare_fn_shards.len());
        for (key, sid) in &dir.bare_fn_shards {
            bare_fn_to_shard.insert(key.clone(), *sid);
        }

        let mut extra_fn_to_shard = Map::with_capacity(dir.extra_fn_shards.len());
        for (key, sid) in &dir.extra_fn_shards {
            extra_fn_to_shard.insert(key.clone(), *sid);
        }

        // Only bare and non-default qualified keys are listed separately
        // in the directory. Count them once, without decoding any shard.
        let mut listed_functions = List::with_capacity(dir.shards.len());
        listed_functions.resize(dir.shards.len(), 0usize);
        for (_, sid) in dir.bare_fn_shards.iter().chain(dir.extra_fn_shards.iter()) {
            if let Some(count) = listed_functions.get_mut(*sid as usize) {
                *count += 1;
            }
        }

        Ok(Self {
            listed_types,
            listed_functions,
            module_to_shard,
            type_key_to_idx,
            variant_by_type_idx,
            type_leaf_to_idxs,
            protocol_to_shard,
            bare_fn_to_shard,
            extra_fn_to_shard,
            module_ancestors,
        })
    }

    /// Deterministic default router for qualified function keys. Must match
    /// `route_fn_default_encode` identically so `extra_fn_shards` is provably complete.
    #[inline]
    fn route_function_shard(&self, dir: &MetadataDirectory, key: &str) -> Option<u16> {
        if let Some(&sid) = self.extra_fn_to_shard.get_borrowed(key) {
            return Some(sid);
        }
        if let Some((prefix, _)) = key.rsplit_once('.') {
            if let Some(&sid) = self.module_to_shard.get_borrowed(prefix) {
                return Some(sid);
            }
            if let Some(&tidx) = self.type_key_to_idx.get_borrowed(prefix) {
                return Some(dir.type_directory[tidx].shard_id);
            }
            if let Some((grand, _)) = prefix.rsplit_once('.') {
                if let Some(&sid) = self.module_to_shard.get_borrowed(grand) {
                    return Some(sid);
                }
            }
            None
        } else {
            self.bare_fn_to_shard.get_borrowed(key).copied()
        }
    }
}

fn record_ancestors(module: &Text, out: &mut Set<Text>) {
    if module.is_empty() {
        return;
    }
    let mut cur = module.as_str();
    loop {
        if !out.insert(Text::from(cur)) {
            break;
        }
        let Some(cut) = cur.rfind('.') else { break };
        cur = &cur[..cut];
    }
}

enum MetadataBacking {
    Static(&'static [u8]),
    Owned(Arc<[u8]>),
    InMemory(Arc<CoreMetadata>),
}

impl MetadataBacking {
    #[inline]
    fn bytes(&self) -> Option<&[u8]> {
        match self {
            Self::Static(b) => Some(*b),
            Self::Owned(b) => Some(b.as_ref()),
            Self::InMemory(_) => None,
        }
    }
}

/// Demand-loaded index over a `VRMETA2\0` sidecar (or zero-cost wrapper over
/// an in-memory [`CoreMetadata`] for tests and bootstrap paths).
pub struct CoreMetadataIndex {
    backing: MetadataBacking,
    directory: Option<Arc<MetadataDirectory>>,
    lookup: Option<Arc<DirectoryLookup>>,
    shards: Box<[OnceLock<Result<Arc<shard::CachedShard>, Text>>]>,
    runtime_archive: OnceLock<ProjectionArchive>,
    projection_member_locks:
        Mutex<Map<Text, Arc<OnceLock<Option<List<ReceiverProjection>>>>>>,
    full_cache: OnceLock<Result<Arc<CoreMetadata>, Text>>,
}

/// A borrowed descriptor and the immutable index that checked its source.
/// Keep both fields private so a detached copy can never inherit admission.
#[derive(Clone, Copy)]
pub(crate) struct TypeDescriptorRef<'a> {
    descriptor: &'a TypeDescriptor,
    checked_in: Option<&'a CoreMetadataIndex>,
}

impl<'a> From<&'a TypeDescriptor> for TypeDescriptorRef<'a> {
    fn from(descriptor: &'a TypeDescriptor) -> Self {
        Self { descriptor, checked_in: None }
    }
}

impl<'a> TypeDescriptorRef<'a> {
    pub(crate) fn descriptor(self) -> &'a TypeDescriptor {
        self.descriptor
    }

    pub(crate) fn source_checked_in(self, installed: Option<&CoreMetadataIndex>) -> bool {
        matches!((self.checked_in, installed), (Some(origin), Some(current))
            if std::ptr::eq(origin, current))
    }
}

impl std::fmt::Debug for CoreMetadataIndex {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("CoreMetadataIndex")
            .field("version", &self.version())
            .field("sharded", &self.is_sharded())
            .field("loaded_shards", &self.loaded_shard_count())
            .finish()
    }
}

/// Read the 32-byte `content_hash` directly from a `VRMETA2\0` header in O(1)
/// without decompressing or decoding anything. Returns `None` for non-v2 buffers.
pub fn read_v2_content_hash(bytes: &[u8]) -> Option<[u8; 32]> {
    if bytes.len() < CORE_METADATA_V2_HEADER_LEN || &bytes[..8] != CORE_METADATA_V2_MAGIC {
        return None;
    }
    let mut hash = [0u8; 32];
    hash.copy_from_slice(&bytes[16..48]);
    Some(hash)
}

fn bincode_options(limit: usize) -> impl bincode::Options {
    bincode::DefaultOptions::new()
        .with_fixint_encoding()
        .reject_trailing_bytes()
        .with_limit(limit as u64)
}

fn decompress_bounded(compressed: &[u8], expected_uncompressed: usize, max_bytes: usize, label: &str) -> Result<Vec<u8>, Text> {
    if expected_uncompressed > max_bytes {
        return Err(format!("{label} uncompressed size {expected_uncompressed} exceeds limit {max_bytes}").into());
    }
    let decoder = zstd::Decoder::with_buffer(compressed)
        .map_err(|e| Text::from(format!("zstd init failed for {label}: {e}")))?;
    let mut out = Vec::with_capacity(expected_uncompressed.min(max_bytes));
    decoder
        .take(expected_uncompressed as u64 + 1)
        .read_to_end(&mut out)
        .map_err(|e| Text::from(format!("zstd decode failed for {label}: {e}")))?;
    if out.len() != expected_uncompressed {
        return Err(format!(
            "{label} uncompressed length mismatch: expected {expected_uncompressed}, got {}",
            out.len()
        )
        .into());
    }
    Ok(out)
}

fn parse_v2_directory(bytes: &[u8]) -> Result<MetadataDirectory, Text> {
    if bytes.len() < CORE_METADATA_V2_HEADER_LEN || &bytes[..8] != CORE_METADATA_V2_MAGIC {
        return Err("unversioned metadata archive; rebuild the stdlib metadata archive".into());
    }
    if bytes.len() > MAX_CORE_METADATA_BYTES {
        return Err("metadata archive exceeds its byte budget".into());
    }
    let version = u32::from_le_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]);
    if version != CORE_METADATA_VERSION {
        return Err(format!(
            "unsupported metadata schema {version}; expected {CORE_METADATA_VERSION}; rebuild the stdlib metadata archive"
        )
        .into());
    }
    let flags = u32::from_le_bytes([bytes[12], bytes[13], bytes[14], bytes[15]]);
    if flags != 0 {
        return Err(format!("unsupported VRMETA2 header flags {flags}").into());
    }
    let mut header_hash = [0u8; 32];
    header_hash.copy_from_slice(&bytes[16..48]);
    let dir_offset = u64::from_le_bytes(bytes[48..56].try_into().unwrap()) as usize;
    let dir_comp_len = u32::from_le_bytes(bytes[56..60].try_into().unwrap()) as usize;
    let dir_uncomp_len = u32::from_le_bytes(bytes[60..64].try_into().unwrap()) as usize;
    let dir_end = dir_offset
        .checked_add(dir_comp_len)
        .ok_or_else(|| Text::from("VRMETA2 directory offset overflow"))?;
    if dir_offset != CORE_METADATA_V2_HEADER_LEN || dir_end > bytes.len() {
        return Err("VRMETA2 directory bounds out of range".into());
    }
    let raw_dir = decompress_bounded(
        &bytes[dir_offset..dir_end],
        dir_uncomp_len,
        MAX_DIRECTORY_BYTES,
        "VRMETA2 directory",
    )?;
    let dir: MetadataDirectory = bincode_options(MAX_DIRECTORY_BYTES)
        .deserialize(&raw_dir)
        .map_err(|e| Text::from(format!("invalid VRMETA2 directory; rebuild the stdlib metadata archive: {e}")))?;
    if dir.version != CORE_METADATA_VERSION || dir.content_hash != header_hash {
        return Err("VRMETA2 header/directory metadata mismatch; rebuild the stdlib metadata archive".into());
    }
    // Validate shard TOC relative offsets cover `[dir_end .. bytes.len()]` tightly
    // with no gaps or trailing garbage.
    let mut expected_rel = 0usize;
    let shards_len = bytes.len() - dir_end;
    for shard in &dir.shards {
        let start = usize::try_from(shard.offset)
            .map_err(|_| Text::from("VRMETA2 shard offset overflow"))?;
        let end = start
            .checked_add(shard.compressed_len as usize)
            .ok_or_else(|| Text::from("VRMETA2 shard length overflow"))?;
        if start != expected_rel || end > shards_len {
            return Err("VRMETA2 shard layout invalid or out of bounds".into());
        }
        if shard.uncompressed_len as usize > MAX_SHARD_BYTES {
            return Err("VRMETA2 shard uncompressed budget exceeded".into());
        }
        expected_rel = end;
    }
    if expected_rel != shards_len {
        return Err("VRMETA2 archive contains unexpected trailing bytes".into());
    }
    Ok(dir)
}

impl CoreMetadataIndex {
    /// Wrap an in-memory [`CoreMetadata`] with zero serialization or copying.
    pub fn from_metadata(metadata: Arc<CoreMetadata>) -> Self {
        Self {
            backing: MetadataBacking::InMemory(metadata),
            directory: None,
            lookup: None,
            shards: Box::new([]),
            runtime_archive: OnceLock::new(),
            projection_member_locks: Mutex::new(Map::new()),
            full_cache: OnceLock::new(),
        }
    }

    /// Open a zero-copy static buffer (`include_bytes!`). Accepts both
    /// `VRMETA2\0` (sharded, <2 ms, 0 shards decoded) and legacy `VRMETA\0\0`.
    pub fn open_static(bytes: &'static [u8]) -> Result<Self, Text> {
        if bytes.len() >= 8 && &bytes[..8] == CORE_METADATA_V2_MAGIC {
            let dir = parse_v2_directory(bytes)?;
            let shard_count = dir.shards.len();
            let lookup = Arc::new(DirectoryLookup::build(&dir)?);
            let mut shards = Vec::with_capacity(shard_count);
            for _ in 0..shard_count {
                shards.push(OnceLock::new());
            }
            return Ok(Self {
                backing: MetadataBacking::Static(bytes),
                directory: Some(Arc::new(dir)),
                lookup: Some(lookup),
                shards: shards.into_boxed_slice(),
                runtime_archive: OnceLock::new(),
                projection_member_locks: Mutex::new(Map::new()),
                full_cache: OnceLock::new(),
            });
        }
        let meta = crate::core_metadata::decode_metadata(bytes)?;
        Ok(Self::from_metadata(Arc::new(meta)))
    }

    /// Open an owned byte buffer (e.g. from `LibraryMetadata::load`). Accepts
    /// both `VRMETA2\0` and legacy `VRMETA\0\0`.
    pub fn open_owned(bytes: Arc<[u8]>) -> Result<Self, Text> {
        if bytes.len() >= 8 && &bytes[..8] == CORE_METADATA_V2_MAGIC {
            let dir = parse_v2_directory(&bytes)?;
            let shard_count = dir.shards.len();
            let lookup = Arc::new(DirectoryLookup::build(&dir)?);
            let mut shards = Vec::with_capacity(shard_count);
            for _ in 0..shard_count {
                shards.push(OnceLock::new());
            }
            return Ok(Self {
                backing: MetadataBacking::Owned(bytes),
                directory: Some(Arc::new(dir)),
                lookup: Some(lookup),
                shards: shards.into_boxed_slice(),
                runtime_archive: OnceLock::new(),
                projection_member_locks: Mutex::new(Map::new()),
                full_cache: OnceLock::new(),
            });
        }
        let meta = crate::core_metadata::decode_metadata(&bytes)?;
        Ok(Self::from_metadata(Arc::new(meta)))
    }

    /// Bind the immutable runtime VBC archive for lazy `ReceiverProjection` admission.
    /// Safe to call immediately after `open_static`/`open_owned` (before any shard loads).
    pub fn bind_runtime_archive(&self, loader: ProjectionArchive) {
        let _ = self.runtime_archive.set(loader);
    }

    #[inline]
    pub fn is_sharded(&self) -> bool {
        self.directory.is_some()
    }

    #[inline]
    pub fn as_in_memory(&self) -> Option<&Arc<CoreMetadata>> {
        match &self.backing {
            MetadataBacking::InMemory(m) => Some(m),
            _ => None,
        }
    }

    #[inline]
    pub(crate) fn directory(&self) -> Option<&MetadataDirectory> {
        self.directory.as_deref()
    }

    #[inline]
    pub fn version(&self) -> u32 {
        match &self.backing {
            MetadataBacking::InMemory(m) => m.version,
            _ => self.directory.as_ref().unwrap().version,
        }
    }

    #[inline]
    pub fn content_hash(&self) -> [u8; 32] {
        match &self.backing {
            MetadataBacking::InMemory(m) => m.content_hash,
            _ => self.directory.as_ref().unwrap().content_hash,
        }
    }

    #[inline]
    pub fn type_count(&self) -> usize {
        match &self.backing {
            MetadataBacking::InMemory(m) => m.types.len(),
            _ => self.directory.as_ref().unwrap().total_types as usize,
        }
    }

    #[inline]
    pub fn function_count(&self) -> usize {
        match &self.backing {
            MetadataBacking::InMemory(m) => m.functions.len(),
            _ => self.directory.as_ref().unwrap().total_functions as usize,
        }
    }

    #[inline]
    pub fn protocol_count(&self) -> usize {
        match &self.backing {
            MetadataBacking::InMemory(m) => m.protocols.len(),
            _ => self.directory.as_ref().unwrap().total_protocols as usize,
        }
    }

    #[inline]
    pub fn shard_count(&self) -> usize {
        self.shards.len()
    }

    /// Number of module shards actually decoded so far (0 immediately after open).
    pub fn loaded_shard_count(&self) -> usize {
        self.shards.iter().filter(|s| s.get().is_some()).count()
    }

    /// Demand-load and cache a complete, owned module view. Lock-free on hit.
    pub fn load_shard(&self, shard_id: u16) -> Result<&ModuleMetadataShard, Text> {
        Ok(self.cached_shard(shard_id)?.owned())
    }

    fn compact_shard(&self, shard_id: u16) -> Result<&shard::CompactShard, Text> {
        Ok(&self.cached_shard(shard_id)?.data)
    }

    fn cached_shard(&self, shard_id: u16) -> Result<&shard::CachedShard, Text> {
        let cell = self
            .shards
            .get(shard_id as usize)
            .ok_or_else(|| Text::from(format!("VRMETA2 shard id {shard_id} out of bounds")))?;
        let res = cell.get_or_init(|| self.decode_shard_uncached(shard_id));
        match res {
            Ok(arc) => Ok(arc.as_ref()),
            Err(err) => Err(err.clone()),
        }
    }

    fn decode_shard_uncached(&self, shard_id: u16) -> Result<Arc<shard::CachedShard>, Text> {
        let bytes = self
            .backing
            .bytes()
            .ok_or_else(|| Text::from("cannot load shard from in-memory metadata"))?;
        let dir = self
            .directory
            .as_ref()
            .ok_or_else(|| Text::from("missing directory for sharded metadata"))?;
        let toc = dir
            .shards
            .get(shard_id as usize)
            .ok_or_else(|| Text::from("shard TOC entry missing"))?;
        let dir_comp_len = u32::from_le_bytes(bytes[56..60].try_into().unwrap()) as usize;
        let shards_base = CORE_METADATA_V2_HEADER_LEN + dir_comp_len;
        let start = shards_base + toc.offset as usize;
        let end = start + toc.compressed_len as usize;
        let slice = &bytes[start..end];
        if blake3::hash(slice).as_bytes() != &toc.blake3 {
            return Err(format!(
                "VRMETA2 shard {} ('{}') failed BLAKE3 integrity check",
                shard_id, toc.module_path
            )
            .into());
        }
        let raw = decompress_bounded(
            slice,
            toc.uncompressed_len as usize,
            MAX_SHARD_BYTES,
            &format!("VRMETA2 shard {}", toc.module_path),
        )?;
        let mut shard: shard::CompactShard = bincode_options(MAX_SHARD_BYTES)
            .deserialize(&raw)
            .map_err(|e| {
                Text::from(format!(
                    "VRMETA2 shard '{}' decode failed: {e}",
                    toc.module_path
                ))
            })?;
        // A missing alias must not be hidden by another key referencing
        // the same valid slot. Default qualified names are routed by prefix.
        let lookup = self.lookup.as_ref().ok_or_else(|| Text::from("missing shard lookup"))?;
        let mut listed = 0;
        for (key, _) in shard.functions.iter() {
            if lookup.route_function_shard(dir, key.as_str()) != Some(shard_id) {
                return Err(format!("VRMETA2 function alias '{key}' has no matching route").into());
            }
            if !key.as_str().contains('.') || lookup.extra_fn_to_shard.contains_key(key) {
                listed += 1;
            }
        }
        if listed != lookup.listed_functions[shard_id as usize] {
            return Err(format!("VRMETA2 shard '{}' missing function alias", toc.module_path).into());
        }
        // Per-shard descriptor validation (mirrors full validation on demand).
        for imp in &shard.implementations {
            if imp.1.source_implementation.is_none() {
                return Err(format!(
                    "VRMETA2 shard '{}' implementation lacks source_implementation",
                    toc.module_path
                )
                .into());
            }
        }
        // The directory enumerates every type key. The table has strictly
        // increasing keys, so equal cardinality plus per-key agreement also
        // rules out a dropped alias even if its descriptor is still in use.
        if shard.types.len() != lookup.listed_types[shard_id as usize] {
            return Err(format!("VRMETA2 shard '{}' type alias count mismatch", toc.module_path).into());
        }
        for (key, td) in shard.types.iter() {
            let entry = self.type_dir_entry(key.as_str())
                .ok_or_else(|| Text::from("VRMETA2 unlisted type alias"))?;
            let alias = match &td.kind {
                TypeDescriptorKind::Alias { target } => Some(target),
                _ => None,
            };
            if entry.shard_id != shard_id
                || entry.module_path != toc.module_path
                || entry.module_path.as_str() != item_owner_module(&td.module_path, &td.origin_module_path)
                || entry.name != td.name
                || entry.declaring_key != nominal_declaring_key(td)
                || entry.generic_arity as usize != td.generic_params.len()
                || entry.is_public != (td.declared_visibility() == Visibility::Public)
                || entry.has_source_decl != td.source_declaration.is_some()
                || entry.is_alias != alias.is_some()
                || entry.alias_target.as_ref() != alias
            {
                return Err(format!("VRMETA2 type alias '{key}' disagrees with its directory entry").into());
            }
        }
        for td in shard.types.unique() {
            if let Some(decl) = &td.source_declaration {
                verum_ast::source_signature::validate_published_source_type_declaration(decl)?;
            }
            if let TypeDescriptorKind::Alias { target } = &td.kind {
                validate_archive_array_spelling(target.as_str())?;
                validate_archive_callable_spelling(target.as_str(), td.source_declaration.is_some())?;
            }
        }
        for fd in shard.functions.unique() {
            if let Some(sig) = &fd.source_signature {
                verum_ast::source_signature::validate_published_source_signature(
                    sig,
                    fd.parent_type.is_some(),
                )?;
            }
            let has_source = fd.source_signature.is_some();
            validate_archive_array_spelling(fd.return_type.as_str())?;
            validate_archive_callable_spelling(fd.return_type.as_str(), has_source)?;
            for p in &fd.params {
                validate_archive_array_spelling(p.ty.as_str())?;
                validate_archive_callable_spelling(p.ty.as_str(), has_source)?;
            }
        }
        if let Some(&loader) = self.runtime_archive.get() {
            if !shard.receiver_projections.is_empty() {
                let mut locks = self.projection_member_locks.lock().unwrap();
                for proj in shard.receiver_projections.values_mut() {
                    let cell = locks
                        .entry(proj.member().clone())
                        .or_insert_with(|| Arc::new(OnceLock::new()))
                        .clone();
                    proj.bind_paired(loader, cell);
                }
            }
        }
        Ok(Arc::new(shard::CachedShard::new(shard)))
    }

    // ------------------------------------------------------------------------
    // Directory-only O(1) queries (0 shards decoded)
    // ------------------------------------------------------------------------

    #[inline]
    pub fn contains_type(&self, key: &str) -> bool {
        if let Some(m) = self.as_in_memory() {
            return m.types.contains_key(&Text::from(key));
        }
        self.lookup
            .as_ref()
            .unwrap()
            .type_key_to_idx
            .get_borrowed(key)
            .is_some()
    }

    #[inline]
    pub fn contains_protocol(&self, key: &str) -> bool {
        if let Some(m) = self.as_in_memory() {
            return m.protocols.contains_key(&Text::from(key));
        }
        self.lookup
            .as_ref()
            .unwrap()
            .protocol_to_shard
            .get_borrowed(key)
            .is_some()
    }

    #[inline]
    pub fn contains_function(&self, key: &str) -> bool {
        if let Some(m) = self.as_in_memory() {
            return m.functions.contains_key(&Text::from(key));
        }
        self.get_function(key).is_some()
    }

    #[inline]
    pub fn is_alias(&self, key: &str) -> bool {
        if let Some(m) = self.as_in_memory() {
            return m.types.get(&Text::from(key)).is_some_and(|td| {
                matches!(td.kind, TypeDescriptorKind::Alias { .. })
            });
        }
        self.type_dir_entry(key).is_some_and(|e| e.is_alias)
    }

    #[inline]
    pub fn type_is_public(&self, key: &str) -> Option<bool> {
        if let Some(m) = self.as_in_memory() {
            return m.types.get(&Text::from(key)).map(|td| td.is_public);
        }
        self.type_dir_entry(key).map(|e| e.is_public)
    }

    /// Directory-only lookup for a nominal declaring key's generic arity.
    pub fn nominal_generic_arity(&self, declaring_key: &str) -> Option<usize> {
        if let Some(m) = self.as_in_memory() {
            return m.md_declaring_type(declaring_key).map(|td| td.generic_params.len());
        }
        self.lookup_declaring_entry(declaring_key, |entry| Some(entry.generic_arity as usize))
    }

    fn lookup_declaring_entry<T>(
        &self,
        declaring_key: &str,
        accept: impl Fn(&TypeDirEntry) -> Option<T>,
    ) -> Option<T> {
        probe_declaring_keys(declaring_key, |key| {
            let entry = self.type_dir_entry(key)?;
            if entry.declaring_key.as_str() != declaring_key {
                return None;
            }
            accept(entry)
        })
    }

    /// Directory-only lookup for public homonym recovery (`ensure_stdlib_type_loaded`):
    /// finds the lexicographically smallest public type key ending with `.{name}`,
    /// then loads ONLY that 1 winning shard.
    pub fn find_public_homonym(&self, name: &str) -> Option<(Text, &TypeDescriptor)> {
        let suffix = format!(".{name}");
        if let Some(m) = self.as_in_memory() {
            return m
                .types
                .iter()
                .filter(|(k, td)| {
                    td.declared_visibility() == verum_ast::Visibility::Public
                        && k.as_str().ends_with(&suffix)
                })
                .min_by_key(|(k, _)| k.as_str())
                .map(|(k, td)| (k.clone(), td));
        }
        let leaf = name.rsplit('.').next().unwrap_or(name);
        let winner = self
            .type_entries_by_leaf(leaf)
            .into_iter()
            .filter(|e| e.is_public && e.key.as_str().ends_with(&suffix))
            .min_by_key(|e| e.key.as_str())?;
        let td = self.get_type(winner.key.as_str())?;
        Some((winner.key.clone(), td))
    }

    #[inline]
    pub fn type_dir_entry(&self, key: &str) -> Option<&TypeDirEntry> {
        let dir = self.directory.as_deref()?;
        let &idx = self.lookup.as_ref()?.type_key_to_idx.get_borrowed(key)?;
        dir.type_directory.get(idx)
    }

    /// A constructor shadow can be ruled out by the archive namespace,
    /// which differs from the source file used to route the type shard.
    /// Only an exact ABI variant summary carries this information here.
    pub(crate) fn variant_namespace_hint(&self, key: &str) -> Option<&str> {
        let lookup = self.lookup.as_deref()?;
        let &idx = lookup.type_key_to_idx.get_borrowed(key)?;
        let summary = self.variant_ctors()?.get(lookup.variant_by_type_idx[idx]?)?;
        Some(summary.module_path.as_str())
    }

    #[inline]
    pub fn nominal_declaring_key_for(&self, key: &str) -> Option<Text> {
        if let Some(m) = self.as_in_memory() {
            return m.types.get(&Text::from(key)).map(nominal_declaring_key);
        }
        self.type_dir_entry(key).map(|e| e.declaring_key.clone())
    }

    #[inline]
    pub fn module_reexports(&self) -> &OrderedMap<Text, List<(Text, Text, Text)>> {
        if let Some(m) = self.as_in_memory() {
            return &m.module_reexports;
        }
        &self.directory.as_ref().unwrap().module_reexports
    }

    #[inline]
    pub fn blanket_impls(&self) -> &List<(Text, Text, Text)> {
        if let Some(m) = self.as_in_memory() {
            return &m.blanket_impls;
        }
        &self.directory.as_ref().unwrap().blanket_impls
    }

    #[inline]
    pub fn context_declarations(&self) -> &List<Text> {
        if let Some(m) = self.as_in_memory() {
            return &m.context_declarations;
        }
        &self.directory.as_ref().unwrap().context_declarations
    }

    #[inline]
    pub fn context_decl_nodes(&self) -> &OrderedMap<Text, verum_ast::decl::ContextDecl> {
        if let Some(m) = self.as_in_memory() {
            return &m.context_decl_nodes;
        }
        &self.directory.as_ref().unwrap().context_decl_nodes
    }

    #[inline]
    pub fn context_declaring_modules(&self) -> &OrderedMap<Text, Text> {
        if let Some(m) = self.as_in_memory() {
            return &m.context_declaring_modules;
        }
        &self.directory.as_ref().unwrap().context_declaring_modules
    }

    #[inline]
    pub fn declared_context_owners(&self) -> &OrderedSet<Text> {
        if let Some(m) = self.as_in_memory() {
            return &m.declared_context_owners;
        }
        &self.directory.as_ref().unwrap().declared_context_owners
    }

    #[inline]
    pub fn statics(&self) -> &OrderedMap<Text, StaticDescriptor> {
        if let Some(m) = self.as_in_memory() {
            return &m.statics;
        }
        &self.directory.as_ref().unwrap().statics
    }

    #[inline]
    pub fn count_constants(&self) -> &OrderedMap<Text, i64> {
        if let Some(m) = self.as_in_memory() {
            return &m.count_constants;
        }
        &self.directory.as_ref().unwrap().count_constants
    }

    #[inline]
    pub fn nullary_record_factories(&self) -> &OrderedMap<Text, verum_ast::Span> {
        if let Some(m) = self.as_in_memory() {
            return &m.nullary_record_factories;
        }
        &self.directory.as_ref().unwrap().nullary_record_factories
    }

    #[inline]
    pub fn receiver_projection_members(&self) -> &List<(Text, u64)> {
        if let Some(m) = self.as_in_memory() {
            return &m.receiver_projection_members;
        }
        &self.directory.as_ref().unwrap().receiver_projection_members
    }

    #[inline]
    pub fn coercion_markers(&self) -> Option<&[(CoercionMarkerKind, Text)]> {
        self.directory
            .as_deref()
            .map(|d| d.coercion_markers.as_slice())
    }

    #[inline]
    pub fn protocol_companion_blankets(&self) -> Option<&[(u32, u32, Text, Option<(usize, Text)>)]> {
        self.directory
            .as_deref()
            .map(|d| d.protocol_companion_blankets.as_slice())
    }

    #[inline]
    pub fn fn_leaf_display_heads(&self, leaf: &str) -> Option<&[Text]> {
        let dir = self.directory.as_deref()?;
        dir.fn_leaf_display_heads
            .get(&Text::from(leaf))
            .map(List::as_slice)
    }

    #[inline]
    pub fn has_module_or_ancestor(&self, path: &str) -> bool {
        if let Some(lookup) = self.lookup.as_deref() {
            return lookup.module_ancestors.contains_borrowed(path);
        }
        false
    }

    #[inline]
    pub fn module_roots(&self) -> Option<&[Text]> {
        self.directory.as_deref().map(|d| d.module_roots.as_slice())
    }

    #[inline]
    pub fn alias_summaries(&self) -> Option<&[DirectoryAliasSummary]> {
        self.directory
            .as_deref()
            .map(|d| d.alias_summaries.as_slice())
    }

    #[inline]
    pub fn public_consts(&self) -> Option<&[DirectoryConstSummary]> {
        self.directory
            .as_deref()
            .map(|d| d.public_consts.as_slice())
    }

    #[inline]
    pub fn variant_ctors(&self) -> Option<&[DirectoryVariantSummary]> {
        self.directory
            .as_deref()
            .map(|d| d.variant_ctors.as_slice())
    }

    #[inline]
    pub fn nominal_source_owner_digests(&self) -> Option<&OrderedMap<Text, Option<[u8; 32]>>> {
        self.directory
            .as_deref()
            .map(|d| &d.nominal_source_owner_digests)
    }

    #[inline]
    pub fn has_fn_prefix(&self, prefix: &str) -> bool {
        if let Some(m) = self.as_in_memory() {
            let lo = Text::from(format!("{prefix}."));
            let hi = Text::from(format!("{prefix}/"));
            return m.functions.range(lo..hi).next().is_some();
        }
        self.directory
            .as_deref()
            .is_some_and(|d| d.fn_key_prefixes.contains(&Text::from(prefix)))
    }

    #[inline]
    pub fn has_type_prefix(&self, prefix: &str) -> bool {
        if let Some(m) = self.as_in_memory() {
            let lo = Text::from(format!("{prefix}."));
            let hi = Text::from(format!("{prefix}/"));
            return m.types.range(lo..hi).next().is_some();
        }
        self.directory
            .as_deref()
            .is_some_and(|d| d.type_key_prefixes.contains(&Text::from(prefix)))
    }

    #[inline]
    pub fn knows_module_namespace(&self, candidate: &str) -> bool {
        if let Some(m) = self.as_in_memory() {
            let probe = |m_str: &str| -> bool {
                if m_str.is_empty() {
                    return false;
                }
                let lo = Text::from(format!("{m_str}."));
                let hi = Text::from(format!("{m_str}/"));
                let owns_namespace = |entry: &Text, origin: &Option<Text>| {
                    let owner = origin
                        .as_ref()
                        .filter(|owner| !owner.is_empty())
                        .unwrap_or(entry)
                        .as_str();
                    owner == candidate
                        || owner
                            .strip_prefix(candidate)
                            .is_some_and(|suffix| suffix.starts_with('.'))
                };
                m.functions
                    .range(lo.clone()..hi.clone())
                    .any(|(_, d)| owns_namespace(&d.module_path, &d.origin_module_path))
                    || m.types
                        .range(lo..hi)
                        .any(|(_, d)| owns_namespace(&d.module_path, &d.origin_module_path))
            };
            return probe(candidate)
                || candidate
                    .strip_prefix("core.")
                    .is_some_and(|stripped| probe(stripped));
        }
        self.directory
            .as_deref()
            .is_some_and(|d| d.owned_module_namespaces.contains(&Text::from(candidate)))
    }

    #[inline]
    pub fn own_surface_types(&self) -> Option<&OrderedMap<Text, List<Text>>> {
        self.directory.as_deref().map(|d| &d.own_surface_types)
    }

    #[inline]
    pub fn own_surface_free_fns(&self, module: &str) -> Option<&[Text]> {
        self.directory
            .as_deref()?
            .own_surface_free_fns
            .get(&Text::from(module))
            .map(List::as_slice)
    }

    #[inline]
    pub fn defaulted_fns(&self) -> Option<&[(Text, usize)]> {
        self.directory
            .as_deref()
            .map(|d| d.defaulted_fns.as_slice())
    }

    #[inline]
    pub fn has_receiver_exchanges(&self) -> bool {
        if let Some(m) = self.as_in_memory() {
            return !m.receiver_exchanges.is_empty();
        }
        self.directory
            .as_deref()
            .is_some_and(|d| d.has_receiver_exchanges)
    }

    #[inline]
    pub fn has_receiver_projections(&self) -> bool {
        if let Some(m) = self.as_in_memory() {
            return !m.receiver_projections.is_empty();
        }
        self.directory
            .as_deref()
            .is_some_and(|d| d.has_receiver_projections)
    }

    #[inline]
    pub fn runtime_archive(&self) -> Option<ProjectionArchive> {
        if let Some(m) = self.as_in_memory() {
            return m.runtime_archive;
        }
        self.runtime_archive.get().copied()
    }

    /// Return the functions map for a single owner module shard (1 shard max).
    pub fn module_functions(&self, owner: &str) -> Option<&OrderedMap<Text, FunctionDescriptor>> {
        if let Some(m) = self.as_in_memory() {
            return Some(&m.functions);
        }
        let &sid = self.lookup.as_ref()?.module_to_shard.get_borrowed(owner)?;
        let shard = self.load_shard(sid).ok()?;
        Some(&shard.functions)
    }

    /// Return the `ReceiverExchange` for `(owner, start, end, file_id)`, short-circuiting
    /// in 0 shards if `owner` has no exchanges.
    pub fn get_receiver_exchange(&self, site: &(Text, u32, u32, u32)) -> Option<&ReceiverExchange> {
        if let Some(m) = self.as_in_memory() {
            return m.receiver_exchanges.get(site);
        }
        let dir = self.directory.as_deref()?;
        if !dir.has_receiver_exchanges {
            return None;
        }
        let &sid = self
            .lookup
            .as_ref()?
            .module_to_shard
            .get_borrowed(site.0.as_str())?;
        if (dir.shards[sid as usize].flags & SHARD_FLAG_HAS_EXCHANGES) == 0 {
            return None;
        }
        let shard = self.compact_shard(sid).ok()?;
        shard.receiver_exchanges.get(site)
    }

    /// Return the `ReceiverProjection` for `(owner, start, end, file_id)`, short-circuiting
    /// in 0 shards if `owner` has no projections.
    pub fn get_receiver_projection(
        &self,
        site: &(Text, u32, u32, u32),
    ) -> Option<&ReceiverProjection> {
        if let Some(m) = self.as_in_memory() {
            return m.receiver_projections.get(site);
        }
        let dir = self.directory.as_deref()?;
        if !dir.has_receiver_projections {
            return None;
        }
        let &sid = self
            .lookup
            .as_ref()?
            .module_to_shard
            .get_borrowed(site.0.as_str())?;
        if (dir.shards[sid as usize].flags & SHARD_FLAG_HAS_PROJECTIONS) == 0 {
            return None;
        }
        let shard = self.compact_shard(sid).ok()?;
        shard.receiver_projections.get(site)
    }

    /// Return the `SynchronousBody` for `(owner, start, end, file_id)`, short-circuiting
    /// in 0 shards if `owner` has no synchronous bodies.
    pub fn get_synchronous_body(&self, site: &(Text, u32, u32, u32)) -> Option<&SynchronousBody> {
        if let Some(m) = self.as_in_memory() {
            return m.synchronous_bodies.get(site);
        }
        let dir = self.directory.as_deref()?;
        let &sid = self
            .lookup
            .as_ref()?
            .module_to_shard
            .get_borrowed(site.0.as_str())?;
        if (dir.shards[sid as usize].flags & SHARD_FLAG_HAS_SYNC) == 0 {
            return None;
        }
        let shard = self.compact_shard(sid).ok()?;
        shard.synchronous_bodies.get(site)
    }

    pub fn matches_nullary_record_factory(
        &self,
        target: &Text,
        origin: &Text,
        method: &verum_ast::FunctionDecl,
    ) -> bool {
        if let Some(m) = self.as_in_memory() {
            return m.matches_nullary_record_factory(target, origin, method);
        }
        let key = Text::from(format!("{target}.{}", method.name.name));
        let Some(descriptor) = self.get_function(key.as_str()) else {
            return false;
        };
        let Some((owner, name)) = target.rsplit_once('.') else {
            return false;
        };
        owner == origin.as_str()
            && !method.span.is_empty()
            && method.params.is_empty()
            && method.generics.is_empty()
            && method.contexts.is_empty()
            && !method.is_async
            && !method.is_generator
            && !method.is_unsafe
            && !method.is_variadic
            && method.extern_abi.is_none()
            && descriptor.parent_type.as_ref() == Some(target)
            && descriptor
                .origin_module_path
                .as_ref()
                .unwrap_or(&descriptor.module_path)
                == origin
            && descriptor.source_signature.as_deref() == Some(method)
            && descriptor.params.is_empty()
            && descriptor.contexts.is_empty()
            && !descriptor.is_async
            && !descriptor.is_unsafe
            && descriptor.intrinsic_id.is_none()
            && (descriptor.return_type == *target || descriptor.return_type.as_str() == name)
            && self.get_type(target.as_str()).is_some_and(|ty| {
                nominal_declaring_key(ty) == *target
                    && matches!(ty.kind, TypeDescriptorKind::Record { .. })
            })
    }

    pub(crate) fn paired_member(
        &self,
        loader: ProjectionArchive,
        member: &Text,
    ) -> Option<verum_vbc::VbcModule> {
        let archive = loader()?;
        let expected_members = self.receiver_projection_members();
        if archive.index.len() != archive.module_data.len()
            || !expected_members
                .iter()
                .map(|(key, hash)| (key.as_str(), *hash))
                .eq(archive
                    .index
                    .iter()
                    .map(|entry| (entry.name.as_str(), entry.content_hash)))
        {
            return None;
        }
        let mut matches = archive
            .index
            .iter()
            .enumerate()
            .filter(|(_, entry)| entry.name == member.as_str());
        let (index, _) = matches.next()?;
        if matches.next().is_some() {
            return None;
        }
        let module = archive.load_module_by_index(index).ok()?;
        if module.name.as_str() != member.as_str() {
            return None;
        }
        Some(module)
    }

    /// Return the single shard's functions (or all functions for `InMemory`) for
    /// duplicate-span checks on an owner module.
    pub(crate) fn has_other_function_matching<F>(&self, owner_module: &str, pred: F) -> bool
    where
        F: Fn(&Text, &FunctionDescriptor) -> bool,
    {
        if let Some(m) = self.as_in_memory() {
            return m.functions.iter().any(|(k, d)| pred(k, d));
        }
        let Some(lookup) = self.lookup.as_deref() else {
            return false;
        };
        let Some(&sid) = lookup.module_to_shard.get_borrowed(owner_module) else {
            return false;
        };
        let Ok(shard) = self.compact_shard(sid) else {
            return false;
        };
        shard.functions.iter().any(|(k, d)| pred(k, d))
    }

    // ------------------------------------------------------------------------
    // Single-shard demand-decoded lookups (1 shard max, zero clone)
    // ------------------------------------------------------------------------

    pub fn get_type(&self, key: &str) -> Option<&TypeDescriptor> {
        self.type_for_replay(key).map(TypeDescriptorRef::descriptor)
    }

    pub(crate) fn type_for_replay(&self, key: &str) -> Option<TypeDescriptorRef<'_>> {
        if let Some(m) = self.as_in_memory() {
            return m.types.get(&Text::from(key)).map(TypeDescriptorRef::from);
        }
        self.replay_entry(self.type_dir_entry(key)?)
    }

    pub(crate) fn declaring_type_for_replay(&self, declaring_key: &str) -> Option<TypeDescriptorRef<'_>> {
        if let Some(m) = self.as_in_memory() {
            return m.md_declaring_type(declaring_key).map(TypeDescriptorRef::from);
        }
        // A different owner cannot yield a valid match. For a possible match,
        // decode_shard_uncached verifies the actual owner against this exact
        // directory entry. Keep admission inside the probe so a failed shard
        // does not hide a later valid alias.
        self.lookup_declaring_entry(declaring_key, |entry| self.replay_entry(entry))
    }

    fn replay_entry(&self, entry: &TypeDirEntry) -> Option<TypeDescriptorRef<'_>> {
        let shard = self.compact_shard(entry.shard_id).ok()?;
        // decode_shard_uncached validates every published source declaration
        // before OnceLock can expose any member of this shard.
        let descriptor = shard.types.get(entry.key.as_str())?;
        Some(TypeDescriptorRef { descriptor, checked_in: Some(self) })
    }

    pub fn get_protocol(&self, key: &str) -> Option<&ProtocolDescriptor> {
        if let Some(m) = self.as_in_memory() {
            return m.protocols.get(&Text::from(key));
        }
        let &sid = self.lookup.as_ref()?.protocol_to_shard.get_borrowed(key)?;
        let shard = self.compact_shard(sid).ok()?;
        shard.protocols.get(&Text::from(key))
    }

    pub fn get_function(&self, key: &str) -> Option<&FunctionDescriptor> {
        if let Some(m) = self.as_in_memory() {
            return m.functions.get(&Text::from(key));
        }
        let dir = self.directory.as_deref()?;
        let lookup = self.lookup.as_deref()?;
        let sid = lookup.route_function_shard(dir, key)?;
        let shard = self.compact_shard(sid).ok()?;
        shard.functions.get(key)
    }

    pub fn get_inherent_implementations(
        &self,
        owner: &str,
    ) -> Option<&List<AssociatedImplementationSource>> {
        if let Some(m) = self.as_in_memory() {
            return m.inherent_implementations.get(&Text::from(owner));
        }
        let dir = self.directory.as_deref()?;
        let &sid = dir.inherent_owner_shards.get(&Text::from(owner))?;
        let shard = self.compact_shard(sid).ok()?;
        shard.inherent_implementations.get(&Text::from(owner))
    }

    pub fn has_inherent_implementations(&self, owner: &str) -> bool {
        if let Some(m) = self.as_in_memory() {
            return m.inherent_implementations.contains_key(&Text::from(owner));
        }
        self.directory
            .as_deref()
            .is_some_and(|d| d.inherent_owner_shards.contains_key(&Text::from(owner)))
    }

    pub fn get_declaration_type_bindings(
        &self,
        owner: &str,
    ) -> Option<&OrderedMap<Text, Option<Text>>> {
        if let Some(m) = self.as_in_memory() {
            return m.declaration_type_bindings.get(&Text::from(owner));
        }
        let dir = self.directory.as_deref()?;
        let lookup = self.lookup.as_deref()?;
        let sid = lookup
            .module_to_shard
            .get_borrowed(owner)
            .copied()
            .or_else(|| dir.binding_owner_shards.get(&Text::from(owner)).copied())?;
        let shard = self.compact_shard(sid).ok()?;
        shard.declaration_type_bindings.get(&Text::from(owner))
    }

    pub fn get_declaration_context_bindings(
        &self,
        owner: &str,
    ) -> Option<&OrderedMap<Text, Option<Text>>> {
        if let Some(m) = self.as_in_memory() {
            return m.declaration_context_bindings.get(&Text::from(owner));
        }
        let dir = self.directory.as_deref()?;
        let lookup = self.lookup.as_deref()?;
        let sid = lookup
            .module_to_shard
            .get_borrowed(owner)
            .copied()
            .or_else(|| dir.binding_owner_shards.get(&Text::from(owner)).copied())?;
        let shard = self.compact_shard(sid).ok()?;
        shard.declaration_context_bindings.get(&Text::from(owner))
    }

    /// Return every `(global_position, &ImplementationDescriptor)` attached to
    /// `owner_declaring_key`, decoding ONLY the 1–2 shards that hold them.
    /// A missing owner has no candidates. A failed or inconsistent route
    /// cannot prove absence or uniqueness, even if another shard succeeded.
    pub fn implementations_for_owner(
        &self,
        owner: &str,
    ) -> Result<List<(usize, &ImplementationDescriptor)>, Text> {
        if let Some(m) = self.as_in_memory() {
            let mut out = List::new();
            for (pos, imp) in m.implementations.iter().enumerate() {
                let imp_owner = m
                    .types
                    .get(imp.attachment_owner())
                    .map(nominal_declaring_key)
                    .unwrap_or_else(|| imp.attachment_owner().clone());
                if imp_owner.as_str() == owner {
                    out.push((pos, imp));
                }
            }
            return Ok(out);
        }
        let dir = self.directory.as_deref()
            .ok_or_else(|| Text::from("missing implementation directory for sharded metadata"))?;
        let Some(shard_ids) = dir.impl_owner_shards.get(&Text::from(owner)) else {
            return Ok(List::new());
        };
        if shard_ids.is_empty() || shard_ids.len() > dir.shards.len() {
            return Err(format!("VRMETA2 invalid implementation routes for `{owner}`").into());
        }
        let mut seen = Set::new();
        let mut out = List::new();
        for &sid in shard_ids {
            if shard_ids.len() > 1 && !seen.insert(sid) {
                return Err(format!("VRMETA2 duplicate implementation shard {sid} for `{owner}`").into());
            }
            let shard = self.compact_shard(sid)?;
            let before = out.len();
            for (pos, imp) in &shard.implementations {
                let target = imp.attachment_owner();
                let declaring_key = self.type_dir_entry(target)
                    .map_or(target, |entry| &entry.declaring_key);
                if declaring_key.as_str() == owner {
                    if *pos >= dir.total_implementations {
                        return Err(format!("VRMETA2 implementation position {pos} out of range for `{owner}`").into());
                    }
                    out.push((*pos as usize, imp));
                }
            }
            if out.len() == before {
                return Err(format!("VRMETA2 implementation shard {sid} has no entry for `{owner}`").into());
            }
        }
        out.sort_by_key(|(pos, _)| *pos);
        if out.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(format!("VRMETA2 duplicate implementation position for `{owner}`").into());
        }
        Ok(out)
    }

    /// Look up all type directory entries whose leaf name matches `leaf`.
    pub fn type_entries_by_leaf(&self, leaf: &str) -> Vec<&TypeDirEntry> {
        let (Some(dir), Some(lookup)) = (self.directory.as_deref(), self.lookup.as_deref()) else {
            return Vec::new();
        };
        lookup
            .type_leaf_to_idxs
            .get_borrowed(leaf)
            .map(|idxs| idxs.iter().map(|&i| &dir.type_directory[i]).collect())
            .unwrap_or_default()
    }

    /// Look up free function keys matching leaf name `leaf` (0 shards decoded).
    pub fn free_function_keys_by_leaf(&self, leaf: &str) -> &[Text] {
        self.directory
            .as_deref()
            .and_then(|d| d.free_fn_by_leaf.get(&Text::from(leaf)))
            .map(List::as_slice)
            .unwrap_or(&[])
    }

    /// Return a full [`CoreMetadata`] allocation. For `InMemory`, returns the
    /// exact underlying `Arc` (preserving `std::ptr::eq`); for `VRMETA2\0`,
    /// materializes once into `full_cache` (only for legacy/audit/test callers).
    pub fn materialize_full(&self) -> Result<Arc<CoreMetadata>, Text> {
        if let Some(in_mem) = self.as_in_memory() {
            return Ok(Arc::clone(in_mem));
        }
        let res = self.full_cache.get_or_init(|| self.materialize_uncached());
        res.clone()
    }

    /// Borrow the materialized [`CoreMetadata`] with lifetime tied to `&self`,
    /// preserving `std::ptr::eq` identity for `CoreMetadataSnapshot::metadata()`.
    pub fn materialize_full_ref(&self) -> Result<&Arc<CoreMetadata>, Text> {
        if let Some(in_mem) = self.as_in_memory() {
            return Ok(in_mem);
        }
        let res = self.full_cache.get_or_init(|| self.materialize_uncached());
        res.as_ref().map_err(Clone::clone)
    }

    fn materialize_uncached(&self) -> Result<Arc<CoreMetadata>, Text> {
        let dir = self
            .directory
            .as_ref()
            .ok_or_else(|| Text::from("missing VRMETA2 directory"))?;
        let mut types = OrderedMap::new();
        let mut protocols = OrderedMap::new();
        let mut functions = OrderedMap::new();
        let mut indexed_impls: Vec<(u32, ImplementationDescriptor)> =
            Vec::with_capacity(dir.total_implementations as usize);
        let mut inherent_implementations = OrderedMap::new();
        let mut declaration_type_bindings = OrderedMap::new();
        let mut declaration_context_bindings = OrderedMap::new();
        let mut receiver_exchanges = OrderedMap::new();
        let mut receiver_projections = OrderedMap::new();
        let mut synchronous_bodies = OrderedMap::new();

        for sid in 0..dir.shards.len() {
            let shard = self.compact_shard(sid as u16)?;
            for (k, v) in shard.types.iter() {
                types.insert(k.clone(), v.clone());
            }
            for (k, v) in &shard.protocols {
                protocols.insert(k.clone(), v.clone());
            }
            for (k, v) in shard.functions.iter() {
                functions.insert(k.clone(), v.clone());
            }
            for (pos, imp) in &shard.implementations {
                indexed_impls.push((*pos, imp.clone()));
            }
            for (k, v) in &shard.inherent_implementations {
                inherent_implementations.insert(k.clone(), v.clone());
            }
            for (k, v) in &shard.declaration_type_bindings {
                declaration_type_bindings.insert(k.clone(), v.clone());
            }
            for (k, v) in &shard.declaration_context_bindings {
                declaration_context_bindings.insert(k.clone(), v.clone());
            }
            for (k, v) in &shard.receiver_exchanges {
                receiver_exchanges.insert(k.clone(), v.clone());
            }
            for (k, v) in &shard.receiver_projections {
                receiver_projections.insert(k.clone(), v.clone());
            }
            for (k, v) in &shard.synchronous_bodies {
                synchronous_bodies.insert(k.clone(), v.clone());
            }
        }
        indexed_impls.sort_by_key(|(pos, _)| *pos);
        let implementations: List<ImplementationDescriptor> =
            indexed_impls.into_iter().map(|(_, imp)| imp).collect();

        let mut meta = CoreMetadata {
            types,
            type_declaration_order: dir.type_declaration_order.clone(),
            protocols,
            functions,
            implementations,
            inherent_implementations,
            nullary_record_factories: dir.nullary_record_factories.clone(),
            statics: dir.statics.clone(),
            monomorphizations: dir.monomorphizations.clone(),
            version: dir.version,
            content_hash: dir.content_hash,
            context_declarations: dir.context_declarations.clone(),
            context_decl_nodes: dir.context_decl_nodes.clone(),
            context_declaring_modules: dir.context_declaring_modules.clone(),
            module_reexports: dir.module_reexports.clone(),
            declaration_type_bindings,
            blanket_impls: dir.blanket_impls.clone(),
            declared_context_owners: dir.declared_context_owners.clone(),
            declaration_context_bindings,
            count_constants: dir.count_constants.clone(),
            receiver_exchanges,
            receiver_projections,
            receiver_projection_members: dir.receiver_projection_members.clone(),
            runtime_archive: None,
            synchronous_bodies,
        };
        if let Some(&loader) = self.runtime_archive.get() {
            meta.bind_runtime_archive(loader);
        }
        Ok(Arc::new(meta))
    }
}

// ============================================================================
// VRMETA2\0 Encoder
// ============================================================================

fn item_owner_module<'a>(module_path: &'a Text, origin: &'a Option<Text>) -> &'a str {
    origin
        .as_deref()
        .filter(|s| !s.is_empty())
        .unwrap_or(module_path.as_str())
}

fn coercion_marker_kind(protocol: &str) -> Option<CoercionMarkerKind> {
    let leaf = protocol.rsplit('.').next().unwrap_or(protocol);
    match leaf {
        "IntCoercible" => Some(CoercionMarkerKind::IntCoercible),
        "TensorLike" => Some(CoercionMarkerKind::TensorLike),
        "RangeLike" => Some(CoercionMarkerKind::RangeLike),
        "BytewiseFfi" => Some(CoercionMarkerKind::BytewiseFfi),
        "SizedNumeric" => Some(CoercionMarkerKind::SizedNumeric),
        "ArrayCoercible" => Some(CoercionMarkerKind::ArrayCoercible),
        _ => None,
    }
}

fn stdlib_type_order<'a>(metadata: &'a CoreMetadata) -> Vec<(&'a Text, &'a TypeDescriptor)> {
    let mut seen: Set<&'a str> = Set::with_capacity(metadata.types.len());
    let mut out = Vec::with_capacity(metadata.types.len());
    for key in &metadata.type_declaration_order {
        if let Some(v) = metadata.types.get(key) {
            if seen.insert(key.as_str()) {
                out.push((key, v));
            }
        }
    }
    for (k, v) in &metadata.types {
        if seen.insert(k.as_str()) {
            out.push((k, v));
        }
    }
    out
}

/// Encode a validated [`CoreMetadata`] into the sharded `VRMETA2\0` wire format.
///
/// Runs the exact same full descriptor & module-projection validation as v1
/// before writing. Every shard is zstd-compressed (level 3) and checksummed
/// with BLAKE3.
pub fn encode_metadata_v2(metadata: &CoreMetadata) -> Result<Vec<u8>, Text> {
    if metadata.version != CORE_METADATA_VERSION {
        return Err("metadata schema mismatch; rebuild the stdlib metadata archive".into());
    }
    validate_metadata_descriptors(metadata)?;
    let projected = compute_surfaces(metadata, None)
        .map_err(|e| Text::from(format!("validate module exports for VRMETA2: {e}")))?;

    // 1. Collect all deterministic shard module names (sorted).
    let mut shard_names: OrderedSet<Text> = OrderedSet::new();
    shard_names.insert(Text::from("")); // shard 0 = fallback / root items
    for td in metadata.types.values() {
        shard_names.insert(Text::from(item_owner_module(&td.module_path, &td.origin_module_path)));
    }
    for pd in metadata.protocols.values() {
        shard_names.insert(Text::from(pd.module_path.as_str()));
    }
    for fd in metadata.functions.values() {
        shard_names.insert(Text::from(item_owner_module(&fd.module_path, &fd.origin_module_path)));
    }
    for owner in metadata.declaration_type_bindings.keys() {
        shard_names.insert(owner.clone());
    }
    for owner in metadata.declaration_context_bindings.keys() {
        shard_names.insert(owner.clone());
    }
    for site in metadata.receiver_exchanges.keys() {
        shard_names.insert(site.0.clone());
    }
    for site in metadata.receiver_projections.keys() {
        shard_names.insert(site.0.clone());
    }
    for site in metadata.synchronous_bodies.keys() {
        shard_names.insert(site.0.clone());
    }
    for imp in &metadata.implementations {
        if let Some(src) = &imp.source_implementation {
            shard_names.insert(Text::from(src.origin_module()));
        }
    }

    if shard_names.len() > u16::MAX as usize {
        return Err("VRMETA2 shard count exceeds u16::MAX".into());
    }
    let shard_name_list: List<Text> = shard_names.into_iter().collect();
    let mut module_to_shard: Map<Text, u16> = Map::with_capacity(shard_name_list.len());
    for (idx, name) in shard_name_list.iter().enumerate() {
        module_to_shard.insert(name.clone(), idx as u16);
    }
    let mut shards: Vec<ModuleMetadataShard> =
        (0..shard_name_list.len()).map(|_| ModuleMetadataShard::default()).collect();

    // 2. Partition types and build TypeDirEntry table + AliasSummary + VariantSummary + NominalDigests.
    let mut type_directory: List<TypeDirEntry> = List::with_capacity(metadata.types.len());
    let mut type_key_to_shard: Map<Text, u16> = Map::with_capacity(metadata.types.len());
    let mut alias_summaries: List<DirectoryAliasSummary> = List::new();
    let mut nominal_source_owner_digests: OrderedMap<Text, Option<[u8; 32]>> = OrderedMap::new();

    for (key, td) in &metadata.types {
        let owner_mod = item_owner_module(&td.module_path, &td.origin_module_path);
        let sid = *module_to_shard.get_borrowed(owner_mod).unwrap_or(&0);
        let declaring_key = nominal_declaring_key(td);
        let (is_alias, alias_target) = match &td.kind {
            TypeDescriptorKind::Alias { target } => (true, Some(target.clone())),
            _ => (false, None),
        };
        let is_unconditionally_public = td.declared_visibility() == verum_ast::Visibility::Public;
        if is_alias && is_unconditionally_public {
            alias_summaries.push(DirectoryAliasSummary {
                key: key.clone(),
                declaring_key: declaring_key.clone(),
                target: alias_target.clone().unwrap_or_default(),
                generic_param_names: td.generic_params.iter().map(|p| p.name.clone()).collect(),
                has_source_decl: td.source_declaration.is_some(),
                shard_id: sid,
            });
        }
        if !nominal_source_owner_digests.contains_key(&declaring_key) {
            let digest = if let Some(decl) = &td.source_declaration {
                let (owner_prefix, _) = declaring_key.rsplit_once('.').ok_or_else(|| {
                    Text::from("metadata source type declaration requires its declaring module")
                })?;
                let bindings = metadata.declaration_type_bindings.get(&Text::from(owner_prefix));
                Some(compute_nominal_source_digest(decl, bindings)?)
            } else {
                None
            };
            nominal_source_owner_digests.insert(declaring_key.clone(), digest);
        }
        type_key_to_shard.insert(key.clone(), sid);
        type_directory.push(TypeDirEntry {
            key: key.clone(),
            name: td.name.clone(),
            declaring_key,
            module_path: Text::from(owner_mod),
            shard_id: sid,
            generic_arity: td.generic_params.len() as u16,
            is_public: is_unconditionally_public,
            is_alias,
            alias_target,
            has_source_decl: td.source_declaration.is_some(),
        });
        shards[sid as usize].types.insert(key.clone(), td.clone());
    }

    let mut variant_ctors: List<DirectoryVariantSummary> = List::new();
    for (type_name, td) in stdlib_type_order(metadata) {
        if td.source_declaration.is_some()
            || td.declared_visibility() != verum_ast::Visibility::Public
        {
            continue;
        }
        if let TypeDescriptorKind::Variant { cases } = &td.kind {
            variant_ctors.push(DirectoryVariantSummary {
                type_name: type_name.clone(),
                generic_params: td.generic_params.clone(),
                cases: cases.clone(),
                module_path: td.module_path.clone(),
                origin_module_path: td.origin_module_path.clone(),
            });
        }
    }

    // 3. Partition protocols.
    let mut protocol_shards: List<(Text, u16)> = List::with_capacity(metadata.protocols.len());
    for (key, pd) in &metadata.protocols {
        let sid = *module_to_shard.get_borrowed(pd.module_path.as_str()).unwrap_or(&0);
        protocol_shards.push((key.clone(), sid));
        shards[sid as usize].protocols.insert(key.clone(), pd.clone());
    }

    // 4. Partition functions + compute exact prefix-router exceptions + free_fn_by_leaf + public_consts + display heads.
    let mut bare_fn_shards: List<(Text, u16)> = List::new();
    let mut extra_fn_shards: List<(Text, u16)> = List::new();
    let mut free_fn_by_leaf: OrderedMap<Text, List<Text>> = OrderedMap::new();
    let mut public_consts: List<DirectoryConstSummary> = List::new();
    let mut display_heads_set: Map<Text, OrderedSet<Text>> = Map::new();
    let mut module_roots_set: OrderedSet<Text> = OrderedSet::new();

    let mut defaulted_fns: List<(Text, usize)> = List::new();
    let mut own_surface_free_fns_set: Map<Text, OrderedSet<Text>> = Map::new();
    let mut fn_key_prefixes: OrderedSet<Text> = OrderedSet::new();
    let mut type_key_prefixes: OrderedSet<Text> = OrderedSet::new();
    let mut owned_module_namespaces: OrderedSet<Text> = OrderedSet::new();

    let record_key_prefixes = |key: &str, out: &mut OrderedSet<Text>| {
        let mut cur = key;
        while let Some((head, _)) = cur.rsplit_once('.') {
            if !head.is_empty() && !out.insert(Text::from(head)) {
                break;
            }
            cur = head;
        }
    };
    let record_owned_ns = |key: &str, owner: &str, out: &mut OrderedSet<Text>| {
        if owner.is_empty() {
            return;
        }
        let mut cand = owner;
        loop {
            let matches_key = key.starts_with(cand)
                && key.as_bytes().get(cand.len()) == Some(&b'.');
            let matches_stripped = cand.strip_prefix("core.").is_some_and(|stripped| {
                !stripped.is_empty()
                    && key.starts_with(stripped)
                    && key.as_bytes().get(stripped.len()) == Some(&b'.')
            });
            if matches_key || matches_stripped {
                out.insert(Text::from(cand));
            }
            let Some((parent, _)) = cand.rsplit_once('.') else {
                break;
            };
            cand = parent;
        }
    };

    let mut own_surface_types_buckets: Map<Text, OrderedSet<Text>> = Map::new();
    let push_own_surface = |buckets: &mut Map<Text, OrderedSet<Text>>, owner: &Text, name: &Text| {
        let key_str = owner.as_str().strip_prefix("cog.").unwrap_or(owner.as_str());
        let name_str = name.as_str();
        let leaf_str = name_str.rsplit_once('.').map(|(_, l)| l).unwrap_or(name_str);
        if key_str.is_empty() || leaf_str.is_empty() {
            return;
        }
        buckets
            .entry(Text::from(key_str))
            .or_default()
            .insert(Text::from(leaf_str));
    };
    for (key, td) in &metadata.types {
        record_key_prefixes(key.as_str(), &mut type_key_prefixes);
        let owner_mod = item_owner_module(&td.module_path, &td.origin_module_path);
        record_owned_ns(key.as_str(), owner_mod, &mut owned_module_namespaces);
        if td.declared_visibility() == verum_ast::Visibility::Public {
            let raw_owner = td.origin_module_path.as_ref().unwrap_or(&td.module_path);
            push_own_surface(&mut own_surface_types_buckets, raw_owner, &td.name);
        }
    }
    for pd in metadata.protocols.values() {
        let raw_owner = pd.origin_module_path.as_ref().unwrap_or(&pd.module_path);
        push_own_surface(&mut own_surface_types_buckets, raw_owner, &pd.name);
    }
    let own_surface_types: OrderedMap<Text, List<Text>> = own_surface_types_buckets
        .into_iter()
        .map(|(m, names)| (m, names.into_iter().collect()))
        .collect();

    for (key, fd) in &metadata.functions {
        let owner_mod = item_owner_module(&fd.module_path, &fd.origin_module_path);
        record_key_prefixes(key.as_str(), &mut fn_key_prefixes);
        record_owned_ns(key.as_str(), owner_mod, &mut owned_module_namespaces);
        let sid = *module_to_shard.get_borrowed(owner_mod).unwrap_or(&0);
        shards[sid as usize].functions.insert(key.clone(), fd.clone());

        if fd.params.iter().any(|p| p.has_default) {
            let required = fd
                .params
                .iter()
                .filter(|p| p.name.as_str() != "self")
                .take_while(|p| !p.has_default)
                .count();
            defaulted_fns.push((key.clone(), required));
        }

        let k = key.as_str();
        if let Some((prefix, leaf)) = k.rsplit_once('.') {
            if fd.parent_type.is_none() && fd.is_public && !leaf.is_empty() {
                own_surface_free_fns_set
                    .entry(Text::from(prefix))
                    .or_default()
                    .insert(Text::from(leaf));
            }
            let default_sid = module_to_shard
                .get_borrowed(prefix)
                .copied()
                .or_else(|| type_key_to_shard.get_borrowed(prefix).copied())
                .or_else(|| {
                    prefix
                        .rsplit_once('.')
                        .and_then(|(grand, _)| module_to_shard.get_borrowed(grand).copied())
                });
            if default_sid != Some(sid) {
                extra_fn_shards.push((key.clone(), sid));
            }
            let penult_is_module = prefix
                .rsplit('.')
                .next()
                .and_then(|seg| seg.chars().next())
                .is_some_and(|c| c.is_lowercase() || c == '_');
            if fd.parent_type.is_none() || penult_is_module {
                free_fn_by_leaf
                    .entry(Text::from(leaf))
                    .or_default()
                    .push(key.clone());
            }
            if let Some(root) = k.split('.').next() {
                if root.chars().next().is_some_and(|c| c.is_lowercase() || c == '_')
                    && module_roots_set.len() < 64
                {
                    module_roots_set.insert(Text::from(root));
                }
            }
        } else {
            bare_fn_shards.push((key.clone(), sid));
        }

        if fd.is_const && fd.is_public {
            public_consts.push(DirectoryConstSummary {
                qualified_name: key.clone(),
                return_type: fd.return_type.clone(),
                module_path: fd.module_path.clone(),
                origin_module_path: fd.origin_module_path.clone(),
                shard_id: sid,
            });
        }

        let simple = k.rsplit('.').next().unwrap_or(k);
        for part in fd
            .return_type
            .as_str()
            .split(|c: char| !c.is_alphanumeric() && c != '_')
        {
            if part.len() > 1 && part.starts_with(char::is_uppercase) {
                display_heads_set
                    .entry(Text::from(simple))
                    .or_default()
                    .insert(Text::from(part));
            }
        }
    }
    let fn_leaf_display_heads: OrderedMap<Text, List<Text>> = display_heads_set
        .into_iter()
        .map(|(leaf, heads)| (leaf, heads.into_iter().collect()))
        .collect();
    let own_surface_free_fns: OrderedMap<Text, List<Text>> = own_surface_free_fns_set
        .into_iter()
        .map(|(prefix, leaves)| (prefix, leaves.into_iter().collect()))
        .collect();
    let module_roots: List<Text> = module_roots_set.into_iter().collect();

    // 5. Partition implementations + extract coercion_markers & protocol_companion_blankets.
    let mut coercion_markers: List<(CoercionMarkerKind, Text)> = List::new();
    let mut seen_coercions: Set<(CoercionMarkerKind, Text)> = Set::new();
    let mut impl_owner_shards_set: OrderedMap<Text, List<u16>> = OrderedMap::new();
    let mut protocol_companion_blankets: List<(u32, u32, Text, Option<(usize, Text)>)> = List::new();
    const PROTOCOLS_MOD: &str = "core.base.protocols";

    for (pos, imp) in metadata.implementations.iter().enumerate() {
        if let Some(kind) = coercion_marker_kind(imp.protocol.as_str()) {
            if !imp.target_type.is_empty() && seen_coercions.insert((kind, imp.target_type.clone())) {
                coercion_markers.push((kind, imp.target_type.clone()));
            }
        }
        if let Some(src) = &imp.source_implementation {
            if src.origin_module() == PROTOCOLS_MOD && src.blanket_receiver().is_some() {
                if let Ok(decl) = src.declaration_ref() {
                    if let verum_ast::decl::ImplKind::Protocol { protocol, .. } = &decl.kind {
                        let slot = src
                            .blanket_receiver()
                            .map(|(idx, name)| (idx, Text::from(name)));
                        protocol_companion_blankets.push((
                            decl.span.start,
                            decl.span.end,
                            Text::from(protocol.to_string()),
                            slot,
                        ));
                    }
                }
            }
        }
        let owner_decl = metadata
            .types
            .get(imp.attachment_owner())
            .map(nominal_declaring_key)
            .unwrap_or_else(|| imp.attachment_owner().clone());
        let sid = type_key_to_shard
            .get(imp.attachment_owner())
            .copied()
            .or_else(|| type_key_to_shard.get(&owner_decl).copied())
            .or_else(|| {
                imp.source_implementation
                    .as_ref()
                    .and_then(|s| module_to_shard.get_borrowed(s.origin_module()).copied())
            })
            .unwrap_or(0);
        shards[sid as usize].implementations.push((pos as u32, imp.clone()));
        let bucket = impl_owner_shards_set.entry(owner_decl).or_default();
        if !bucket.contains(&sid) {
            bucket.push(sid);
        }
    }

    // 6. Partition inherent_implementations, bindings, exchanges, projections, synchronous_bodies.
    let mut inherent_owner_shards: OrderedMap<Text, u16> = OrderedMap::new();
    for (owner, impls) in &metadata.inherent_implementations {
        let sid = type_key_to_shard
            .get(owner)
            .copied()
            .or_else(|| {
                impls
                    .first()
                    .and_then(|s| module_to_shard.get_borrowed(s.origin_module()).copied())
            })
            .unwrap_or(0);
        inherent_owner_shards.insert(owner.clone(), sid);
        shards[sid as usize]
            .inherent_implementations
            .insert(owner.clone(), impls.clone());
    }

    let mut binding_owner_shards: OrderedMap<Text, u16> = OrderedMap::new();
    for (owner, bindings) in &metadata.declaration_type_bindings {
        let sid = *module_to_shard.get(owner).unwrap_or(&0);
        if shard_name_list[sid as usize] != *owner {
            binding_owner_shards.insert(owner.clone(), sid);
        }
        shards[sid as usize]
            .declaration_type_bindings
            .insert(owner.clone(), bindings.clone());
    }
    for (owner, bindings) in &metadata.declaration_context_bindings {
        let sid = *module_to_shard.get(owner).unwrap_or(&0);
        if shard_name_list[sid as usize] != *owner {
            binding_owner_shards.insert(owner.clone(), sid);
        }
        shards[sid as usize]
            .declaration_context_bindings
            .insert(owner.clone(), bindings.clone());
    }
    for (site, row) in &metadata.receiver_exchanges {
        let sid = *module_to_shard.get(&site.0).unwrap_or(&0);
        shards[sid as usize]
            .receiver_exchanges
            .insert(site.clone(), row.clone());
    }
    for (site, row) in &metadata.receiver_projections {
        let sid = *module_to_shard.get(&site.0).unwrap_or(&0);
        shards[sid as usize]
            .receiver_projections
            .insert(site.clone(), row.clone());
    }
    for (site, row) in &metadata.synchronous_bodies {
        let sid = *module_to_shard.get(&site.0).unwrap_or(&0);
        shards[sid as usize]
            .synchronous_bodies
            .insert(site.clone(), row.clone());
    }

    // 7. Convert pre-projected surfaces to compact DirectoryExport entries.
    let module_exports: OrderedMap<Text, List<DirectoryExport>> = projected
        .into_iter()
        .map(|(module, decls)| {
            let entries = decls
                .into_iter()
                .map(|(name, d)| DirectoryExport {
                    name,
                    kind: d.kind,
                    visibility: d.visibility,
                    owner: d.owner,
                    original: d.original,
                })
                .collect();
            (module, entries)
        })
        .collect();

    // 8. Serialize & zstd-compress each shard.
    let mut compressed_shards: Vec<(Vec<u8>, u32, [u8; 32], u8)> = Vec::with_capacity(shards.len());
    for (idx, shard) in shards.into_iter().enumerate() {
        let mut flags = 0u8;
        if !shard.receiver_exchanges.is_empty() {
            flags |= SHARD_FLAG_HAS_EXCHANGES;
        }
        if !shard.receiver_projections.is_empty() {
            flags |= SHARD_FLAG_HAS_PROJECTIONS;
        }
        if !shard.synchronous_bodies.is_empty() {
            flags |= SHARD_FLAG_HAS_SYNC;
        }
        let raw = bincode_options(MAX_SHARD_BYTES)
            .serialize(&shard)
            .map_err(|e| {
                Text::from(format!(
                    "serialize VRMETA2 shard '{}': {e}",
                    shard_name_list[idx]
                ))
            })?;
        if raw.len() > MAX_SHARD_BYTES {
            return Err(format!(
                "VRMETA2 shard '{}' exceeds byte budget ({} > {})",
                shard_name_list[idx],
                raw.len(),
                MAX_SHARD_BYTES
            )
            .into());
        }
        let compressed = zstd::bulk::compress(&raw, 3)
            .map_err(|e| Text::from(format!("compress VRMETA2 shard: {e}")))?;
        let digest = *blake3::hash(&compressed).as_bytes();
        compressed_shards.push((compressed, raw.len() as u32, digest, flags));
    }

    // 9. Build directory with relative shard offsets (from end of directory).
    let mut cur_rel_offset = 0u64;
    let toc: List<ShardTocEntry> = shard_name_list
        .into_iter()
        .zip(compressed_shards.iter())
        .map(|(module_path, (comp, uncomp_len, digest, flags))| {
            let offset = cur_rel_offset;
            cur_rel_offset += comp.len() as u64;
            ShardTocEntry {
                module_path,
                offset,
                compressed_len: comp.len() as u32,
                uncompressed_len: *uncomp_len,
                blake3: *digest,
                flags: *flags,
            }
        })
        .collect();

    let directory = MetadataDirectory {
        version: metadata.version,
        content_hash: metadata.content_hash,
        total_types: metadata.types.len() as u32,
        total_functions: metadata.functions.len() as u32,
        total_protocols: metadata.protocols.len() as u32,
        total_implementations: metadata.implementations.len() as u32,
        shards: toc,
        type_declaration_order: metadata.type_declaration_order.clone(),
        type_directory,
        protocol_shards,
        bare_fn_shards,
        extra_fn_shards,
        free_fn_by_leaf,
        coercion_markers,
        variant_ctors,
        public_consts,
        alias_summaries,
        module_exports,
        module_reexports: metadata.module_reexports.clone(),
        impl_owner_shards: impl_owner_shards_set,
        inherent_owner_shards,
        binding_owner_shards,
        fn_leaf_display_heads,
        protocol_companion_blankets,
        nominal_source_owner_digests,
        module_roots,
        defaulted_fns,
        own_surface_types,
        own_surface_free_fns,
        fn_key_prefixes,
        type_key_prefixes,
        owned_module_namespaces,
        has_receiver_exchanges: !metadata.receiver_exchanges.is_empty(),
        has_receiver_projections: !metadata.receiver_projections.is_empty(),
        statics: metadata.statics.clone(),
        monomorphizations: metadata.monomorphizations.clone(),
        context_declarations: metadata.context_declarations.clone(),
        context_decl_nodes: metadata.context_decl_nodes.clone(),
        context_declaring_modules: metadata.context_declaring_modules.clone(),
        declared_context_owners: metadata.declared_context_owners.clone(),
        blanket_impls: metadata.blanket_impls.clone(),
        nullary_record_factories: metadata.nullary_record_factories.clone(),
        count_constants: metadata.count_constants.clone(),
        receiver_projection_members: metadata.receiver_projection_members.clone(),
    };

    let raw_dir = bincode_options(MAX_DIRECTORY_BYTES)
        .serialize(&directory)
        .map_err(|e| Text::from(format!("serialize VRMETA2 directory: {e}")))?;
    if raw_dir.len() > MAX_DIRECTORY_BYTES {
        return Err(format!(
            "VRMETA2 directory exceeds byte budget ({} > {})",
            raw_dir.len(),
            MAX_DIRECTORY_BYTES
        )
        .into());
    }
    let dir_compressed = zstd::bulk::compress(&raw_dir, 3)
        .map_err(|e| Text::from(format!("compress VRMETA2 directory: {e}")))?;
    let dir_uncomp_len = raw_dir.len() as u32;

    // 10. Assemble final VRMETA2\0 buffer.
    let total_shards_len: usize = compressed_shards.iter().map(|(c, _, _, _)| c.len()).sum();
    let total_len = CORE_METADATA_V2_HEADER_LEN + dir_compressed.len() + total_shards_len;
    if total_len > MAX_CORE_METADATA_BYTES {
        return Err("VRMETA2 metadata archive exceeds total byte budget".into());
    }
    let mut out = Vec::with_capacity(total_len);
    out.extend_from_slice(CORE_METADATA_V2_MAGIC);
    out.extend_from_slice(&metadata.version.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes()); // flags
    out.extend_from_slice(&metadata.content_hash);
    out.extend_from_slice(&(CORE_METADATA_V2_HEADER_LEN as u64).to_le_bytes());
    out.extend_from_slice(&(dir_compressed.len() as u32).to_le_bytes());
    out.extend_from_slice(&dir_uncomp_len.to_le_bytes());
    debug_assert_eq!(out.len(), CORE_METADATA_V2_HEADER_LEN);
    out.extend_from_slice(&dir_compressed);
    for (comp, _, _, _) in compressed_shards {
        out.extend_from_slice(&comp);
    }
    debug_assert_eq!(out.len(), total_len);
    Ok(out)
}

/// Preserve the archive's probe order: exact, root-stripped, ancestor,
/// root-stripped ancestor, and finally bare. Reuse one scratch buffer for
/// all ancestors. A key alone never establishes the declaration owner.
fn probe_declaring_keys<T>(declaring_key: &str, probe: impl Fn(&str) -> Option<T>) -> Option<T> {
    if let Some(found) = probe(declaring_key) {
        return Some(found);
    }
    let (mut module, name) = declaring_key.rsplit_once('.')?;
    let mut key = Text::with_capacity(declaring_key.len());
    let mut qualified = |prefix: &str| {
        key.clear();
        key.push_str(prefix);
        key.push('.');
        key.push_str(name);
        probe(key.as_str())
    };
    while let Some((parent, _)) = module.rsplit_once('.') {
        if let Some((_, stripped)) = module.split_once('.')
            && let Some(found) = qualified(stripped)
        {
            return Some(found);
        }
        if let Some(found) = qualified(parent) {
            return Some(found);
        }
        module = parent;
    }
    probe(name)
}

/// Shared demand-loaded read surface implemented by both [`CoreMetadata`] and
/// [`CoreMetadataIndex`] so all VBC evidence verifiers run natively without
/// materializing unvisited shards.
pub(crate) trait MetadataLookup {
    fn md_version(&self) -> u32;
    fn md_type(&self, key: &str) -> Option<&TypeDescriptor>;
    fn md_declaring_type(&self, declaring_key: &str) -> Option<&TypeDescriptor>;
    fn md_function(&self, key: &str) -> Option<&FunctionDescriptor>;
    fn md_inherent_implementations(
        &self,
        owner: &str,
    ) -> Option<&List<AssociatedImplementationSource>>;
    fn md_declaration_type_bindings(&self, owner: &str) -> Option<&OrderedMap<Text, Option<Text>>>;
    fn md_count_constant(&self, key: &str) -> Option<&i64>;
    fn md_statics_contains(&self, key: &str) -> bool;
    fn md_receiver_exchange(&self, site: &(Text, u32, u32, u32)) -> Option<&ReceiverExchange>;
    fn md_receiver_projection(&self, site: &(Text, u32, u32, u32)) -> Option<&ReceiverProjection>;
    fn md_synchronous_body(&self, site: &(Text, u32, u32, u32)) -> Option<&SynchronousBody>;
    fn md_has_any_exchanges_or_projections(&self) -> bool;
    fn md_runtime_archive(&self) -> Option<ProjectionArchive>;
    fn md_paired_member(
        &self,
        loader: ProjectionArchive,
        member: &Text,
    ) -> Option<verum_vbc::VbcModule>;
    fn md_has_other_function_matching<F>(&self, owner_module: &str, pred: F) -> bool
    where
        F: Fn(&Text, &FunctionDescriptor) -> bool;
}

impl<T: MetadataLookup> MetadataLookup for Arc<T> {
    #[inline]
    fn md_version(&self) -> u32 {
        (**self).md_version()
    }
    #[inline]
    fn md_type(&self, key: &str) -> Option<&TypeDescriptor> {
        (**self).md_type(key)
    }
    #[inline]
    fn md_declaring_type(&self, declaring_key: &str) -> Option<&TypeDescriptor> {
        (**self).md_declaring_type(declaring_key)
    }
    #[inline]
    fn md_function(&self, key: &str) -> Option<&FunctionDescriptor> {
        (**self).md_function(key)
    }
    #[inline]
    fn md_inherent_implementations(
        &self,
        owner: &str,
    ) -> Option<&List<AssociatedImplementationSource>> {
        (**self).md_inherent_implementations(owner)
    }
    #[inline]
    fn md_declaration_type_bindings(&self, owner: &str) -> Option<&OrderedMap<Text, Option<Text>>> {
        (**self).md_declaration_type_bindings(owner)
    }
    #[inline]
    fn md_count_constant(&self, key: &str) -> Option<&i64> {
        (**self).md_count_constant(key)
    }
    #[inline]
    fn md_statics_contains(&self, key: &str) -> bool {
        (**self).md_statics_contains(key)
    }
    #[inline]
    fn md_receiver_exchange(&self, site: &(Text, u32, u32, u32)) -> Option<&ReceiverExchange> {
        (**self).md_receiver_exchange(site)
    }
    #[inline]
    fn md_receiver_projection(&self, site: &(Text, u32, u32, u32)) -> Option<&ReceiverProjection> {
        (**self).md_receiver_projection(site)
    }
    #[inline]
    fn md_synchronous_body(&self, site: &(Text, u32, u32, u32)) -> Option<&SynchronousBody> {
        (**self).md_synchronous_body(site)
    }
    #[inline]
    fn md_has_any_exchanges_or_projections(&self) -> bool {
        (**self).md_has_any_exchanges_or_projections()
    }
    #[inline]
    fn md_runtime_archive(&self) -> Option<ProjectionArchive> {
        (**self).md_runtime_archive()
    }
    #[inline]
    fn md_paired_member(
        &self,
        loader: ProjectionArchive,
        member: &Text,
    ) -> Option<verum_vbc::VbcModule> {
        (**self).md_paired_member(loader, member)
    }
    #[inline]
    fn md_has_other_function_matching<F>(&self, owner_module: &str, pred: F) -> bool
    where
        F: Fn(&Text, &FunctionDescriptor) -> bool,
    {
        (**self).md_has_other_function_matching(owner_module, pred)
    }
}

impl<T: MetadataLookup + ?Sized> MetadataLookup for &T {
    #[inline]
    fn md_version(&self) -> u32 {
        (**self).md_version()
    }
    #[inline]
    fn md_type(&self, key: &str) -> Option<&TypeDescriptor> {
        (**self).md_type(key)
    }
    #[inline]
    fn md_declaring_type(&self, declaring_key: &str) -> Option<&TypeDescriptor> {
        (**self).md_declaring_type(declaring_key)
    }
    #[inline]
    fn md_function(&self, key: &str) -> Option<&FunctionDescriptor> {
        (**self).md_function(key)
    }
    #[inline]
    fn md_inherent_implementations(
        &self,
        owner: &str,
    ) -> Option<&List<AssociatedImplementationSource>> {
        (**self).md_inherent_implementations(owner)
    }
    #[inline]
    fn md_declaration_type_bindings(&self, owner: &str) -> Option<&OrderedMap<Text, Option<Text>>> {
        (**self).md_declaration_type_bindings(owner)
    }
    #[inline]
    fn md_count_constant(&self, key: &str) -> Option<&i64> {
        (**self).md_count_constant(key)
    }
    #[inline]
    fn md_statics_contains(&self, key: &str) -> bool {
        (**self).md_statics_contains(key)
    }
    #[inline]
    fn md_receiver_exchange(&self, site: &(Text, u32, u32, u32)) -> Option<&ReceiverExchange> {
        (**self).md_receiver_exchange(site)
    }
    #[inline]
    fn md_receiver_projection(&self, site: &(Text, u32, u32, u32)) -> Option<&ReceiverProjection> {
        (**self).md_receiver_projection(site)
    }
    #[inline]
    fn md_synchronous_body(&self, site: &(Text, u32, u32, u32)) -> Option<&SynchronousBody> {
        (**self).md_synchronous_body(site)
    }
    #[inline]
    fn md_has_any_exchanges_or_projections(&self) -> bool {
        (**self).md_has_any_exchanges_or_projections()
    }
    #[inline]
    fn md_runtime_archive(&self) -> Option<ProjectionArchive> {
        (**self).md_runtime_archive()
    }
    #[inline]
    fn md_paired_member(
        &self,
        loader: ProjectionArchive,
        member: &Text,
    ) -> Option<verum_vbc::VbcModule> {
        (**self).md_paired_member(loader, member)
    }
    #[inline]
    fn md_has_other_function_matching<F>(&self, owner_module: &str, pred: F) -> bool
    where
        F: Fn(&Text, &FunctionDescriptor) -> bool,
    {
        (**self).md_has_other_function_matching(owner_module, pred)
    }
}

impl MetadataLookup for CoreMetadata {
    #[inline]
    fn md_version(&self) -> u32 {
        self.version
    }
    #[inline]
    fn md_type(&self, key: &str) -> Option<&TypeDescriptor> {
        self.types.get(&Text::from(key))
    }
    #[inline]
    fn md_declaring_type(&self, declaring_key: &str) -> Option<&TypeDescriptor> {
        probe_declaring_keys(declaring_key, |key| {
            self.md_type(key).filter(|td| nominal_declaring_key(td).as_str() == declaring_key)
        })
    }
    #[inline]
    fn md_function(&self, key: &str) -> Option<&FunctionDescriptor> {
        self.functions.get(&Text::from(key))
    }
    #[inline]
    fn md_inherent_implementations(
        &self,
        owner: &str,
    ) -> Option<&List<AssociatedImplementationSource>> {
        self.inherent_implementations.get(&Text::from(owner))
    }
    #[inline]
    fn md_declaration_type_bindings(&self, owner: &str) -> Option<&OrderedMap<Text, Option<Text>>> {
        self.declaration_type_bindings.get(&Text::from(owner))
    }
    #[inline]
    fn md_count_constant(&self, key: &str) -> Option<&i64> {
        self.count_constants.get(&Text::from(key))
    }
    #[inline]
    fn md_statics_contains(&self, key: &str) -> bool {
        self.statics.contains_key(&Text::from(key))
    }
    #[inline]
    fn md_receiver_exchange(&self, site: &(Text, u32, u32, u32)) -> Option<&ReceiverExchange> {
        self.receiver_exchanges.get(site)
    }
    #[inline]
    fn md_receiver_projection(&self, site: &(Text, u32, u32, u32)) -> Option<&ReceiverProjection> {
        self.receiver_projections.get(site)
    }
    #[inline]
    fn md_synchronous_body(&self, site: &(Text, u32, u32, u32)) -> Option<&SynchronousBody> {
        self.synchronous_bodies.get(site)
    }
    #[inline]
    fn md_has_any_exchanges_or_projections(&self) -> bool {
        !self.receiver_exchanges.is_empty() || !self.receiver_projections.is_empty()
    }
    #[inline]
    fn md_runtime_archive(&self) -> Option<ProjectionArchive> {
        self.runtime_archive
    }
    #[inline]
    fn md_paired_member(
        &self,
        loader: ProjectionArchive,
        member: &Text,
    ) -> Option<verum_vbc::VbcModule> {
        self.paired_member(loader, member)
    }
    fn md_has_other_function_matching<F>(&self, _owner_module: &str, pred: F) -> bool
    where
        F: Fn(&Text, &FunctionDescriptor) -> bool,
    {
        self.functions.iter().any(|(k, d)| pred(k, d))
    }
}

impl MetadataLookup for CoreMetadataIndex {
    #[inline]
    fn md_version(&self) -> u32 {
        self.version()
    }
    #[inline]
    fn md_type(&self, key: &str) -> Option<&TypeDescriptor> {
        self.get_type(key)
    }
    #[inline]
    fn md_declaring_type(&self, declaring_key: &str) -> Option<&TypeDescriptor> {
        self.declaring_type_for_replay(declaring_key).map(TypeDescriptorRef::descriptor)
    }
    #[inline]
    fn md_function(&self, key: &str) -> Option<&FunctionDescriptor> {
        self.get_function(key)
    }
    #[inline]
    fn md_inherent_implementations(
        &self,
        owner: &str,
    ) -> Option<&List<AssociatedImplementationSource>> {
        self.get_inherent_implementations(owner)
    }
    #[inline]
    fn md_declaration_type_bindings(&self, owner: &str) -> Option<&OrderedMap<Text, Option<Text>>> {
        self.get_declaration_type_bindings(owner)
    }
    #[inline]
    fn md_count_constant(&self, key: &str) -> Option<&i64> {
        self.count_constants().get(&Text::from(key))
    }
    #[inline]
    fn md_statics_contains(&self, key: &str) -> bool {
        self.statics().contains_key(&Text::from(key))
    }
    #[inline]
    fn md_receiver_exchange(&self, site: &(Text, u32, u32, u32)) -> Option<&ReceiverExchange> {
        self.get_receiver_exchange(site)
    }
    #[inline]
    fn md_receiver_projection(&self, site: &(Text, u32, u32, u32)) -> Option<&ReceiverProjection> {
        self.get_receiver_projection(site)
    }
    #[inline]
    fn md_synchronous_body(&self, site: &(Text, u32, u32, u32)) -> Option<&SynchronousBody> {
        self.get_synchronous_body(site)
    }
    #[inline]
    fn md_has_any_exchanges_or_projections(&self) -> bool {
        self.has_receiver_exchanges() || self.has_receiver_projections()
    }
    #[inline]
    fn md_runtime_archive(&self) -> Option<ProjectionArchive> {
        self.runtime_archive()
    }
    #[inline]
    fn md_paired_member(
        &self,
        loader: ProjectionArchive,
        member: &Text,
    ) -> Option<verum_vbc::VbcModule> {
        self.paired_member(loader, member)
    }
    fn md_has_other_function_matching<F>(&self, owner_module: &str, pred: F) -> bool
    where
        F: Fn(&Text, &FunctionDescriptor) -> bool,
    {
        self.has_other_function_matching(owner_module, pred)
    }
}
