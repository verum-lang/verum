//! VBC module deserialization.
//!
//! This module provides deserialization of VBC modules from binary format.
//!
//! ## Compression Support
//!
//! VBC files may be compressed using zstd or lz4. The deserializer automatically
//! detects and decompresses compressed sections based on the compression header.

mod implementation;
mod tables;
use tables::Input;

use serde::Deserialize;
use smallvec::SmallVec;

use crate::archive::{
    ArchiveMemberBatch,
    implementation_index::{Candidate, Role, bounded_origin},
};
use crate::compression::decompress;
use crate::encoding::*;
use crate::error::{VbcError, VbcResult};
use crate::format::{
 CompressionAlgorithm, HEADER_SIZE, MAGIC, VERSION_MAJOR, VERSION_MINOR, VbcFlags, VbcHeader,
};
use crate::metadata::{AutodiffGraph, DeviceHints, DistributionMetadata, MlirHints, ShapeMetadata};
use crate::module::{
 CallingConvention, ConstId, Constant, FfiLibrary, FfiStructLayout, FfiSymbol,
 FunctionDescriptor, FunctionId, ModuleDependency, OptimizationHints, ParamDescriptor,
 SourceMap, SourceMapEntry, SpecializationEntry, StringTable, VbcModule,
};
use crate::types::{
 CbgrTier, ContextRef, DeclaredFieldVisibility, FieldDescriptor, Mutability, PropertySet, ProtocolId, ProtocolImpl,
 StringId, TypeDescriptor, TypeId, TypeKind, TypeParamDescriptor, TypeParamId, TypeRef,
 Variance, VariantDescriptor, VariantKind, Visibility,
};

/// Bundle for deserializing FFI tables together.
#[derive(Deserialize)]
struct FfiBundle {
 libraries: Vec<FfiLibrary>,
 symbols: Vec<FfiSymbol>,
 layouts: Vec<FfiStructLayout>,
}

/// Parsed extensions data from the extensions section.
#[derive(Default)]
struct ExtensionsData {
 declaration_type_bindings: crate::declaration_bindings_codec::Bindings,
 shape_metadata: ShapeMetadata,
 device_hints: DeviceHints,
 distribution: DistributionMetadata,
 autodiff_graph: AutodiffGraph,
 mlir_hints: MlirHints,
 ffi_libraries: Vec<FfiLibrary>,
 ffi_symbols: Vec<FfiSymbol>,
 ffi_layouts: Vec<FfiStructLayout>,
 dependencies: Vec<ModuleDependency>,
 /// Cross-module call name table (section bit 0x80). See
 /// `VbcModule::external_function_names` for the contract; mirrored
 /// here so the deserializer can carry it from the legacy `.vbc`
 /// format into the runtime `VbcModule`.
 external_function_names: Vec<(FunctionId, StringId)>,
 /// Mount-rename alias table (Task #11 Phase 3 trailing record).
 /// Mirrors `VbcModule::mount_aliases`; populated only when the
 /// serializer wrote the optional trailing record at the end of the
 /// extensions region.
 mount_aliases: Vec<(StringId, FunctionId, StringId)>,
    /// Module-level tables (T0737), second trailing record. `None` when the
    /// archive predates it — which is how every archive looked from the
    /// module's point of view before, because the reader hardcoded these six
    /// to their defaults no matter what the writer had.
    /// Third trailing record (T0737): cfg keys, monomorphisation variant
    /// sets, theorems, discharge receipts — four more the writer had and the
    /// wire format did not carry.
    #[allow(clippy::type_complexity)]
    module_tables2: Option<(
        Vec<crate::cfg_key::CfgKey>,
        Vec<crate::module::FunctionVariantSet>,
        Vec<crate::module::TheoremEntry>,
        Vec<crate::module::DischargeReceipt>,
    )>,
    #[allow(clippy::type_complexity)]
    module_tables: Option<(
        Vec<(FunctionId, u32)>,
        Vec<(FunctionId, u32)>,
        Vec<StringId>,
        Vec<String>,
        std::collections::HashMap<String, Vec<String>>,
        u32,
    )>,
    typed_facts: crate::typed_facts::TypedExecutionFacts,
}

/// Deserializes a VBC module from binary data.
///
/// **Trust model**: this entry point assumes the input was produced
/// by a trusted compiler / source. It performs structural decoding
/// only — no per-instruction cross-reference validation. Use
/// [`deserialize_module_validated`] for loads from any other source
/// (archives shared across processes, network-loaded modules, files
/// edited by hand).
pub fn deserialize_module(data: &[u8]) -> VbcResult<VbcModule> {
 Ok(decode(data, Input::Module)?.0)
}

/// The private constructor binds the checked string table, callable and
/// source type declarations to this exact module.
/// No mutable access or reusable validity flag escapes to a caller.
pub(crate) struct DecodedModule(
    VbcModule,
    verum_common::Map<u32, crate::module::ExternalTarget>,
);

/// Only the descriptor parser constructs this after the source codec has
/// checked every retained type declaration and structural method. Descriptor
/// correspondence still has to be established against the module strings.
pub(crate) struct DecodedTypeDescriptor(TypeDescriptor);

impl DecodedTypeDescriptor {
    pub(crate) fn descriptor(&self) -> &TypeDescriptor {
        &self.0
    }
}

impl DecodedModule {
 pub(crate) fn module(&self) -> &VbcModule {
  &self.0
 }

 pub(crate) fn into_parts(self) -> (VbcModule, verum_common::Map<u32, crate::module::ExternalTarget>) {
  (self.0, self.1)
 }
}

fn decode(data: &[u8], input: Input<'_>) -> VbcResult<DecodedModule> {
 let mut deserializer = Deserializer::new(data);
 let mut module = deserializer.deserialize(input)?;
 module.prepare_decoded_ids();
 crate::callable_identity::validate_module(&module)
     .map_err(|message| VbcError::Deserialization(message.into_string()))?;
 crate::declaration_bindings_codec::validate_module(&module)
     .map_err(|message| VbcError::Deserialization(message.into_string()))?;
 // T0144: the carried-fact band-resolution map is serde(skip) — a
 // deserialized module (script cache, cog artifacts) recomputes it
 // here so Tier-0 dispatch and AOT lowering resolve band ids the
 // same way a freshly-assembled module does. Unresolved leftovers
 // stay band-encoded and surface through the existing loud paths.
 // Only resolved_band_map changes here. Neither declaration check reads it.
 // The validator independently verifies that map against declarations.
 let targets = module.bind_external_bands(|_, _, _| {});
 Ok(DecodedModule(module, targets))
}

/// Deserializes a VBC module from binary data **and** runs the
/// per-instruction bytecode validator + content-hash verification
/// before returning.
///
/// This is the architectural defense for loading bytecode that may
/// not have come from a trusted source — it does, in order:
///
/// 1. **Structural decode** as in [`deserialize_module`].
/// 2. **Content-hash verification**: recompute `blake3(data[HEADER_SIZE..])`
/// and compare its first 8 bytes to the header's
/// `content_hash`. Pre-fix the field was COMPUTED at
/// serialize time but never CHECKED at deserialize — an
/// attacker could edit a `.vbc` file in place without
/// re-stamping the hash and the loader wouldn't notice.
/// 3. **Per-instruction bytecode validation** via the validator,
/// catching out-of-range `FunctionId` / `ConstId` /
/// `StringId` / `TypeId`, register-bounds violations, branch
/// offsets landing mid-instruction, call-arity mismatches,
/// and decoder failures mid-stream.
///
/// Catches at LOAD time what the interpreter would otherwise catch
/// on execution-reach (best case) or silent state corruption (worst
/// case). Cost is O(N) in total bytes (hash) + O(M) in total
/// instruction count (validator). Use whenever the bytecode source
/// is not the in-process compiler.
///
/// Closes round-1 §3.1 + round-2 §3.1 of the red-team review and
/// activates the previously-INERT `ContentHashMismatch` defense.
pub fn deserialize_module_validated(data: &[u8]) -> VbcResult<VbcModule> {
 deserialize_module_validated_with_options(data, &crate::validate::ValidationOptions::strict())
}

/// Deserialize and validate a single stdlib archive member (such as a `.vbcm`
/// per-module cache entry), verifying both inner hashes and structural
/// bytecode invariants under `Unit::ArchiveMember` (which permits unresolved
/// `ExternalTarget::Imported` cross-module references; T5581).
pub fn deserialize_archive_member_validated(data: &[u8]) -> VbcResult<VbcModule> {
 crate::validate::validate_archive_member(decode_verified(data)?)
}

/// Structural decode and both inner fingerprints, shared by diagnostic
/// inspection, archive loading and executable validation.
pub(crate) fn deserialize_with_verified_hashes(data: &[u8]) -> VbcResult<VbcModule> {
 Ok(decode_verified(data)?.0)
}

pub(crate) fn decode_verified(data: &[u8]) -> VbcResult<DecodedModule> {
 decode_with_hashes(data, Input::Module)
}

pub(crate) fn deserialize_batch_member(
    data: &[u8], batch: &ArchiveMemberBatch<'_>,
) -> VbcResult<VbcModule> {
    crate::validate::validate_archive_member(decode_with_hashes(data, Input::Archive(batch))?)
}

pub(crate) fn decode_interpreter_image(data: &[u8]) -> VbcResult<DecodedModule> {
    decode_with_hashes(data, Input::Interpreter)
}

fn decode_with_hashes(data: &[u8], input: Input<'_>) -> VbcResult<DecodedModule> {
 let decoded = decode(data, input)?;
 verify_content_hash(data, decoded.module().header.content_hash)?;
 verify_dependency_hash(decoded.module())?;
 Ok(decoded)
}

/// Variant of [`deserialize_module_validated`] that honors
/// [`ValidationOptions::skip_hash_check`] and
/// [`ValidationOptions::skip_bytecode_validation`].
///
/// Pre-fix the only validated entry point invoked
/// `verify_content_hash` unconditionally — `ValidationOptions::fast()`
/// (which sets both skip flags) had no way to actually skip hash
/// verification because no caller threaded the options through. This
/// variant closes the gap: callers wanting the inexpensive fast-path
/// pass `ValidationOptions::fast()` and the loader honors both flags
/// in lockstep.
///
/// Caveat: skipping hash verification is a security trade-off, not a
/// validity trade-off — the hash is the only on-disk artefact that
/// flags tampering. Reserve `fast()` for in-process loads from a
/// freshly-serialized module where the bytes can't have been modified
/// since serialization. Cross-process / on-disk loads should keep the
/// strict default.
pub fn deserialize_module_validated_with_options(
 data: &[u8],
 options: &crate::validate::ValidationOptions,
) -> VbcResult<VbcModule> {
 let decoded = if options.skip_hash_check {
  decode(data, Input::Module)?
 } else {
  decode_verified(data)?
 };
 if options.skip_bytecode_validation {
  return Ok(decoded.0);
 }
 crate::validate::validate_decoded_module(decoded, options, None)
}

/// Verifies the content hash carried by the VBC header against a
/// freshly-computed `blake3(data[HEADER_SIZE..])`.
///
/// The hash is over the raw on-wire bytes after the header, which
/// for a compressed module is the COMPRESSED payload — exactly what
/// the serializer hashes (`crates/verum_vbc/src/serialize.rs:153`).
/// This means hash verification can run BEFORE decompression,
/// catching tampering on the disk artifact without paying the
/// decompression cost first.
///
/// Returns `VbcError::ContentHashMismatch { expected, computed }`
/// on mismatch. Bypassed by `ValidationOptions::skip_hash_check =
/// true`; the lenient `deserialize_module` entry point doesn't
/// invoke this check at all.
fn verify_content_hash(data: &[u8], expected: u64) -> VbcResult<()> {
 if data.len() < HEADER_SIZE {
 return Err(VbcError::eof(0, HEADER_SIZE));
 }
 let computed = {
 let hash = blake3::hash(&data[HEADER_SIZE..]);
 // blake3::Hash::as_bytes() always returns a 32-byte buffer;
 // `[..8]` on it is statically safe. `expect` rather than
 // `unwrap_or([0u8; 8])` because the silent-zero fallback would
 // make this verifier ACCEPT any module whose serializer also
 // hit the same fallback (zero hash on both sides matches),
 // defeating the integrity defense. Panic-on-impossible is
 // architecturally correct.
 u64::from_le_bytes(
 hash.as_bytes()[..8]
 .try_into()
 .expect("blake3 always returns 32 bytes; [..8] always fits"),
 )
 };
 if computed != expected {
 return Err(VbcError::ContentHashMismatch { expected, computed });
 }
 Ok(())
}

/// Verifies the dependency hash carried by the VBC header against a
/// freshly-computed `blake3` over the concatenation of each dependency's
/// `hash` field (encoded as little-endian u64).
///
/// This is the dependency-tree-fingerprint defense:
/// `content_hash` covers the bytes-on-disk; `dependency_hash`
/// independently fingerprints the cog-distribution dependency
/// graph so a downstream verifier (cog-resolver, build-cache,
/// reproducibility checker) can compare two modules' dep trees in
/// O(8) without walking the full dependency table.
///
/// Returns `VbcError::DependencyHashMismatch { expected, computed }`
/// on mismatch.
fn verify_dependency_hash(module: &VbcModule) -> VbcResult<()> {
 use crate::encoding::encode_u64;

 let mut dep_data = Vec::with_capacity(module.dependencies.len() * 8);
 for dep in &module.dependencies {
 encode_u64(dep.hash, &mut dep_data);
 }
 let computed = {
 let hash = blake3::hash(&dep_data);
 // Same invariant as `verify_content_hash` — `expect` rather
 // than silent-zero fallback, since matching zeros on both
 // sides would defeat the integrity check.
 u64::from_le_bytes(
 hash.as_bytes()[..8]
 .try_into()
 .expect("blake3 always returns 32 bytes; [..8] always fits"),
 )
 };
 let expected = module.header.dependency_hash;
 if computed != expected {
 return Err(VbcError::DependencyHashMismatch { expected, computed });
 }
 Ok(())
}

/// Architectural upper bounds for module-table counts.
///
/// Hostile bytecode can claim `u32::MAX` (4 billion) for any
/// `*_count` field in the header, triggering a multi-GB
/// `Vec::with_capacity(u32::MAX as usize)` allocation before the
/// deserializer reads a single entry — a memory-amplification
/// denial-of-service. Real-world Verum modules have at most a
/// few thousand entries in any of these tables; the bounds below
/// are 1 M, comfortably above any plausible module while staying
/// far below the wraparound cliff.
///
/// Hit at parse time (before any allocation), each rejection
/// names the offending field for triage.
const MAX_TYPE_TABLE_ENTRIES: u32 = 1 << 20; // 1 048 576
const MAX_FUNCTION_TABLE_ENTRIES: u32 = 1 << 20;
const MAX_CONSTANT_POOL_ENTRIES: u32 = 1 << 20;
const MAX_SPECIALIZATION_TABLE_ENTRIES: u32 = 1 << 20;

/// Descriptor-level architectural upper bounds.
///
/// Within a type / function descriptor, varint-encoded counts
/// (type params, fields, variants, methods, params,
/// contexts, bounds) drive `SmallVec::with_capacity` /
/// `Vec::with_capacity` allocations that have the same memory-
/// amplification surface as the table counts above. Post the
/// varint-canonicality fix (cf1cff4c) the largest accepted
/// varint is `u64::MAX`, which casts to `usize::MAX` on 64-bit
/// platforms — `with_capacity(usize::MAX)` aborts the process
/// in most Rust allocators. Bounds below are tight enough that
/// real-world descriptors stay under them by 1-2 orders of
/// magnitude while still rejecting adversarial inputs early.
const MAX_TYPE_PARAMS_PER_DESCRIPTOR: usize = 64;
const MAX_FIELDS_PER_DESCRIPTOR: usize = 4 * 1024;
const MAX_VARIANTS_PER_DESCRIPTOR: usize = 4 * 1024;
const MAX_METHODS_PER_PROTOCOL_IMPL: usize = crate::module::MAX_CONTEXT_METHODS;
const MAX_ASSOC_TYPES_PER_PROTOCOL_IMPL: usize = 256;

/// Type-param-level architectural upper bounds. Each type
/// parameter can declare protocol bounds (`fn f<T: P + Q>`) and
/// each variant can have its own field list — both varint-driven.
const MAX_BOUNDS_PER_TYPE_PARAM: usize = 64;
const MAX_FIELDS_PER_VARIANT: usize = 1024;

/// Type-reference-level architectural upper bounds. `TypeRef`
/// carries varint-driven counts for instantiation args, function
/// params, and context names — all reachable from hostile
/// bytecode in arbitrarily-deep type expressions.
const MAX_TYPE_REF_INSTANTIATION_ARGS: usize = crate::types::MAX_TYPE_APPLICATION_ARGUMENTS;
const MAX_FN_TYPE_REF_PARAMS: usize = 256;
const MAX_FN_TYPE_REF_CONTEXTS: usize = 32;

/// Constant-pool / specialization / source-map bounds. Each
/// driver is a varint that, post the cf1cff4c canonicality fix,
/// can decode to `u64::MAX`.
const MAX_CONSTANT_ARRAY_LEN: usize = verum_common::const_value::MAX_SEQUENCE_ELEMENTS;
const MAX_SPECIALIZATION_TYPE_ARGS: usize = 64;
const MAX_SOURCE_MAP_FILES: usize = 1 << 16; // 65 536
const MAX_SOURCE_MAP_ENTRIES: usize = 1 << 22; // 4 194 304

/// Maximum decompressed bytecode size for a single module.
///
/// Adversarial bytecode can claim a near-`u32::MAX` decompressed
/// size in the bytecode-section header; the decompressor would
/// `Vec::with_capacity` that amount before reading a byte from
/// the compressed stream. 1 GB is a generous cap — real Verum
/// modules are kilobytes, the embedded stdlib (every core/*.vr
/// compiled) is ~14 MB.
const MAX_DECOMPRESSED_BYTECODE_BYTES: u32 = 1 << 30; // 1 GB

// A protocol source precedes its application scope and descriptor origin.
// Only delay an envelope already known to pass the *same* checked decoder.
// An invalid or unfamiliar envelope follows the ordinary decoder immediately,
// preserving both error order and the limits on malformed input.
const MAX_PENDING_IMPLEMENTATIONS: usize = 256;

struct PendingImplementation<'data, 'source> {
    candidate: Candidate<'source>,
    wire: &'data [u8],
    role: Role,
    row: usize,
}

#[derive(Clone, Copy)]
struct Receiver<'a> {
    batch: &'a ArchiveMemberBatch<'a>,
    name: &'a str,
    kind: TypeKind,
}

impl<'a> Receiver<'a> {
    fn candidate(self, role: Role, wire: &[u8]) -> Option<Candidate<'a>> {
        self.batch.candidate(self.kind, self.name, role, wire)
    }
}

/// VBC module deserializer.
struct Deserializer<'a> {
    /// Input data.
    data: &'a [u8],
    /// Current read position.
    offset: usize,
    /// Parsed header.
    header: Option<VbcHeader>,
    declarations: crate::source_signature_codec::Format,
    type_depth: usize,
    type_nodes_remaining: usize,
}

impl<'a> Deserializer<'a> {
    /// Creates a new deserializer.
 fn new(data: &'a [u8]) -> Self {
 Self {
 data,
 offset: 0,
 header: None,
 declarations: crate::source_signature_codec::Format::Module,
 type_depth: 0,
 type_nodes_remaining: 0,
 }
 }

 /// Deserializes a complete module.
 fn deserialize(&mut self, input: Input<'_>) -> VbcResult<VbcModule> {
 // Only the interpreter can admit a projected executable. Other readers
 // continue to accept exactly the full VBC module format.
 if matches!(input, Input::Interpreter)
     && self.data.starts_with(&crate::source_signature_codec::CACHE_MAGIC)
 {
     self.declarations = crate::source_signature_codec::Format::Executable;
 }
 let header = self.parse_header()?;
 self.header = Some(header.clone());

 // Memory-amplification defense: reject implausibly large
 // table-count fields before any allocation. See the
 // MAX_*_ENTRIES constants above for rationale.
 if header.type_table_count > MAX_TYPE_TABLE_ENTRIES {
 return Err(VbcError::TableTooLarge {
 field: "type_table_count",
 count: header.type_table_count,
 max: MAX_TYPE_TABLE_ENTRIES,
 });
 }
 if header.function_table_count > MAX_FUNCTION_TABLE_ENTRIES {
 return Err(VbcError::TableTooLarge {
 field: "function_table_count",
 count: header.function_table_count,
 max: MAX_FUNCTION_TABLE_ENTRIES,
 });
 }
 if header.constant_pool_count > MAX_CONSTANT_POOL_ENTRIES {
 return Err(VbcError::TableTooLarge {
 field: "constant_pool_count",
 count: header.constant_pool_count,
 max: MAX_CONSTANT_POOL_ENTRIES,
 });
 }
 if header.specialization_table_count > MAX_SPECIALIZATION_TABLE_ENTRIES {
 return Err(VbcError::TableTooLarge {
 field: "specialization_table_count",
 count: header.specialization_table_count,
 max: MAX_SPECIALIZATION_TABLE_ENTRIES,
 });
 }

 // 2. Parse string table
 self.offset = header.string_table_offset as usize;
 let strings = self.parse_string_table(header.string_table_size)?;

 // Get module name
 let name = strings
 .get(StringId(header.module_name_offset))
 .unwrap_or("")
 .to_string();

 // 3–4. Decode both declaration tables before any dependent section.
 let (types, functions) = self.read_tables(&header, &name, &strings, input)?;

 // 5. Parse constant pool
 self.offset = header.constant_pool_offset as usize;
 let mut constants = Vec::with_capacity(header.constant_pool_count as usize);
 for _ in 0..header.constant_pool_count {
 constants.push(self.parse_constant()?);
 }

 // 6. Parse bytecode (with optional decompression)
 self.offset = header.bytecode_offset as usize;
 let bytecode = self.parse_bytecode(header.bytecode_size)?;

 // 7. Parse specialization table
 let mut specializations = Vec::new();
 if header.specialization_table_count > 0 {
 self.offset = header.specialization_table_offset as usize;
 for _ in 0..header.specialization_table_count {
 specializations.push(self.parse_specialization()?);
 }
 }

 // 8. Parse source map (optional)
 let source_map = if header.source_map_offset > 0 && header.source_map_size > 0 {
 self.offset = header.source_map_offset as usize;
 Some(self.parse_source_map()?)
 } else {
 None
 };

 // 9. Parse extensions (tensor metadata, FFI, dependencies)
 let extensions = if header.extensions_offset > 0 && header.extensions_size > 0 {
 self.offset = header.extensions_offset as usize;
 self.parse_extensions(header.extensions_size)?
 } else {
 ExtensionsData::default()
 };

 let (global_ctors, global_dtors, context_names, field_id_to_name, type_field_layouts, user_function_start) =
     extensions.module_tables.unwrap_or_default();
 let (cfg_keys, function_variants, theorems, discharge_receipts) =
     extensions.module_tables2.unwrap_or_default();

 Ok(VbcModule {
     type_identities: Default::default(),
 header,
 name,
 strings,
 resolved_band_map: std::collections::HashMap::new(),
 resolved_protocol_dispatch: std::collections::HashMap::new(),
 clone_method_sid: verum_common::Maybe::None,
 types,
 functions: functions.into(),
 constants,
 bytecode,
 specializations,
 source_map,
 dependencies: extensions.dependencies,
 ffi_libraries: extensions.ffi_libraries,
 ffi_symbols: extensions.ffi_symbols,
 ffi_layouts: extensions.ffi_layouts,
 // Source directory is set during compilation, not deserialization.
 source_dir: None,
 declaration_type_bindings: extensions.declaration_type_bindings,
 // Tensor metadata from extensions section
 shape_metadata: extensions.shape_metadata,
 device_hints: extensions.device_hints,
 distribution: extensions.distribution,
 autodiff_graph: extensions.autodiff_graph,
 mlir_hints: extensions.mlir_hints,
 global_ctors,
 global_dtors,
 context_names,
 field_id_to_name,
 type_field_layouts,
 user_function_start,
 cfg_keys,
 function_variants,
 theorems,
 framework_provenance: crate::module::FrameworkProvenance::default(),
 discharge_receipts,
 external_function_names: extensions.external_function_names,
 // Task #11 Phase 3 — populated from the optional trailing
 // mount_aliases record in the extensions region, or empty
 // for legacy archives that predate the record.
 mount_aliases: extensions.mount_aliases,
 typed_facts: extensions.typed_facts,
 })
 }

 /// Parses and validates the header.
 fn parse_header(&mut self) -> VbcResult<VbcHeader> {
 // Check magic first (only need 4 bytes)
 if self.data.len() < 4 {
 return Err(VbcError::eof(0, 4));
 }

 let magic: [u8; 4] = self.data[0..4].try_into().unwrap();
 if magic != self.declarations.magic() {
 return Err(VbcError::InvalidMagic(magic));
 }

 // Now check full header size
 if self.data.len() < HEADER_SIZE {
 return Err(VbcError::eof(0, HEADER_SIZE));
 }

 self.offset = 4;

 // Version
 let version_major = decode_u16(self.data, &mut self.offset)?;
 let version_minor = decode_u16(self.data, &mut self.offset)?;
 if !crate::format::is_current_version(version_major, version_minor) {
 return Err(VbcError::UnsupportedVersion {
 major: version_major,
 minor: version_minor,
 supported_major: VERSION_MAJOR,
 supported_minor: VERSION_MINOR,
 });
 }

 // Flags
 let flags_bits = decode_u32(self.data, &mut self.offset)?;
 let flags = VbcFlags::from_bits_truncate(flags_bits);

 // Offsets and counts
 let module_name_offset = decode_u32(self.data, &mut self.offset)?;
 let type_table_offset = decode_u32(self.data, &mut self.offset)?;
 let type_table_count = decode_u32(self.data, &mut self.offset)?;
 let function_table_offset = decode_u32(self.data, &mut self.offset)?;
 let function_table_count = decode_u32(self.data, &mut self.offset)?;
 let constant_pool_offset = decode_u32(self.data, &mut self.offset)?;
 let constant_pool_count = decode_u32(self.data, &mut self.offset)?;
 let string_table_offset = decode_u32(self.data, &mut self.offset)?;
 let string_table_size = decode_u32(self.data, &mut self.offset)?;
 let bytecode_offset = decode_u32(self.data, &mut self.offset)?;
 let bytecode_size = decode_u32(self.data, &mut self.offset)?;
 let specialization_table_offset = decode_u32(self.data, &mut self.offset)?;
 let specialization_table_count = decode_u32(self.data, &mut self.offset)?;
 let source_map_offset = decode_u32(self.data, &mut self.offset)?;
 let source_map_size = decode_u32(self.data, &mut self.offset)?;
 let content_hash = decode_u64(self.data, &mut self.offset)?;
 let dependency_hash = decode_u64(self.data, &mut self.offset)?;

 // Extensions
 let extensions_offset = decode_u32(self.data, &mut self.offset)?;
 let extensions_size = decode_u32(self.data, &mut self.offset)?;

 // Validate section bounds
 let file_size = self.data.len();
 self.validate_section_bounds(
 "string_table",
 string_table_offset,
 string_table_size,
 file_size,
 )?;
 self.validate_section_bounds("bytecode", bytecode_offset, bytecode_size, file_size)?;
 if source_map_offset > 0 {
 self.validate_section_bounds(
 "source_map",
 source_map_offset,
 source_map_size,
 file_size,
 )?;
 }
 if extensions_offset > 0 {
 self.validate_section_bounds(
 "extensions",
 extensions_offset,
 extensions_size,
 file_size,
 )?;
 }

 Ok(VbcHeader {
 magic: MAGIC,
 version_major,
 version_minor,
 flags,
 module_name_offset,
 type_table_offset,
 type_table_count,
 function_table_offset,
 function_table_count,
 constant_pool_offset,
 constant_pool_count,
 string_table_offset,
 string_table_size,
 bytecode_offset,
 bytecode_size,
 specialization_table_offset,
 specialization_table_count,
 source_map_offset,
 source_map_size,
 content_hash,
 dependency_hash,
 extensions_offset,
 extensions_size,
 })
 }

 /// Validates section bounds.
 fn validate_section_bounds(
 &self,
 section: &'static str,
 offset: u32,
 size: u32,
 file_size: usize,
 ) -> VbcResult<()> {
 if offset as usize > file_size {
 return Err(VbcError::SectionOutOfBounds {
 section,
 offset,
 file_size,
 });
 }
 let end = offset.checked_add(size).ok_or(VbcError::SectionOverflow {
 section,
 offset,
 size,
 })?;
 if end as usize > file_size {
 return Err(VbcError::SectionOverflow {
 section,
 offset,
 size,
 });
 }
 Ok(())
 }

 /// Establish StringTable::validate_identity while decoding. The section
 /// has a u32 extent. Every prefix and UTF-8 spelling fits within it, so
 /// each accepted start and the final cursor are representable offsets.
 fn parse_string_table(&mut self, size: u32) -> VbcResult<StringTable> {
 let table_start = self.offset;
 // Use checked_add for the section-end calculation — on
 // 32-bit targets the cast `size as usize` covers full u32
 // (4 GB) and adding *offset can overflow. On 64-bit the
 // overflow is unreachable but the checked path is
 // platform-portable and zero-cost when no overflow occurs.
 let end = self
 .offset
 .checked_add(size as usize)
 .ok_or(VbcError::SectionOverflow {
 section: "string_table",
 offset: self.offset as u32,
 size,
 })?;
 if end > self.data.len() {
 return Err(VbcError::SectionOverflow {
 section: "string_table",
 offset: self.offset as u32,
 size,
 });
 }

 let mut table = StringTable::for_decode();
 // A short final prefix cannot consume bytes from the next section.
 let bounded = &self.data[..end];
 while self.offset < end {
 let str_start = self.offset;
 let len = decode_u32(bounded, &mut self.offset)? as usize;

 // Per-string bound: a single string entry larger than
 // the entire string table is structurally malformed,
 // and even a string approaching `u32::MAX` (4 GB) is
 // unreasonable for real Verum module-level strings.
 // `size` itself is bounded by the file size, so a
 // string larger than `size` is always invalid; cap
 // each string at the section size for an explicit
 // diagnostic before the slice is computed.
 if len > size as usize {
 return Err(VbcError::TableTooLarge {
 field: "string_entry_len",
 count: len.min(u32::MAX as usize) as u32,
 max: size,
 });
 }

 let str_end = self
 .offset
 .checked_add(len)
 .ok_or_else(|| VbcError::eof(self.offset, len))?;
 if str_end > end {
 return Err(VbcError::eof(self.offset, len));
 }

 let bytes = &self.data[self.offset..str_end];
 let s = std::str::from_utf8(bytes).map_err(|_| VbcError::InvalidUtf8 {
 offset: str_start as u32,
 error: String::from_utf8(bytes.to_vec()).unwrap_err(),
 })?;

 // The constructor has already reserved offset zero. Reject a different
 // first spelling before appending to that initial four-byte extent.
 // Later duplicates refer to earlier starts and fail the same exact check.
 let start = str_start - table_start;
 if (start == 0 && !s.is_empty()) || table.intern(s).0 as usize != start {
 return Err(VbcError::Deserialization(
 "string table entries must have exact unique offsets and a reserved empty identity; rebuild the VBC artifact".into(),
 ));
 }
 self.offset = str_end;
 }

 if table.serialized_size() != size {
 return Err(VbcError::Deserialization(
 "string table lacks the reserved empty identity; rebuild the VBC artifact".into(),
 ));
 }
 Ok(table)
 }

 /// Parses bytecode with optional decompression.
 ///
 /// # Format
 ///
 /// The bytecode section has a compression header followed by the data:
 /// - `u8`: Compression algorithm (0=None, 1=Zstd, 2=Lz4)
 /// - `u32`: Uncompressed size (only present if algorithm != None)
 /// - `bytes`: Compressed or uncompressed bytecode
 fn parse_bytecode(&mut self, section_size: u32) -> VbcResult<Vec<u8>> {
 // Even an empty uncompressed payload needs the algorithm byte.
 if section_size == 0 {
 return Err(VbcError::InvalidHeader {
 field: "bytecode_size",
 offset: self.offset,
 });
 }
 let section_end =
 self.offset
 .checked_add(section_size as usize)
 .ok_or(VbcError::SectionOverflow {
 section: "bytecode",
 offset: self.offset as u32,
 size: section_size,
 })?;
 if section_end > self.data.len() {
 return Err(VbcError::SectionOverflow {
 section: "bytecode",
 offset: self.offset as u32,
 size: section_size,
 });
 }

 // Keep absolute diagnostic offsets while bounding every header read to
 // this section. A following table cannot supply a missing length byte.
 let bounded = &self.data[..section_end];
 let algorithm_byte = decode_u8(bounded, &mut self.offset)?;
 let algorithm =
 CompressionAlgorithm::try_from(algorithm_byte).map_err(VbcError::UnknownCompression)?;

 match algorithm {
 CompressionAlgorithm::None => {
 let bytecode = bounded[self.offset..].to_vec();
 self.offset = section_end;
 Ok(bytecode)
 }
 CompressionAlgorithm::Zstd | CompressionAlgorithm::Lz4 => {
 // Read uncompressed size
 let uncompressed_size = decode_u32(bounded, &mut self.offset)?;

 // Memory-amplification defense: a hostile compressed
 // section with `uncompressed_size` near `u32::MAX`
 // would cause the decompressor to allocate ~4 GB
 // before reading a byte from the compressed stream.
 if uncompressed_size > MAX_DECOMPRESSED_BYTECODE_BYTES {
 return Err(VbcError::TableTooLarge {
 field: "uncompressed_bytecode_size",
 count: uncompressed_size,
 max: MAX_DECOMPRESSED_BYTECODE_BYTES,
 });
 }

 let compressed = &bounded[self.offset..];
 self.offset = section_end;
 decompress(compressed, algorithm, uncompressed_size)
 }
 }
 }

 /// Read the protocol count without reserving memory from an untrusted count.
 fn parse_protocol_count(&mut self) -> VbcResult<usize> {
 let count = decode_varint(self.data, &mut self.offset)?;
 let minor = self.header.as_ref().map_or(0, |h| h.version_minor);
 // A u32 protocol ID, a method-count varint, and the count varints added
 // by each compatible format version, even for empty collections.
 let minimum_bytes = 5 + usize::from(minor >= 4)
     + usize::from(minor >= 7) + usize::from(minor >= 14)
     + usize::from(minor >= 40) + usize::from(minor >= crate::format::PROTOCOL_IMPLEMENTATION_ARGUMENT_VERSION);
 let maximum = self.data.len().saturating_sub(self.offset) / minimum_bytes;
 if count > maximum as u64 {
 return Err(VbcError::TableTooLarge {
 field: "protocols_count",
 count: count.min(u64::from(u32::MAX)) as u32,
 max: maximum.min(u32::MAX as usize) as u32,
 });
 }
 Ok(count as usize)
 }

 /// Parses a type descriptor.
 fn parse_type_descriptor(
     &mut self, module: &str, strings: &StringTable, batch: Option<&ArchiveMemberBatch<'_>>,
     syntax: &mut implementation::Reader<'_, 'a>,
 ) -> VbcResult<DecodedTypeDescriptor> {
 let id = TypeId(decode_u32(self.data, &mut self.offset)?);
 let name = StringId(decode_u32(self.data, &mut self.offset)?);
 let kind = TypeKind::try_from(decode_u8(self.data, &mut self.offset)?)
 .map_err(VbcError::InvalidTypeKind)?;
 if kind == TypeKind::Function
     && !self.header.as_ref().is_some_and(|header| header.version_minor >= crate::format::FUNCTION_RECEIVER_VERSION) {
     return Err(VbcError::InvalidTypeKind(kind as u8));
 }
 let visibility =
 Visibility::try_from(decode_u8(self.data, &mut self.offset)?).map_err(|_| {
 VbcError::InvalidHeader {
 field: "visibility",
 offset: self.offset,
 }
 })?;
 let size = decode_u32(self.data, &mut self.offset)?;
 let alignment = decode_u32(self.data, &mut self.offset)?;

 // Type parameters
 let type_params_count = decode_varint(self.data, &mut self.offset)? as usize;
 if type_params_count > MAX_TYPE_PARAMS_PER_DESCRIPTOR {
 return Err(VbcError::TableTooLarge {
 field: "type_params_count",
 count: type_params_count.min(u32::MAX as usize) as u32,
 max: MAX_TYPE_PARAMS_PER_DESCRIPTOR as u32,
 });
 }
 let mut type_params = SmallVec::with_capacity(type_params_count);
 for _ in 0..type_params_count {
 type_params.push(self.parse_type_param()?);
 }

 let fields = self.parse_fields("fields_count", MAX_FIELDS_PER_DESCRIPTOR)?;

 // Variants
 let variants_count = decode_varint(self.data, &mut self.offset)?;
 if variants_count > MAX_VARIANTS_PER_DESCRIPTOR as u64 {
     return Err(VbcError::TableTooLarge {
         field: "variants_count",
         count: variants_count.min(u32::MAX as u64) as u32,
         max: MAX_VARIANTS_PER_DESCRIPTOR as u32,
     });
 }
 // Even an empty legacy arm consumes a name, a tag, kind, arity, a
 // payload flag and a field count. Limit the reservation to what fits.
 // Parse each row in order to preserve the first structural diagnostic.
 let variants_count = variants_count as usize;
 let possible = self.data.len().saturating_sub(self.offset) / 12;
 let mut variants = SmallVec::new();
 variants.try_reserve_exact(variants_count.min(possible))
     .map_err(|_| VbcError::Deserialization("variant table allocation failed".into()))?;
 for _ in 0..variants_count {
 variants.push(self.parse_variant()?);
 }

 // Drop/clone functions
 let drop_fn = self.parse_optional_u32()?;
 let clone_fn = self.parse_optional_u32()?;

 let receiver = batch.and_then(|batch| Some(Receiver { batch, name: strings.get(name)?, kind }));
 let mut pending = verum_common::List::new();
 let mut protocols = self.parse_protocol_rows(receiver, Role::Protocol, &mut pending, syntax)?;
 let mut blanket_implementations: verum_common::List<ProtocolImpl> = if kind == crate::types::TypeKind::Protocol
     && self.header.as_ref().is_some_and(|header| header.version_minor >= crate::format::OPEN_PROTOCOL_IMPLEMENTATIONS_VERSION) {
     self.parse_protocol_rows(receiver, Role::Blanket, &mut pending, syntax)?.into_iter().collect()
 } else { verum_common::List::new() };

 // Alias target (Option<TypeRef>) — encoded for every
 // descriptor as discriminant byte + optional payload.
 let alias_target = if decode_u8(self.data, &mut self.offset)? == 1 {
 Some(self.parse_type_ref()?)
 } else {
 None
 };

 // `is_transparent_wrapper` is encoded after `alias_target` as a
 // single-byte flag; legacy archives without this trailing byte
 // (decoded from streams that ran out before reaching it) default
 // to `false` — record-form representation is the safe default.
 let is_transparent_wrapper = if self.offset < self.data.len() {
 decode_u8(self.data, &mut self.offset)? == 1
 } else {
 false
 };

 // v2.9 — ALIAS-TARGET-NAME-CARRY (T0533): version-gated trailing
 // Option<StringId>.  Pre-2.9 archives decode as `None` and keep
 // the legacy TypeRef-only render.  Mirrors `return_type_name`.
 let alias_target_name = if self
 .header
 .as_ref()
 .map_or(0, |h| h.version_minor)
 >= 9
 {
 self.parse_optional_u32()?.map(StringId)
 } else {
 None
 };
 // v2.12 — TYPE-ORIGIN-MODULE carry (T0555): version-gated trailing
 // Option<StringId>. Pre-2.12 archives decode as `None` (entry-name
 // fallback in archive_metadata).
 let origin_module = if self
 .header
 .as_ref()
 .map_or(0, |h| h.version_minor)
 >= 12
 {
 self.parse_optional_u32()?.map(StringId)
 } else {
 None
 };
 let origin = std::cell::LazyCell::new(|| {
     bounded_origin(module, origin_module, |id| strings.get(id))
 });
 for item in pending {
     let row = if item.role == Role::Protocol {
         &mut protocols[item.row]
     } else {
         &mut blanket_implementations[item.row]
     };
     let scope = row.application.as_ref().map(|app| &app.scope);
     row.source_implementation = Some(match item.candidate.resolve(*origin, scope) {
         Some(source) => source,
         None => crate::source_signature_codec::decode_implementation(item.wire)?,
     });
 }
 let declared_layout = if self.header.as_ref().map_or(0, |h| h.version_minor) >= 17 {
     match decode_u8(self.data, &mut self.offset)? {
         0 => None,
         1 => Some(crate::types::DeclaredTypeLayout {
             size: decode_u64(self.data, &mut self.offset)?,
             alignment: decode_u64(self.data, &mut self.offset)?,
         }),
         _ => return Err(VbcError::InvalidHeader { field: "declared_layout", offset: self.offset }),
     }
 } else { None };
 let resource_discipline = if self.header.as_ref().map_or(0, |h| h.version_minor) >= 18 {
     let value = decode_u8(self.data, &mut self.offset)?;
     verum_common::ResourceDiscipline::from_wire(value).ok_or_else(|| VbcError::InvalidHeader {
         field: "resource_discipline",
         offset: self.offset,
     })?
 } else {
     verum_common::ResourceDiscipline::Unknown
 };
 let source_declaration = if self.header.as_ref().map_or(0, |h| h.version_minor) >= 31 {
     match decode_u8(self.data, &mut self.offset)? {
         0 => None,
         1 => {
             let length = decode_varint(self.data, &mut self.offset)?;
             if length > crate::source_signature_codec::MAX_SOURCE_SIGNATURE_BYTES as u64 {
                 return Err(VbcError::Deserialization("source type declaration exceeds byte budget".into()));
             }
             let end = self.offset.checked_add(length as usize)
                 .filter(|end| *end <= self.data.len())
                 .ok_or_else(|| VbcError::Deserialization("truncated source type declaration".into()))?;
             let declaration = crate::source_signature_codec::decode_type(&self.data[self.offset..end], self.declarations)?;
             self.offset = end;
             Some(declaration)
         }
         _ => return Err(VbcError::Deserialization("invalid source type declaration presence tag".into())),
     }
 } else { None };
 let mut source_inherent_implementations = verum_common::List::new();
 if self.header.as_ref().is_some_and(|header| header.version_minor >= 42) {
     let count = decode_varint(self.data, &mut self.offset)?;
     if count > crate::source_signature_codec::MAX_INHERENT_IMPLEMENTATIONS as u64 {
         return Err(VbcError::Deserialization("too many inherent implementation declarations".into()));
     }
     for _ in 0..count {
         let wire = self.source_implementation_bytes()?;
         let candidate = receiver.and_then(|r| r.candidate(Role::Inherent, wire));
         let source = match candidate.and_then(|c| c.resolve(*origin, None)) {
             Some(source) => source,
             None => crate::source_signature_codec::decode_implementation(wire)?,
         };
         if source.is_protocol() {
             return Err(VbcError::Deserialization("inherent carrier contains a protocol implementation".into()));
         }
         source_inherent_implementations.push(source);
     }
 }
 let structural_context_methods = if self.header.as_ref().is_some_and(|header|
     header.version_minor >= crate::format::STRUCTURAL_CONTEXT_METHOD_VERSION) {
     match decode_u8(self.data, &mut self.offset)? {
         0 => None,
         1 => {
             let count = decode_varint(self.data, &mut self.offset)?;
             if count > crate::module::MAX_CONTEXT_METHODS as u64 {
                 return Err(VbcError::Deserialization("too many structural context methods".into()));
             }
             let mut methods = verum_common::List::with_capacity(count as usize);
             for _ in 0..count {
                 let bytes = decode_varint(self.data, &mut self.offset)?;
                 if bytes > crate::source_signature_codec::MAX_SOURCE_SIGNATURE_BYTES as u64 {
                     return Err(VbcError::Deserialization("structural context signature exceeds its size limit".into()));
                 }
                 let data = self.data.get(self.offset..).and_then(|tail| tail.get(..bytes as usize))
                     .ok_or_else(|| VbcError::Deserialization("truncated structural context signature".into()))?;
                 methods.push(crate::source_signature_codec::decode(data, true, self.declarations)?.0);
                 self.offset += bytes as usize;
             }
             Some(methods)
         }
         _ => return Err(VbcError::Deserialization("invalid structural context marker".into())),
     }
 } else { None };
 Ok(DecodedTypeDescriptor(TypeDescriptor {
 structural_context_methods,
 blanket_implementations,
 source_inherent_implementations,
 source_declaration,
 declared_layout,
 resource_discipline,
 id,
 name,
 kind,
 type_params,
 fields,
 variants,
 size,
 alignment,
 drop_fn,
 clone_fn,
 protocols,
 visibility,
 alias_target,
 alias_target_name,
 origin_module,
 is_transparent_wrapper,
 }))
 }

 fn parse_protocol_rows<'src>(
     &mut self, receiver: Option<Receiver<'src>>, role: Role,
     pending: &mut verum_common::List<PendingImplementation<'a, 'src>>,
     syntax: &mut implementation::Reader<'_, 'a>,
 ) -> VbcResult<SmallVec<[ProtocolImpl; 2]>> {
 let count = self.parse_protocol_count()?;
 let mut rows = SmallVec::new();
 for _ in 0..count {
     let row = self.parse_protocol_row(receiver, role, rows.as_slice(), syntax, pending)?;
     rows.push(row);
 }
 Ok(rows)
 }

 fn parse_protocol_row<'src>(
     &mut self, receiver: Option<Receiver<'src>>, role: Role, earlier: &[ProtocolImpl],
     syntax: &mut implementation::Reader<'_, 'a>,
     pending: &mut verum_common::List<PendingImplementation<'a, 'src>>,
 ) -> VbcResult<ProtocolImpl> {
 let protocol = ProtocolId(decode_u32(self.data, &mut self.offset)?);
 let methods_count = decode_varint(self.data, &mut self.offset)? as usize;
 if methods_count > MAX_METHODS_PER_PROTOCOL_IMPL {
 return Err(VbcError::TableTooLarge {
 field: "methods_count",
 count: methods_count.min(u32::MAX as usize) as u32,
 max: MAX_METHODS_PER_PROTOCOL_IMPL as u32,
 });
 }
 let mut methods = Vec::with_capacity(methods_count);
 for _ in 0..methods_count {
 methods.push(decode_u32(self.data, &mut self.offset)?);
 }
 // minor >= 4: associated-type bindings (`type Item = &T;`)
 // — varint count + [u32 name-StringId, TypeRef]*.  Pre-4
 // data has no bindings — default EMPTY (new-reader/old-data
 // quadrant); old-reader/new-data rejects cleanly via
 // is_version_compatible.  Pillar-3 increment 1
 // (ARRAY-ITER-CONCRETIZE-1).
 let associated_types = if self
 .header
 .as_ref()
 .map_or(false, |h| h.version_minor >= 4)
 {
 let assoc_count = decode_varint(self.data, &mut self.offset)? as usize;
 if assoc_count > MAX_ASSOC_TYPES_PER_PROTOCOL_IMPL {
 return Err(VbcError::TableTooLarge {
 field: "assoc_types_count",
 count: assoc_count.min(u32::MAX as usize) as u32,
 max: MAX_ASSOC_TYPES_PER_PROTOCOL_IMPL as u32,
 });
 }
 let mut assoc = Vec::with_capacity(assoc_count);
 for _ in 0..assoc_count {
 let name = StringId(decode_u32(self.data, &mut self.offset)?);
 let tref = self.parse_type_ref()?;
 assoc.push((name, tref));
 }
 assoc
 } else {
 Vec::new()
 };
 let protocol_args_text = if self
 .header
 .as_ref()
 .map_or(false, |h| h.version_minor >= 7)
 {
 let n = decode_varint(self.data, &mut self.offset)? as usize;
 if n > 64 {
 return Err(VbcError::TableTooLarge {
 field: "protocol_args_text",
 count: n.min(u32::MAX as usize) as u32,
 max: 64,
 });
 }
 let mut v = Vec::with_capacity(n);
 for _ in 0..n {
 v.push(StringId(decode_u32(self.data, &mut self.offset)?));
 }
 v
 } else {
 Vec::new()
 };
 // v14: impl generic params with FUNCTION-typed bounds. Same
 // shape and gating as the associated-type bindings above;
 // pre-14 data has none and defaults EMPTY, which is exactly
 // today's behaviour (T0997).
 let type_param_fn_bounds = if self
     .header
     .as_ref()
     .map_or(false, |h| h.version_minor >= 14)
 {
     let n = decode_varint(self.data, &mut self.offset)? as usize;
     if n > MAX_ASSOC_TYPES_PER_PROTOCOL_IMPL {
         return Err(VbcError::TableTooLarge {
             field: "type_param_fn_bounds",
             count: n.min(u32::MAX as usize) as u32,
             max: MAX_ASSOC_TYPES_PER_PROTOCOL_IMPL as u32,
         });
     }
     let mut v = Vec::with_capacity(n);
     for _ in 0..n {
         let name = StringId(decode_u32(self.data, &mut self.offset)?);
         let bound = StringId(decode_u32(self.data, &mut self.offset)?);
         v.push((name, bound));
     }
     v
 } else {
     Vec::new()
 };
 let source_implementation = if self.header.as_ref().map_or(0, |h| h.version_minor) >= 40 {
     match decode_u8(self.data, &mut self.offset)? {
         0 => None,
         1 => {
             let wire = self.source_implementation_bytes()?;
             if pending.len() < MAX_PENDING_IMPLEMENTATIONS
                 && let Some(candidate) = receiver.and_then(|r| r.candidate(role, wire))
             {
                 pending.push(PendingImplementation { candidate, wire, role, row: earlier.len() });
                 None
             } else {
                 Some(syntax.decode(wire, role, earlier)?)
             }
         }
         _ => return Err(VbcError::Deserialization("invalid source implementation presence tag".into())),
     }
 } else { None };
 let application = if self.header.as_ref().is_some_and(|header| header.version_minor >= crate::format::PROTOCOL_IMPLEMENTATION_ARGUMENT_VERSION) {
     match decode_u8(self.data, &mut self.offset)? {
         0 => None,
         1 => {
             let mut scope = [0; 32];
             scope.copy_from_slice(self.data.get(self.offset..self.offset + 32).ok_or_else(|| VbcError::eof(self.offset, 32))?);
             self.offset += 32;
             let count = decode_varint(self.data, &mut self.offset)?;
             let supports_nullary = self.header.as_ref().is_some_and(|header|
                 header.version_minor >= crate::format::NULLARY_IMPLEMENTATION_SCOPE_VERSION);
             if (!supports_nullary && count == 0) || count > MAX_TYPE_REF_INSTANTIATION_ARGS as u64 {
                 return Err(VbcError::Deserialization("invalid applied protocol type argument count".into()));
             }
             let mut arguments = Vec::with_capacity(count as usize);
             for _ in 0..count { arguments.push(self.parse_type_ref()?); }
             Some(crate::types::ImplementationApplication { scope, arguments })
         }
         _ => return Err(VbcError::Deserialization("invalid protocol application presence tag".into())),
     }
 } else { None };
 Ok(ProtocolImpl {
 application,
 source_implementation,
 protocol,
 methods,
 associated_types,
 protocol_args_text,
     type_param_fn_bounds,
 })
 }

 fn source_implementation_bytes(&mut self) -> VbcResult<&'a [u8]> {
     let length = decode_varint(self.data, &mut self.offset)?;
     if length > crate::source_signature_codec::MAX_SOURCE_SIGNATURE_BYTES as u64 {
         return Err(VbcError::Deserialization("source implementation exceeds byte budget".into()));
     }
     let end = self.offset.checked_add(length as usize).filter(|end| *end <= self.data.len())
         .ok_or_else(|| VbcError::Deserialization("truncated source implementation".into()))?;
     let wire = &self.data[self.offset..end];
     self.offset = end;
     Ok(wire)
 }

 /// Parses a type parameter descriptor.
 fn parse_type_param(&mut self) -> VbcResult<TypeParamDescriptor> {
 let name = StringId(decode_u32(self.data, &mut self.offset)?);
 let id = TypeParamId(decode_u16(self.data, &mut self.offset)?);
 let variance =
 Variance::try_from(decode_u8(self.data, &mut self.offset)?).map_err(|_| {
 VbcError::InvalidHeader {
 field: "variance",
 offset: self.offset,
 }
 })?;

 // Bounds
 let bounds_count = decode_varint(self.data, &mut self.offset)? as usize;
 if bounds_count > MAX_BOUNDS_PER_TYPE_PARAM {
 return Err(VbcError::TableTooLarge {
 field: "type_param_bounds_count",
 count: bounds_count.min(u32::MAX as usize) as u32,
 max: MAX_BOUNDS_PER_TYPE_PARAM as u32,
 });
 }
 let mut bounds = SmallVec::with_capacity(bounds_count);
 for _ in 0..bounds_count {
 bounds.push(ProtocolId(decode_u32(self.data, &mut self.offset)?));
 }

 // Default
 let has_default = decode_u8(self.data, &mut self.offset)? != 0;
 let default = if has_default {
 Some(self.parse_type_ref()?)
 } else {
 None
 };

 // minor >= 11: TYPEBOUND-CARRY (T0701 fn-bound leg) — the
 // Function-typed bound structure, mirror of the writer in
 // serialize_type_param.  Pre-11 archives carry none.
 let type_bounds = if self
 .header
 .as_ref()
 .map_or(false, |h| h.version_minor >= 11)
 {
 let tb_count = self.parse_type_count("type_param_type_bounds_count", MAX_BOUNDS_PER_TYPE_PARAM)?;
 // Each bound needs at least a tag. Parse every entry below, even on
 // truncated input, so the first malformed reference retains its error.
 let available = self.data.len().saturating_sub(self.offset);
 let mut tbs = SmallVec::new();
 tbs.try_reserve_exact(tb_count.min(available))
     .map_err(|_| VbcError::Deserialization("type bound allocation failed".into()))?;
 for _ in 0..tb_count {
 tbs.push(self.parse_type_ref()?);
 }
 tbs
 } else {
 smallvec::SmallVec::new()
 };

 Ok(TypeParamDescriptor {
 name,
 id,
 bounds,
 default,
 variance,
     type_bounds,
 })
 }

    /// Records and sum payloads use the same rows with different limits.
    /// Check the original u64 before narrowing, including on 32-bit hosts.
    fn parse_fields(&mut self, field: &'static str, limit: usize) -> VbcResult<crate::types::DescriptorFields> {
        let count = self.parse_type_count(field, limit)?;
        let mut fields = crate::types::DescriptorFields::new();
        if count != 0 {
            // At least a name, a type tag, an offset and a visibility tag.
            // Bound only the reservation. Parse in order so a malformed first
            // field is still reported even when later fields cannot fit.
            let possible = self.data.len().saturating_sub(self.offset) / (4 + 1 + 4 + 1);
            fields.try_reserve_exact(count.min(possible))
                .map_err(|_| VbcError::Deserialization("field table allocation failed".into()))?;
            for _ in 0..count {
                fields.push(self.parse_field()?);
            }
        }
        Ok(fields)
    }

 /// Parses a field descriptor.
 fn parse_field(&mut self) -> VbcResult<FieldDescriptor> {
 let name = StringId(decode_u32(self.data, &mut self.offset)?);
 let type_ref = self.parse_type_ref()?;
 let offset = decode_u32(self.data, &mut self.offset)?;
 let visibility =
 Visibility::try_from(decode_u8(self.data, &mut self.offset)?).map_err(|_| {
 VbcError::InvalidHeader {
 field: "field_visibility",
 offset: self.offset,
 }
 })?;

 // minor >= 3: refinement predicate carriage; older data has no
 // trailing pair — default EMPTY (new-reader/old-data quadrant).
 let (refinement_src, refinement_binding) = if self
 .header
 .as_ref()
 .map_or(false, |h| h.version_minor >= 3)
 {
 (
 StringId(decode_u32(self.data, &mut self.offset)?),
 StringId(decode_u32(self.data, &mut self.offset)?),
 )
 } else {
 (StringId::EMPTY, StringId::EMPTY)
 };

 // v2.9 — UNIFIED-CROSS-MODULE-TYPE-IDENTITY (T0533/T0109): field type
 // NAME; pre-2.9 archives have no trailing name → EMPTY.
 let type_name = if self
 .header
 .as_ref()
 .map_or(false, |h| h.version_minor >= 9)
 {
 StringId(decode_u32(self.data, &mut self.offset)?)
 } else {
 StringId::EMPTY
 };

 let declaration_type = if self.header.as_ref().map_or(0, |h| h.version_minor) >= 18 {
     match decode_u8(self.data, &mut self.offset)? {
         0 => None,
         1 => Some(self.parse_type_ref()?),
         _ => return Err(VbcError::InvalidHeader { field: "field_declaration_type", offset: self.offset }),
     }
 } else { None };
 let declared_visibility = if self.header.as_ref().map_or(0, |h| h.version_minor) >= 25 {
     match decode_u8(self.data, &mut self.offset)? {
         0 => None,
         1 => Some(DeclaredFieldVisibility::Private),
         2 => Some(DeclaredFieldVisibility::Public),
         3 => Some(DeclaredFieldVisibility::Cog),
         4 => Some(DeclaredFieldVisibility::Super),
         5 => Some(DeclaredFieldVisibility::In(StringId(decode_u32(self.data, &mut self.offset)?))),
         6 => Some(DeclaredFieldVisibility::Internal),
         7 => Some(DeclaredFieldVisibility::Protected),
         _ => return Err(VbcError::InvalidHeader { field: "field_declared_visibility", offset: self.offset }),
     }
 } else { None };
 Ok(FieldDescriptor {
 declared_visibility,
 declaration_type,
 name,
 type_ref,
 offset,
 visibility,
 refinement_src,
 refinement_binding,
 type_name,
 })
 }

 /// Parses a variant descriptor.
 fn parse_variant(&mut self) -> VbcResult<VariantDescriptor> {
 let name = StringId(decode_u32(self.data, &mut self.offset)?);
 let tag = decode_u32(self.data, &mut self.offset)?;
 let kind =
 VariantKind::try_from(decode_u8(self.data, &mut self.offset)?).map_err(|_| {
 VbcError::InvalidHeader {
 field: "variant_kind",
 offset: self.offset,
 }
 })?;
 let arity = decode_u8(self.data, &mut self.offset)?;

 // Payload
 let has_payload = decode_u8(self.data, &mut self.offset)? != 0;
 let payload = if has_payload {
 Some(self.parse_type_ref()?)
 } else {
 None
 };

 let fields = self.parse_fields("variant_fields_count", MAX_FIELDS_PER_VARIANT)?;

 let method_dispatch = if self.header.as_ref().is_some_and(|h| h.version_minor >= 33) {
     use verum_ast::method_dispatch::{MethodDispatch, ReceiverKind};
     let bits = decode_u8(self.data, &mut self.offset)?;
     match bits {
         0 => None,
         _ if bits & 0xc0 == 0 && (1..=4).contains(&(bits & 7)) => Some(MethodDispatch {
             receiver: match bits & 7 {
                 1 => ReceiverKind::None, 2 => ReceiverKind::SelfValue,
                 3 => ReceiverKind::SelfRef, _ => ReceiverKind::SelfMut,
             },
             is_async: bits & 8 != 0,
             has_generics: bits & 16 != 0,
             returns_self: bits & 32 != 0,
         }),
         _ => return Err(VbcError::InvalidHeader { field: "protocol_method_dispatch", offset: self.offset }),
     }
 } else { None };

 Ok(VariantDescriptor {
 method_dispatch,
 name,
 tag,
 payload,
 kind,
 arity,
 fields,
 })
 }

 /// Parses a type reference.
 fn parse_type_ref(&mut self) -> VbcResult<TypeRef> {
        if self.type_depth == 0 {
            self.type_nodes_remaining = crate::types::MAX_TYPE_REF_NODES;
        }
        if self.type_depth >= crate::types::MAX_TYPE_REF_DEPTH || self.type_nodes_remaining == 0 {
            return Err(VbcError::Deserialization(
                "type reference exceeds structural resource limit".into(),
            ));
        }
        self.type_depth += 1;
        self.type_nodes_remaining -= 1;
        let result = self.parse_type_ref_inner();
        self.type_depth -= 1;
        result
    }

    fn parse_type_ref_inner(&mut self) -> VbcResult<TypeRef> {
 let tag = decode_u8(self.data, &mut self.offset)?;

 match tag & 0x0F {
 0x01 => {
 let id = TypeId(decode_u32(self.data, &mut self.offset)?);
 Ok(TypeRef::Concrete(id))
 }
 0x02 => {
 let id = TypeParamId(decode_u16(self.data, &mut self.offset)?);
 Ok(TypeRef::Generic(id))
 }
 0x03 => {
 let base = TypeId(decode_u32(self.data, &mut self.offset)?);
 let count = self.parse_type_count("type_ref_instantiation_args", MAX_TYPE_REF_INSTANTIATION_ARGS)?;
 let mut args = Vec::with_capacity(count);
 for _ in 0..count {
 args.push(self.parse_type_ref()?);
 }
 Ok(TypeRef::Instantiated { base, args })
 }
 0x04 if tag == 0x04 || (tag == 0x14 && self.header.as_ref().is_some_and(|header| header.version_minor >= 39)) => {
 let params_count = self.parse_type_count("fn_type_ref_params", MAX_FN_TYPE_REF_PARAMS)?;
 let mut params = Vec::with_capacity(params_count);
 for _ in 0..params_count {
 params.push(self.parse_type_ref()?);
 }
 let return_type = Box::new(self.parse_type_ref()?);
 let ctx_count = self.parse_type_count("fn_type_ref_contexts", MAX_FN_TYPE_REF_CONTEXTS)?;
 let mut contexts = SmallVec::with_capacity(ctx_count);
 for _ in 0..ctx_count {
 contexts.push(ContextRef(decode_u32(self.data, &mut self.offset)?));
 }
 Ok(TypeRef::Function {
     is_async: tag & 0x10 != 0,
 params,
 return_type,
 contexts,
 })
 }
 // The encoder uses bit 4 for mutability and bits 6..7 for CBGR tier.
 // Bit 5 and tier 3 have no meaning in a reference descriptor.
 0x05 if tag & 0x20 == 0 => {
 let mutability = if (tag >> 4) & 0x01 != 0 {
 Mutability::Mutable
 } else {
 Mutability::Immutable
 };
 let tier = match (tag >> 6) & 0x03 {
 0 => CbgrTier::Tier0,
 1 => CbgrTier::Tier1,
 2 => CbgrTier::Tier2,
 _ => return Err(VbcError::InvalidTypeRefTag(tag)),
 };
 let inner = Box::new(self.parse_type_ref()?);
 Ok(TypeRef::Reference {
 inner,
 mutability,
 tier,
 })
 }
 0x06 => {
 let count = decode_varint(self.data, &mut self.offset)?;
 // Every element requires both a tag byte and a node in this same tree.
 // parse_type_ref charges the actual nodes, including all descendants.
 if count > self.type_nodes_remaining as u64 {
     return Err(VbcError::Deserialization("type reference exceeds structural resource limit".into()));
 }
 if count > (self.data.len() - self.offset) as u64 {
     return Err(VbcError::Deserialization("tuple count exceeds available bytes".into()));
 }
 let mut elems = Vec::with_capacity(count as usize);
 for _ in 0..count {
 elems.push(self.parse_type_ref()?);
 }
 Ok(TypeRef::Tuple(elems))
 }
 0x07 => {
 let element = Box::new(self.parse_type_ref()?);
 let length = decode_u64(self.data, &mut self.offset)?;
 Ok(TypeRef::Array { element, length })
 }
 0x08 => {
 let inner = Box::new(self.parse_type_ref()?);
 Ok(TypeRef::Slice(inner))
 }
 // 0x09 represented ambiguous unscoped rank-2 parameter IDs. It must not
 // acquire the new meaning merely because a newer reader loads the file.
 0x0C if tag == 0x0C || (tag == 0x1C && self.header.as_ref().is_some_and(|header| header.version_minor >= 39)) => {
 let type_param_count = decode_u16(self.data, &mut self.offset)?;
 let params_count = self.parse_type_count("rank2_type_ref_params", MAX_FN_TYPE_REF_PARAMS)?;
 let mut params = Vec::with_capacity(params_count);
 for _ in 0..params_count {
 params.push(self.parse_type_ref()?);
 }
 let return_type = Box::new(self.parse_type_ref()?);
 let ctx_count = self.parse_type_count("rank2_type_ref_contexts", MAX_FN_TYPE_REF_CONTEXTS)?;
 let mut contexts = SmallVec::with_capacity(ctx_count);
 for _ in 0..ctx_count {
 contexts.push(ContextRef(decode_u32(self.data, &mut self.offset)?));
 }
 Ok(TypeRef::Rank2Function {
     is_async: tag & 0x10 != 0,
 type_param_count,
 params,
 return_type,
 contexts,
 })
 }
 0x0A => {
     let base = Box::new(self.parse_type_ref()?);
     let len = decode_varint(self.data, &mut self.offset)?;
     if len > (self.data.len() - self.offset) as u64 {
         return Err(VbcError::InvalidTypeRefTag(tag));
     }
     let end = self.offset + len as usize;
     let assoc = String::from_utf8_lossy(&self.data[self.offset..end]).into_owned();
     self.offset = end;
     Ok(TypeRef::AssociatedProjection { base, assoc, qualifier: None, args: Vec::new() })
 }
 0x0E if self.header.as_ref().is_some_and(|header| header.version_minor >= 38) => {
     let base = Box::new(self.parse_type_ref()?);
     let qualifier = match decode_u8(self.data, &mut self.offset)? {
         0 => None,
         1 => Some(crate::types::ProtocolApplication {
             protocol: ProtocolId(decode_u32(self.data, &mut self.offset)?),
             args: self.parse_application_arguments()?,
         }),
         _ => return Err(VbcError::Deserialization("invalid projection qualifier tag".into())),
     };
     let length = decode_varint(self.data, &mut self.offset)?;
     let end = usize::try_from(length).ok().and_then(|length| self.offset.checked_add(length))
         .filter(|end| *end <= self.data.len())
         .ok_or(VbcError::InvalidTypeRefTag(tag))?;
     let assoc = std::str::from_utf8(&self.data[self.offset..end])
         .map_err(|_| VbcError::InvalidTypeRefTag(tag))?.to_owned();
     self.offset = end;
     let args = self.parse_application_arguments()?;
     if assoc.is_empty() { return Err(VbcError::InvalidTypeRefTag(tag)); }
     Ok(TypeRef::AssociatedProjection { base, qualifier, assoc, args })
 }
 0x00 if tag == 0x10 && self.header.as_ref().is_some_and(|header| header.version_minor >= 55) => {
     let bounds_count = self.parse_dynamic_count()?;
     let bounds = (0..bounds_count).map(|_| self.parse_protocol_application()).collect::<VbcResult<_>>()?;
     let binding_count = self.parse_dynamic_count()?;
     let mut bindings = verum_common::List::new();
     for _ in 0..binding_count {
         let owner = self.parse_protocol_application()?;
         let length = decode_varint(self.data, &mut self.offset)?;
         let end = usize::try_from(length).ok().and_then(|length| self.offset.checked_add(length))
             .filter(|end| *end <= self.data.len())
             .ok_or(VbcError::InvalidTypeRefTag(tag))?;
         let member = std::str::from_utf8(&self.data[self.offset..end])
             .map_err(|_| VbcError::InvalidTypeRefTag(tag))?.into();
         self.offset = end;
         let value = self.parse_type_ref()?;
         bindings.push(crate::types::DynamicAssociatedBinding {owner, member, value});
     }
     Ok(TypeRef::Dynamic(crate::types::DynamicProtocolType {bounds, bindings}))
 }
 0x0F if self.header.as_ref().is_some_and(|header| header.version_minor >= 48) =>
     crate::const_sequence::ConstSequence::decode(self.data, &mut self.offset).map(TypeRef::ConstSequence),
 0x0B => {
     // ConstValue(i64) — CONST-GENERIC-VALUE-CARRY-1 (format 2.8).
     let v = decode_u64(self.data, &mut self.offset)? as i64;
     Ok(TypeRef::ConstValue(v))
 }
 0x0D if self.header.as_ref().is_some_and(|header| header.version_minor >= 36) => Ok(TypeRef::RecordFieldProjection {
     owner: TypeId(decode_u32(self.data, &mut self.offset)?),
     ordinal: decode_u32(self.data, &mut self.offset)?,
 }),
 _ => Err(VbcError::InvalidTypeRefTag(tag)),
 }
 }

    fn parse_type_count(&mut self, field: &'static str, limit: usize) -> VbcResult<usize> {
        let count = decode_varint(self.data, &mut self.offset)?;
        if count > limit as u64 {
            return Err(VbcError::TableTooLarge {
                field,
                count: count.min(u64::from(u32::MAX)) as u32,
                max: limit as u32,
            });
        }
        Ok(count as usize)
    }

    fn parse_dynamic_count(&mut self) -> VbcResult<usize> {
        let count = decode_varint(self.data, &mut self.offset)?;
        if count > self.type_nodes_remaining as u64 {
            return Err(VbcError::Deserialization(
                "dynamic protocol exceeds structural resource limit".into(),
            ));
        }
        self.type_nodes_remaining -= count as usize;
        Ok(count as usize)
    }

    fn parse_protocol_application(&mut self) -> VbcResult<crate::types::ProtocolApplication> {
        Ok(crate::types::ProtocolApplication {
            protocol: ProtocolId(decode_u32(self.data, &mut self.offset)?),
            args: self.parse_application_arguments()?,
        })
    }

    fn parse_application_arguments(&mut self) -> VbcResult<Vec<TypeRef>> {
     let count = decode_varint(self.data, &mut self.offset)?;
     if count > MAX_TYPE_REF_INSTANTIATION_ARGS as u64 {
         return Err(VbcError::TableTooLarge { field: "type_application_args",
             count: count.min(u64::from(u32::MAX)) as u32,
             max: MAX_TYPE_REF_INSTANTIATION_ARGS as u32 });
     }
     (0..count).map(|_| self.parse_type_ref()).collect()
 }

 /// Parses a function descriptor.
 fn parse_function_descriptor(
     &mut self,
     signatures: &mut crate::source_signature_codec::table::Reader,
 ) -> VbcResult<FunctionDescriptor> {
 let id = FunctionId(decode_u32(self.data, &mut self.offset)?);
 let name = StringId(decode_u32(self.data, &mut self.offset)?);
 let parent_type = self.parse_optional_u32()?.map(TypeId);
 let visibility =
 Visibility::try_from(decode_u8(self.data, &mut self.offset)?).map_err(|_| {
 VbcError::InvalidHeader {
 field: "func_visibility",
 offset: self.offset,
 }
 })?;

 let flags = decode_u8(self.data, &mut self.offset)?;
 let is_gpu_only = flags & crate::format::FUNCTION_GPU_ONLY != 0;
 crate::format::check_gpu_only_version(
     self.header.as_ref().map_or(0, |header| header.version_minor),
     is_gpu_only,
 ).map_err(|message| VbcError::Deserialization(message.into_string()))?;
 let has_invocation_binders = flags & 0x40 != 0;
 if has_invocation_binders && !self.header.as_ref().is_some_and(|h| h.version_minor >= crate::format::RANKED_CLOSURE_VERSION) {
     return Err(VbcError::Deserialization("locally quantified closure requires VBC minor 128".into()));
 }
 let owned_value_parameters = flags & 0x10 != 0;
 let has_closure_environment = flags & 0x20 != 0;
 if has_closure_environment && !self.header.as_ref().is_some_and(|h| h.version_minor >= 61) {
     return Err(VbcError::Deserialization("closure environment convention requires VBC minor 61".into()));
 }
 if owned_value_parameters && !self.header.as_ref().is_some_and(|h| h.version_minor >= 60) {
     return Err(VbcError::Deserialization("owned parameter convention requires VBC minor 60".into()));
 }
 let is_inline_candidate = flags & 0x01 != 0;
 let is_generic = flags & 0x02 != 0;
 let is_generator = flags & 0x04 != 0;
 // Bit 3 carried no declaration authority before v2.24.
 let has_source_body = self.header.as_ref().is_some_and(|h| h.version_minor >= 24)
     && flags & 0x08 != 0;

 let properties = PropertySet::from_bits_truncate(decode_u16(self.data, &mut self.offset)?);

 let bytecode_offset = decode_u32(self.data, &mut self.offset)?;
 let bytecode_length = decode_u32(self.data, &mut self.offset)?;
 let locals_count = decode_u16(self.data, &mut self.offset)?;
 let register_count = decode_u16(self.data, &mut self.offset)?;
 let max_stack = decode_u16(self.data, &mut self.offset)?;
 let closure_capture_count = if has_closure_environment {
     Some(decode_u16(self.data, &mut self.offset)?)
 } else { None };
 let invocation_type_params = if has_invocation_binders {
     let count = decode_u16(self.data, &mut self.offset)?;
     if count == 0 || !has_closure_environment {
         return Err(VbcError::Deserialization("invalid locally quantified closure roster".into()));
     }
     count
 } else { 0 };

 // Type parameters — same bound as type-descriptor's
 // type_params, since both describe the same generic
 // signature shape.
 let type_params_count = decode_varint(self.data, &mut self.offset)? as usize;
 if type_params_count > MAX_TYPE_PARAMS_PER_DESCRIPTOR {
 return Err(VbcError::TableTooLarge {
 field: "fn_type_params_count",
 count: type_params_count.min(u32::MAX as usize) as u32,
 max: MAX_TYPE_PARAMS_PER_DESCRIPTOR as u32,
 });
 }
 let mut type_params = SmallVec::with_capacity(type_params_count);
 for _ in 0..type_params_count {
 type_params.push(self.parse_type_param()?);
 }

 // Parameters — reuses MAX_FN_TYPE_REF_PARAMS since a
 // function descriptor and a function-type ref describe
 // the same parameter-list shape.
 let params_count = decode_varint(self.data, &mut self.offset)? as usize;
 if params_count > MAX_FN_TYPE_REF_PARAMS {
 return Err(VbcError::TableTooLarge {
 field: "fn_params_count",
 count: params_count.min(u32::MAX as usize) as u32,
 max: MAX_FN_TYPE_REF_PARAMS as u32,
 });
 }
 let mut params = SmallVec::with_capacity(params_count);
 for _ in 0..params_count {
 let param_name = StringId(decode_u32(self.data, &mut self.offset)?);
 let type_ref = self.parse_type_ref()?;
 let is_mut = decode_u8(self.data, &mut self.offset)? != 0;
 let default = self.parse_optional_u32()?.map(ConstId);
 params.push(ParamDescriptor {
 name: param_name,
 type_ref,
 is_mut,
 default,
 type_name: StringId::EMPTY,
 });
 }

 // Return type
 let return_type = self.parse_type_ref()?;

 // Contexts — same bound as fn-type-ref contexts.
 let ctx_count = decode_varint(self.data, &mut self.offset)? as usize;
 if ctx_count > MAX_FN_TYPE_REF_CONTEXTS {
 return Err(VbcError::TableTooLarge {
 field: "fn_contexts_count",
 count: ctx_count.min(u32::MAX as usize) as u32,
 max: MAX_FN_TYPE_REF_CONTEXTS as u32,
 });
 }
 let mut contexts = SmallVec::with_capacity(ctx_count);
 for _ in 0..ctx_count {
 contexts.push(ContextRef(decode_u32(self.data, &mut self.offset)?));
 }

 // Generator metadata (if is_generator flag is set)
 let (yield_type, suspend_point_count) = if is_generator {
 let has_yield_type = decode_u8(self.data, &mut self.offset)? != 0;
 let yield_type = if has_yield_type {
 Some(self.parse_type_ref()?)
 } else {
 None
 };
 let suspend_point_count = decode_u16(self.data, &mut self.offset)?;
 (yield_type, suspend_point_count)
 } else {
 (None, 0)
 };

 // #87 — intrinsic-name marker (trailing optional StringId).
 // Legacy archives stopped after `suspend_point_count`;
 // missing trailing bytes default to `None`.  See
 // `FunctionDescriptor::intrinsic_name`.
 let intrinsic_name = if self.offset < self.data.len() {
 self.parse_optional_u32()?.map(StringId)
 } else {
 None
 };

 // #97 — is_const marker (trailing single byte).  Legacy
 // archives stopped after intrinsic_name; missing trailing
 // byte defaults to `false`.  See `FunctionDescriptor::is_const`.
 let is_const = if self.offset < self.data.len() {
 decode_u8(self.data, &mut self.offset)? != 0
 } else {
 false
 };

 // v2.2 — FUNC-REGISTRY-QUALIFICATION-1: trailing register→owner-type hints.
 // VARIABLE length, so gate on the format minor rather than the
 // `offset < data.len()` heuristic (a stray varint length read from the next
 // section would be garbage).  minor <= 1 archives have no such bytes →
 // default empty.  A short/corrupt buffer errors naturally when a per-hint
 // decode runs past the end.
 let fmt_minor = self.header.as_ref().map_or(0, |h| h.version_minor);
 let register_type_hints = if fmt_minor >= 2 {
 let count = decode_varint(self.data, &mut self.offset)? as usize;
 let mut hints = Vec::with_capacity(count.min(4096));
 for _ in 0..count {
 let register = decode_u16(self.data, &mut self.offset)?;
 let type_name = StringId(decode_u32(self.data, &mut self.offset)?);
 hints.push(crate::module::RegisterTypeHint { register, type_name });
 }
 hints
 } else {
 Vec::new()
 };

 // v2.6 — RETNAME-CARRY-1: source-level return-type name (optional
 // StringId).  Version-gated; pre-6 archives decode as `None` and
 // the loader keeps the legacy TypeRef re-derivation.
 let return_type_name = if fmt_minor >= 6 {
 self.parse_optional_u32()?.map(StringId)
 } else {
 None
 };

 // v2.10 — PARAMNAME-CARRY: per-param source-verbatim declared type
 // spellings (see `ParamDescriptor::type_name`).  Self-describing:
 // varint count then one optional StringId per param; zipped onto
 // the params already decoded above.  Pre-10 archives have no such
 // bytes → every param keeps `StringId::EMPTY`.
 if fmt_minor >= 10 {
 let carry_count = decode_varint(self.data, &mut self.offset)? as usize;
 if carry_count > MAX_FN_TYPE_REF_PARAMS {
 return Err(VbcError::TableTooLarge {
 field: "fn_param_type_name_count",
 count: carry_count.min(u32::MAX as usize) as u32,
 max: MAX_FN_TYPE_REF_PARAMS as u32,
 });
 }
 for i in 0..carry_count {
 let carried = self.parse_optional_u32()?.map(StringId);
 if let (Some(slot), Some(sid)) = (params.get_mut(i), carried) {
 let slot: &mut ParamDescriptor = slot;
 slot.type_name = sid;
 }
 }
 }

 // v2.13 — FN-ORIGIN-MODULE carry: version-gated trailing
 // Option<StringId>, the free-function twin of v2.12's type-side
 // field.  Pre-2.13 archives decode as `None` (entry-name fallback
 // in archive_metadata).
 let origin_module = if fmt_minor >= 13 {
 self.parse_optional_u32()?.map(StringId)
 } else {
 None
 };

 // v2.16: older descriptors end before this count. Never try to read the
 // following function as an optional trailing field.
 let mut explicit_type_param_ids = Vec::new();
 if fmt_minor >= 16 {
 let count = decode_varint(self.data, &mut self.offset)? as usize;
 if count > MAX_FN_TYPE_REF_PARAMS {
 return Err(VbcError::TableTooLarge {
 field: "fn_explicit_type_param_count",
 count: count.min(u32::MAX as usize) as u32,
 max: MAX_FN_TYPE_REF_PARAMS as u32,
 });
 }
 for _ in 0..count {
 let id = self.parse_optional_u32()?;
 if id.is_some_and(|id| id > u16::MAX as u32) {
 return Err(VbcError::TableTooLarge {
 field: "fn_explicit_type_param_id", count: id.unwrap(), max: u16::MAX as u32,
 });
 }
 explicit_type_param_ids.push(id.map(|id| TypeParamId(id as u16)));
 }
 }

 let value_uses = if fmt_minor >= 20 {
     use verum_common::value_use::{
         BindingId, DuplicationOperation, ValueUseEvent, ValueUseId, ValueUseOperation,
         ValueUseSite,
     };
     let count = decode_varint(self.data, &mut self.offset)? as usize;
     if count > crate::value_use::MAX_VALUE_USES {
         return Err(VbcError::TableTooLarge {
             field: "fn_value_uses",
             count: count.min(u32::MAX as usize) as u32,
             max: crate::value_use::MAX_VALUE_USES as u32,
         });
     }
     if count == 0 {
         None
     } else {
         let end = self
             .offset
             .checked_add(32)
             .filter(|end| *end <= self.data.len())
             .ok_or_else(|| VbcError::eof(self.offset, 32))?;
         let mut body_hash = [0; 32];
         body_hash.copy_from_slice(&self.data[self.offset..end]);
         self.offset = end;
         let end = self.offset.checked_add(32).ok_or_else(|| {
             VbcError::Deserialization("value-use signature hash overflow".into())
         })?;
         if end > self.data.len() {
             return Err(VbcError::Deserialization(
                 "truncated value-use signature hash".into(),
             ));
         }
         let mut signature_hash = [0; 32];
         signature_hash.copy_from_slice(&self.data[self.offset..end]);
         self.offset = end;
         let mut uses = verum_common::List::with_capacity(count);
         for index in 0..count {
             let id = ValueUseId(decode_u32(self.data, &mut self.offset)?);
             if id.0 != index as u32 {
                 return Err(VbcError::Deserialization(
                     "unordered value-use IDs".to_owned(),
                 ));
             }
             let binding = BindingId(decode_u32(self.data, &mut self.offset)?);
             let destination = self.parse_optional_u32()?.map(BindingId);
             let site = match decode_u8(self.data, &mut self.offset)? {
                 0 => ValueUseSite::Local,
                 1 => ValueUseSite::Argument(decode_u16(self.data, &mut self.offset)?),
                 2 => ValueUseSite::Return,
                 _ => {
                     return Err(VbcError::Deserialization(
                         "invalid value-use site".to_owned(),
                     ));
                 }
             };
             let operation = match decode_u8(self.data, &mut self.offset)? {
                 0 => ValueUseOperation::Unknown,
                 1 => ValueUseOperation::Borrow,
                 2 => ValueUseOperation::Copy(DuplicationOperation::Carrier),
                 3 => ValueUseOperation::Copy(DuplicationOperation::ValueCopy),
                 4 => ValueUseOperation::Transfer,
                 _ => {
                     return Err(VbcError::Deserialization(
                         "invalid value-use operation".to_owned(),
                     ));
                 }
             };
             let instruction = decode_u32(self.data, &mut self.offset)?;
             let operand = crate::instruction::Reg(decode_u16(self.data, &mut self.offset)?);
             let declaration_type = match decode_u8(self.data, &mut self.offset)? {
                 0 => None,
                 1 => Some(self.parse_type_ref()?),
                 _ => {
                     return Err(VbcError::Deserialization(
                         "invalid value-use type presence".to_owned(),
                     ));
                 }
             };
             uses.push(crate::value_use::ValueUseReceipt {
                 event: ValueUseEvent {
                     id,
                     binding,
                     destination,
                     site,
                     operation,
                 },
                 instruction,
                 operand,
                 declaration_type,
             });
         }
         Some(crate::value_use::ValueUsePlan {
             body_hash,
             signature_hash,
             uses,
         })
     }
 } else {
     None
 };
 let semantic_params = if fmt_minor >= 23 {
     match decode_u8(self.data, &mut self.offset)? {
         0 => None,
         1 => {
             let count = decode_varint(self.data, &mut self.offset)? as usize;
             if count > MAX_FN_TYPE_REF_PARAMS {
                 return Err(VbcError::TableTooLarge {
                     field: "fn_semantic_param_count", count: count.min(u32::MAX as usize) as u32,
                     max: MAX_FN_TYPE_REF_PARAMS as u32,
                 });
             }
             if count != params.len() {
                 return Err(VbcError::Deserialization("semantic parameter roster arity mismatch".into()));
             }
             let mut slots = verum_common::List::with_capacity(count);
             for _ in 0..count {
                 slots.push(match decode_u8(self.data, &mut self.offset)? {
                     0 => None,
                     1 => Some(self.parse_type_ref()?),
                     _ => return Err(VbcError::Deserialization("invalid semantic parameter slot".into())),
                 });
             }
             Some(slots)
         }
         _ => return Err(VbcError::Deserialization("invalid semantic parameter presence".into())),
     }
 } else { None };
 let semantic_return = if fmt_minor >= 27 {
     match decode_u8(self.data, &mut self.offset)? {
         0 => None,
         1 => Some(self.parse_type_ref()?),
         _ => return Err(VbcError::Deserialization("invalid semantic result presence".into())),
     }
 } else { None };
 let source_signature = if fmt_minor >= 30 {
     signatures.read(self.data, &mut self.offset, parent_type.is_some(), params.len())?
 } else { None };
 let declaration_identity = if fmt_minor >= 43 {
     match decode_u8(self.data, &mut self.offset)? {
         0 => None,
         1 => {
             let source_name = StringId(decode_u32(self.data, &mut self.offset)?);
             let lexical_parent = match decode_u8(self.data, &mut self.offset)? {
                 0 => None,
                 1 => Some(FunctionId(decode_u32(self.data, &mut self.offset)?)),
                 _ => return Err(VbcError::Deserialization("invalid lexical parent presence".into())),
             };
             Some(crate::module::CallableDeclarationIdentity { source_name, lexical_parent })
         }
         _ => return Err(VbcError::Deserialization("invalid callable identity presence".into())),
     }
 } else { None };
 let source_receiver = if fmt_minor >= 58 {
     match decode_u8(self.data, &mut self.offset)? {
         0 => None,
         1 => Some(self.parse_type_ref()?),
         _ => return Err(VbcError::Deserialization("invalid declared receiver presence".into())),
     }
 } else { None };
 let source_definition = if fmt_minor >= 58 {
     match decode_u8(self.data, &mut self.offset)? {
         0 => None,
         1 => {
             let version = decode_u16(self.data, &mut self.offset)?;
             if version != verum_ast::source_definition::VERSION || !has_source_body {
                 return Err(VbcError::Deserialization("invalid source definition identity".into()));
             }
             let end = self.offset.checked_add(32).filter(|end| *end <= self.data.len())
                 .ok_or_else(|| VbcError::Deserialization("truncated source definition identity".into()))?;
             let mut digest = [0; 32];
             digest.copy_from_slice(&self.data[self.offset..end]);
             self.offset = end;
             let implementation_scope = match decode_u8(self.data, &mut self.offset)? {
                 0 => None,
                 1 => {
                     let end = self.offset.checked_add(32).filter(|end| *end <= self.data.len())
                         .ok_or_else(|| VbcError::Deserialization("truncated implementation scope identity".into()))?;
                     let mut scope = [0; 32];
                     scope.copy_from_slice(&self.data[self.offset..end]);
                     self.offset = end;
                     Some(scope)
                 }
                 _ => return Err(VbcError::Deserialization("invalid implementation scope presence".into())),
             };
             Some(crate::module::SourceDefinitionIdentity { version, digest, implementation_scope })
         }
         _ => return Err(VbcError::Deserialization("invalid source definition identity presence".into())),
     }
 } else { None };
 let descriptor = FunctionDescriptor {
 source_receiver,
 source_definition,
 declaration_identity,
 has_source_body,
 owned_value_parameters,
 closure_capture_count,
 invocation_type_params,
 semantic_params,
 semantic_return,
 source_signature,
 value_uses,
 explicit_type_param_ids,
 id,
 name,
 parent_type,
 type_params,
 params,
 return_type,
 contexts,
 properties,
 bytecode_offset,
 bytecode_length,
 locals_count,
 register_count,
 max_stack,
 is_inline_candidate,
 is_generic,
 visibility,
 is_generator,
 yield_type,
 suspend_point_count,
 calling_convention: CallingConvention::C, // Default to C convention
 optimization_hints: OptimizationHints::default(),
 instructions: None,
 func_id_base: 0,
 debug_variables: Vec::new(),
 is_test: false,
 is_gpu_only,
 intrinsic_name,
 is_const,
 register_type_hints,
 return_type_name,
 origin_module,
 };
 crate::parameter_convention::validate_body(&descriptor)
     .map_err(|message| VbcError::Deserialization(message.into_string()))?;
 Ok(descriptor)
 }

 /// Parses a constant.
 fn parse_constant(&mut self) -> VbcResult<Constant> {
 let tag = decode_u8(self.data, &mut self.offset)?;
 match tag {
 0x01 => Ok(Constant::Int(decode_i64(self.data, &mut self.offset)?)),
 0x02 => Ok(Constant::Float(decode_f64(self.data, &mut self.offset)?)),
 0x03 => Ok(Constant::String(StringId(decode_u32(
 self.data,
 &mut self.offset,
 )?))),
 0x04 => Ok(Constant::Type(self.parse_type_ref()?)),
 0x05 => Ok(Constant::Function(FunctionId(decode_u32(
 self.data,
 &mut self.offset,
 )?))),
 0x06 => Ok(Constant::Protocol(ProtocolId(decode_u32(
 self.data,
 &mut self.offset,
 )?))),
 0x07 => {
 let count = decode_varint(self.data, &mut self.offset)? as usize;
 if count > MAX_CONSTANT_ARRAY_LEN {
 return Err(VbcError::TableTooLarge {
 field: "constant_array_count",
 count: count.min(u32::MAX as usize) as u32,
 max: MAX_CONSTANT_ARRAY_LEN as u32,
 });
 }
 let mut items = Vec::with_capacity(count);
 for _ in 0..count {
 items.push(ConstId(decode_u32(self.data, &mut self.offset)?));
 }
 Ok(Constant::Array(items))
 }
 0x08 => {
 let bytes = decode_bytes(self.data, &mut self.offset)?;
 Ok(Constant::Bytes(bytes))
 }
 // T0272: 128-bit integer constant — hi u64, lo u64, sign byte.
 0x09 => {
 let hi = decode_u64(self.data, &mut self.offset)?;
 let lo = decode_u64(self.data, &mut self.offset)?;
 let signed = decode_u8(self.data, &mut self.offset)? != 0;
 Ok(Constant::Int128 {
 raw: ((hi as u128) << 64) | (lo as u128),
 signed,
 })
 }
 _ => Err(VbcError::InvalidConstantTag(tag)),
 }
 }

 /// Parses a specialization entry.
 fn parse_specialization(&mut self) -> VbcResult<SpecializationEntry> {
 let generic_fn = FunctionId(decode_u32(self.data, &mut self.offset)?);
 let hash = decode_u64(self.data, &mut self.offset)?;
 let bytecode_offset = decode_u32(self.data, &mut self.offset)?;
 let bytecode_length = decode_u32(self.data, &mut self.offset)?;
 let register_count = decode_u16(self.data, &mut self.offset)?;

 let type_args_count = decode_varint(self.data, &mut self.offset)? as usize;
 if type_args_count > MAX_SPECIALIZATION_TYPE_ARGS {
 return Err(VbcError::TableTooLarge {
 field: "specialization_type_args",
 count: type_args_count.min(u32::MAX as usize) as u32,
 max: MAX_SPECIALIZATION_TYPE_ARGS as u32,
 });
 }
 let mut type_args = Vec::with_capacity(type_args_count);
 for _ in 0..type_args_count {
 type_args.push(self.parse_type_ref()?);
 }

 Ok(SpecializationEntry {
 generic_fn,
 type_args,
 hash,
 bytecode_offset,
 bytecode_length,
 register_count,
 })
 }

 /// Parses a source map.
 fn parse_source_map(&mut self) -> VbcResult<SourceMap> {
 let files_count = decode_varint(self.data, &mut self.offset)? as usize;
 if files_count > MAX_SOURCE_MAP_FILES {
 return Err(VbcError::TableTooLarge {
 field: "source_map_files_count",
 count: files_count.min(u32::MAX as usize) as u32,
 max: MAX_SOURCE_MAP_FILES as u32,
 });
 }
 let mut files = Vec::with_capacity(files_count);
 for _ in 0..files_count {
 files.push(StringId(decode_u32(self.data, &mut self.offset)?));
 }

 let entries_count = decode_varint(self.data, &mut self.offset)? as usize;
 if entries_count > MAX_SOURCE_MAP_ENTRIES {
 return Err(VbcError::TableTooLarge {
 field: "source_map_entries_count",
 count: entries_count.min(u32::MAX as usize) as u32,
 max: MAX_SOURCE_MAP_ENTRIES as u32,
 });
 }
 let mut entries = Vec::with_capacity(entries_count);
 for _ in 0..entries_count {
 let bytecode_offset = decode_u32(self.data, &mut self.offset)?;
 let file_idx = decode_u16(self.data, &mut self.offset)?;
 let line = decode_u32(self.data, &mut self.offset)?;
 let column = decode_u16(self.data, &mut self.offset)?;
 entries.push(SourceMapEntry {
 bytecode_offset,
 file_idx,
 line,
 column,
 });
 }

 Ok(SourceMap { files, entries })
 }

 /// Parses the extensions section (tensor metadata, FFI, dependencies).
 ///
 /// Extension section format:
 /// - u8 section_mask: bitmask of present sections
 /// - 0x01: shape_metadata (tensor shapes)
 /// - 0x02: device_hints (GPU/CPU placement)
 /// - 0x04: distribution (distributed training)
 /// - 0x08: autodiff_graph (gradient computation)
 /// - 0x10: mlir_hints (optimization hints)
 /// - 0x20: ffi_tables (libraries, symbols, layouts)
 /// - 0x40: dependencies (module dependencies)
 /// - 0x80: external_function_names (cross-module Call name table)
 /// - For each present section: u32 length + bincode data
 /// - Trailing optional records (only present in new archives):
 ///   - mount_aliases: u32 length + bincode(Vec<(StringId, FunctionId, StringId)>) — v19: + resolved target key
 fn parse_extensions(&mut self, size: u32) -> VbcResult<ExtensionsData> {
 // Record the start of the extensions section so we can detect
 // trailing optional records added after the legacy `section_mask`
 // exhausted its 8 bits.
 let extensions_start = self.offset;
 // Read section mask
 let section_mask = decode_u8(self.data, &mut self.offset)?;

 let mut result = ExtensionsData::default();

 // Parse each present section
 if section_mask & 0x01 != 0 {
 let len = decode_u32(self.data, &mut self.offset)? as usize;
 if self.offset + len > self.data.len() {
 return Err(VbcError::eof(self.offset, len));
 }
 result.shape_metadata =
 bincode::deserialize(&self.data[self.offset..self.offset + len])
 .map_err(|e| VbcError::Deserialization(format!("shape_metadata: {}", e)))?;
 self.offset += len;
 }

 if section_mask & 0x02 != 0 {
 let len = decode_u32(self.data, &mut self.offset)? as usize;
 if self.offset + len > self.data.len() {
 return Err(VbcError::eof(self.offset, len));
 }
 result.device_hints = bincode::deserialize(&self.data[self.offset..self.offset + len])
 .map_err(|e| VbcError::Deserialization(format!("device_hints: {}", e)))?;
 self.offset += len;
 }

 if section_mask & 0x04 != 0 {
 let len = decode_u32(self.data, &mut self.offset)? as usize;
 if self.offset + len > self.data.len() {
 return Err(VbcError::eof(self.offset, len));
 }
 result.distribution = bincode::deserialize(&self.data[self.offset..self.offset + len])
 .map_err(|e| VbcError::Deserialization(format!("distribution: {}", e)))?;
 self.offset += len;
 }

 if section_mask & 0x08 != 0 {
 let len = decode_u32(self.data, &mut self.offset)? as usize;
 if self.offset + len > self.data.len() {
 return Err(VbcError::eof(self.offset, len));
 }
 result.autodiff_graph =
 bincode::deserialize(&self.data[self.offset..self.offset + len])
 .map_err(|e| VbcError::Deserialization(format!("autodiff_graph: {}", e)))?;
 self.offset += len;
 }

 if section_mask & 0x10 != 0 {
 let len = decode_u32(self.data, &mut self.offset)? as usize;
 if self.offset + len > self.data.len() {
 return Err(VbcError::eof(self.offset, len));
 }
 result.mlir_hints = bincode::deserialize(&self.data[self.offset..self.offset + len])
 .map_err(|e| VbcError::Deserialization(format!("mlir_hints: {}", e)))?;
 self.offset += len;
 }

 // FFI tables (bit 0x20)
 if section_mask & 0x20 != 0 {
 let len = decode_u32(self.data, &mut self.offset)? as usize;
 if self.offset + len > self.data.len() {
 return Err(VbcError::eof(self.offset, len));
 }
 let ffi_bundle: FfiBundle =
 bincode::deserialize(&self.data[self.offset..self.offset + len])
 .map_err(|e| VbcError::Deserialization(format!("ffi_tables: {}", e)))?;
 result.ffi_libraries = ffi_bundle.libraries;
 result.ffi_symbols = ffi_bundle.symbols;
 result.ffi_layouts = ffi_bundle.layouts;
 self.offset += len;
 }

 // Dependencies (bit 0x40)
 if section_mask & 0x40 != 0 {
 let len = decode_u32(self.data, &mut self.offset)? as usize;
 if self.offset + len > self.data.len() {
 return Err(VbcError::eof(self.offset, len));
 }
 result.dependencies = bincode::deserialize(&self.data[self.offset..self.offset + len])
 .map_err(|e| VbcError::Deserialization(format!("dependencies: {}", e)))?;
 self.offset += len;
 }

 // Cross-module call name table (bit 0x80). Mirrors
 // `VbcModule::external_function_names`. See the producer in
 // `crates/verum_vbc/src/codegen/mod.rs::build_module` for the
 // contract — entries map an externally-referenced `FunctionId` to
 // the qualified name `StringId` that the archive loader's
 // `archive_id_to_name` merge consults during cross-module Call
 // resolution.
 if section_mask & 0x80 != 0 {
 let len = decode_u32(self.data, &mut self.offset)? as usize;
 if self.offset + len > self.data.len() {
 return Err(VbcError::eof(self.offset, len));
 }
 result.external_function_names =
 bincode::deserialize(&self.data[self.offset..self.offset + len])
 .map_err(|e| {
 VbcError::Deserialization(format!("external_function_names: {}", e))
 })?;
 self.offset += len;
 }

 // Task #11 Phase 3: trailing mount_aliases record.
 //
 // Legacy archives end the extensions region at the last
 // section_mask-flagged record.  New archives may append a
 // length-prefixed `mount_aliases` table after `external_function_names`.
 // Detect by checking whether bytes remain in the extensions
 // region (`extensions_start + size`) before attempting to read.
 // Reading at most 4 bytes for the length probe is bounded by
 // the same end-of-region check.
 let extensions_end = extensions_start + size as usize;
 if extensions_end > self.data.len() {
 return Err(VbcError::eof(extensions_start, size as usize));
 }
 if self.offset + 4 <= extensions_end {
 let len = decode_u32(self.data, &mut self.offset)? as usize;
 if len > 0 {
 if self.offset + len > extensions_end {
 return Err(VbcError::eof(self.offset, len));
 }
 result.mount_aliases =
 bincode::deserialize(&self.data[self.offset..self.offset + len])
 .map_err(|e| {
 VbcError::Deserialization(format!("mount_aliases: {}", e))
 })?;
 self.offset += len;
 }
 }


 // T0737: module-level tables, second trailing record. Read only when
 // bytes remain, so archives written before it stay valid.
 if self.offset + 4 <= extensions_end {
     let len = decode_u32(self.data, &mut self.offset)? as usize;
     if len > 0 {
         if self.offset + len > extensions_end {
             return Err(VbcError::eof(self.offset, len));
         }
         result.module_tables = Some(
             bincode::deserialize(&self.data[self.offset..self.offset + len])
                 .map_err(|e| {
                     VbcError::Deserialization(format!("module_tables: {}", e))
                 })?,
         );
         self.offset += len;
     }
 }

 // T0737: third trailing record — read only when bytes remain.
 if self.offset + 4 <= extensions_end {
     let len = decode_u32(self.data, &mut self.offset)? as usize;
     if len > 0 {
         if self.offset + len > extensions_end {
             return Err(VbcError::eof(self.offset, len));
         }
         result.module_tables2 = Some(
             bincode::deserialize(&self.data[self.offset..self.offset + len])
                 .map_err(|e| {
                     VbcError::Deserialization(format!("module_tables2: {}", e))
                 })?,
         );
         self.offset += len;
     }
 }
 let has_typed_facts_flag = self
     .header
     .as_ref()
     .is_some_and(|header| header.flags.contains(crate::format::VbcFlags::HAS_TYPED_FACTS));
 if self.header.as_ref().is_some_and(|header| header.version_minor >= 32) && self.offset < extensions_end {
     if extensions_end - self.offset < 4 {
         return Err(VbcError::eof(self.offset, 4));
     }
     let len = decode_u32(self.data, &mut self.offset)? as usize;
     if len > crate::declaration_bindings_codec::MAX_BYTES || len > extensions_end - self.offset {
         return Err(VbcError::Deserialization("declaration type bindings exceed extension bounds".into()));
     }
     if len > 0 || !has_typed_facts_flag {
         result.declaration_type_bindings = crate::declaration_bindings_codec::decode(
             &self.data[self.offset..self.offset + len],
             self.header.as_ref().map_or(0, |header| header.version_minor),
         )?;
         self.offset += len;
     }
     if has_typed_facts_flag {
         if extensions_end - self.offset < 4 {
             return Err(VbcError::eof(self.offset, 4));
         }
         let facts_len = decode_u32(self.data, &mut self.offset)? as usize;
         if facts_len > extensions_end - self.offset {
             return Err(VbcError::Deserialization(
                 "typed execution facts exceed extension bounds".into(),
             ));
         }
         result.typed_facts = crate::typed_facts::TypedExecutionFacts::from_bytes(
             &self.data[self.offset..self.offset + facts_len],
         )
         .map_err(|e| VbcError::Deserialization(e.to_string()))?;
         self.offset += facts_len;
     }
     if self.offset != extensions_end {
         return Err(VbcError::Deserialization("trailing declaration type binding data".into()));
     }
 } else if has_typed_facts_flag {
     return Err(VbcError::Deserialization(
         "HAS_TYPED_FACTS flag set without trailing VBTF payload".into(),
     ));
 }
 Ok(result)
 }

 /// Parses an optional u32.
 fn parse_optional_u32(&mut self) -> VbcResult<Option<u32>> {
 let has_value = decode_u8(self.data, &mut self.offset)? != 0;
 if has_value {
 Ok(Some(decode_u32(self.data, &mut self.offset)?))
 } else {
 Ok(None)
 }
 }
}

#[cfg(test)]
mod tests {
 use super::*;
 use crate::serialize::serialize_module;

 #[test]
 fn test_protocol_counts_roundtrip_beyond_old_descriptor_limit() {
 for count in [0, 1, 255, 256, 257, 285, 4096] {
 let mut module = VbcModule::new("protocol_count".into());
 let name = module.intern_string("ManyImplementations");
 let bound = module.intern_string("fn(Int) -> Bool");
 let mut desc = TypeDescriptor { id: TypeId(1000), name, ..TypeDescriptor::default() };
 for i in 0..count {
 desc.protocols.push(ProtocolImpl {
 source_implementation: None,
 protocol: ProtocolId(i),
 methods: vec![i, i + 1],
 associated_types: vec![(name, TypeRef::Concrete(TypeId::INT))],
 application: None,
 protocol_args_text: vec![name],
 type_param_fn_bounds: vec![(name, bound)],
 });
 }
 module.types.push(desc);
 let bytes = serialize_module(&module).unwrap();
 let loaded = deserialize_module(&bytes).unwrap();
 assert_eq!(loaded.types[0].protocols, module.types[0].protocols, "count {count}");
 }
 }

 #[test]
 fn test_protocol_counts_are_bounded_by_versioned_wire_payload() {
 for (minor, width) in [(0, 5), (3, 5), (4, 6), (6, 6), (7, 7), (13, 7), (14, 8), (40, 9), (72, 9), (VERSION_MINOR, 10)] {
 for count in [0, 1, 256, 285] {
 let mut bytes = Vec::new();
 encode_varint(count, &mut bytes);
 bytes.resize(bytes.len() + count as usize * width, 0);
 let header = VbcHeader { version_minor: minor, ..VbcHeader::default() };
 let mut reader = Deserializer::new(&bytes);
 reader.header = Some(header.clone());
 assert_eq!(reader.parse_protocol_count().unwrap(), count as usize);
 if count > 0 {
 bytes.pop();
 let mut reader = Deserializer::new(&bytes);
 reader.header = Some(header);
 assert!(matches!(reader.parse_protocol_count(), Err(VbcError::TableTooLarge {
 field: "protocols_count", ..
 })), "minor {minor}, count {count}");
 }
 }
 }
 }

 #[test]
 fn test_protocol_counts_reject_wide_and_truncated_untrusted_counts() {
 for count in [u64::from(u32::MAX), 1u64 << 32, u64::MAX] {
 let mut bytes = Vec::new();
 encode_varint(count, &mut bytes);
 let mut reader = Deserializer::new(&bytes);
 assert!(matches!(reader.parse_protocol_count(), Err(VbcError::TableTooLarge {
 field: "protocols_count", ..
 })));
 }
 assert!(matches!(Deserializer::new(&[0x80]).parse_protocol_count(), Err(VbcError::UnexpectedEof { .. })));
 }

 #[test]
 fn test_roundtrip_empty_module() {
 let module = VbcModule::new("test".to_string());
 let bytes = serialize_module(&module).unwrap();
 let loaded = deserialize_module(&bytes).unwrap();

 assert_eq!(module.name, loaded.name);
 assert_eq!(module.types.len(), loaded.types.len());
 assert_eq!(module.functions.len(), loaded.functions.len());
 }

 // FUNC-REGISTRY-QUALIFICATION-1: register_type_hints round-trips (v2.2).
 #[test]
 fn test_roundtrip_register_type_hints() {
 let mut module = VbcModule::new("test_hints".to_string());
 let fn_name = module.intern_string("myfn");
 let ty_name = module.intern_string("Chars");
 let mut desc = crate::module::FunctionDescriptor::new(fn_name);
 desc.register_type_hints = vec![crate::module::RegisterTypeHint {
 register: 7,
 type_name: ty_name,
 }];
 module.functions.push(desc);

 let bytes = serialize_module(&module).unwrap();
 let loaded = deserialize_module(&bytes).unwrap();

 assert_eq!(loaded.functions.len(), 1);
 let hints = &loaded.functions[0].register_type_hints;
 assert_eq!(hints.len(), 1);
 assert_eq!(hints[0].register, 7);
 assert_eq!(loaded.get_string(hints[0].type_name), Some("Chars"));
 }

 // A downgraded header must fail before a current descriptor can lose hints.
 #[test]
 fn test_register_type_hints_reject_downgraded_wire_version() {
 let mut module = VbcModule::new("test_hints_gate".to_string());
 let fn_name = module.intern_string("myfn");
 let ty_name = module.intern_string("Chars");
 let mut desc = crate::module::FunctionDescriptor::new(fn_name);
 desc.register_type_hints = vec![crate::module::RegisterTypeHint {
 register: 3,
 type_name: ty_name,
 }];
 module.functions.push(desc);

 let mut bytes = serialize_module(&module).unwrap();
 let loaded = deserialize_module(&bytes).unwrap();
 let hints = &loaded.functions[0].register_type_hints;
 assert_eq!(hints.len(), 1);
 assert_eq!(hints[0].register, 3);
 assert_eq!(loaded.get_string(hints[0].type_name), Some("Chars"));

 // Minor 1 predates hints, minor 2 introduced them, and the immediate
 // predecessor lacks the current source-signature table.
 for minor in [1, 2, VERSION_MINOR - 1] {
 bytes[6..8].copy_from_slice(&minor.to_le_bytes());
 for read in [deserialize_module, deserialize_module_validated, deserialize_archive_member_validated] {
 assert!(matches!(read(&bytes), Err(VbcError::UnsupportedVersion {
 major: VERSION_MAJOR, minor: found,
 supported_major: VERSION_MAJOR, supported_minor: VERSION_MINOR,
 }) if found == minor), "minor {minor}");
 }
 }
 }

 #[test]
 fn test_roundtrip_with_strings() {
 let mut module = VbcModule::new("test_module".to_string());
 let id1 = module.intern_string("hello");
 let id2 = module.intern_string("world");

 let bytes = serialize_module(&module).unwrap();
 let loaded = deserialize_module(&bytes).unwrap();

 assert_eq!(loaded.get_string(id1), Some("hello"));
 assert_eq!(loaded.get_string(id2), Some("world"));
 }

 #[test]
 fn test_roundtrip_with_constants() {
 let mut module = VbcModule::new("test".to_string());
 module.add_constant(Constant::Int(42));
 module.add_constant(Constant::Float(3.14159));
 let str_id = module.intern_string("test string");
 module.add_constant(Constant::String(str_id));

 let bytes = serialize_module(&module).unwrap();
 let loaded = deserialize_module(&bytes).unwrap();

 assert_eq!(loaded.constants.len(), 3);
 assert_eq!(loaded.constants[0], Constant::Int(42));
 if let Constant::Float(f) = loaded.constants[1] {
 assert!((f - 3.14159).abs() < 1e-10);
 } else {
 panic!("Expected float");
 }
 }

 #[test]
 fn test_invalid_magic() {
 let data = b"BADM\x00\x01\x00\x00"; // Wrong magic
 let result = deserialize_module(data);
 assert!(matches!(result, Err(VbcError::InvalidMagic(_))));
 }

 /// **Task #11 Phase 3 drift-pin**: the trailing `mount_aliases`
 /// record in the extensions region must round-trip through
 /// serialize → deserialize.  Pre-fix the field existed in the
 /// `VbcModule` struct (Phase 1) but the serializer didn't write it
 /// and the deserializer didn't read it — every alias entry silently
 /// vanished at the archive boundary, defeating Phase 4's loader-side
 /// replay.
 #[test]
 fn test_roundtrip_mount_aliases() {
 use crate::module::FunctionId;

 let mut module = VbcModule::new("test_mount_aliases".to_string());
 let alias_a = module.intern_string("alias_a");
 let alias_b = module.intern_string("renamed_b");
 let target_a = module.intern_string("core.x.a_target");
        module.mount_aliases.push((alias_a, FunctionId(101), target_a));
 let target_b = module.intern_string("core.y.b_target");
        module.mount_aliases.push((alias_b, FunctionId(202), target_b));

 let bytes = serialize_module(&module).unwrap();
 let loaded = deserialize_module(&bytes).unwrap();

 assert_eq!(loaded.mount_aliases.len(), 2);
 assert_eq!(loaded.mount_aliases[0].1, FunctionId(101));
 assert_eq!(loaded.mount_aliases[1].1, FunctionId(202));
        let tgt_a = loaded.get_string(loaded.mount_aliases[0].2);
        assert_eq!(tgt_a, Some("core.x.a_target"));
 // Resolve the alias names through the loaded module's string
 // table to confirm the StringId payload survived re-interning.
 let name_a = loaded.get_string(loaded.mount_aliases[0].0);
 let name_b = loaded.get_string(loaded.mount_aliases[1].0);
 assert_eq!(name_a, Some("alias_a"));
 assert_eq!(name_b, Some("renamed_b"));
 }

 /// **Task #11 Phase 3 backward-compat drift-pin**: a legacy archive
 /// with no trailing `mount_aliases` record must still deserialize
 /// successfully, leaving the field empty.  Pre-fix any reader that
 /// unconditionally probed for the record would crash on legacy
 /// archives produced before the addition.
 #[test]
 fn test_roundtrip_empty_mount_aliases_is_legacy_compat() {
 let module = VbcModule::new("legacy_no_aliases".to_string());
 assert!(module.mount_aliases.is_empty());

 let bytes = serialize_module(&module).unwrap();
 let loaded = deserialize_module(&bytes).unwrap();

 assert!(loaded.mount_aliases.is_empty());
 }

 #[test]
 fn test_truncated_header() {
 let data = b"VBC1"; // Too short
 let result = deserialize_module(data);
 assert!(result.is_err());
 }

 /// Hostile module header claims `type_table_count = u32::MAX`.
 /// Pre-fix the deserializer would `Vec::with_capacity(u32::MAX)`
 /// — multi-GB allocation — before discovering the file is too
 /// short. Post-fix the size is rejected at the parse-header
 /// gate before any allocation.
 #[test]
 fn test_deserialize_rejects_huge_type_table_count() {
 let mut module = VbcModule::new("victim".to_string());
 module.add_constant(Constant::Int(0)); // ensure offsets are non-trivial
 let mut bytes = serialize_module(&module).unwrap();

 // VbcHeader layout: magic(4) + version(4) + flags(4) +
 // type_table_offset(4) + type_table_count(4) at offset 16.
 // Patch type_table_count to u32::MAX in little-endian.
 let mark = b"VBC1";
 assert!(bytes.starts_with(mark));
 // Use a sentinel scan to find the type_table_count field
 // robustly across header-layout evolution: read the
 // serialized module, parse its header, find its offset.
 // For test purposes we just patch the first u32 after the
 // magic/version/flags/type_table_offset fields — this is
 // brittle but acceptable inside the test. Use the actual
 // header struct to compute the byte offset.
 //

 // Layout (matches format::VbcHeader serialize order):
 // magic[4] version[4] flags[4] module_name_offset[4]
 // type_table_offset[4] type_table_count[4] ← target
 let count_offset = 4 + 4 + 4 + 4 + 4;
 bytes[count_offset..count_offset + 4].copy_from_slice(&u32::MAX.to_le_bytes());

 let result = deserialize_module(&bytes);
 match result {
 Err(VbcError::TableTooLarge { field, count, max }) => {
 assert_eq!(field, "type_table_count");
 assert_eq!(count, u32::MAX);
 assert_eq!(max, MAX_TYPE_TABLE_ENTRIES);
 }
 other => panic!(
 "expected TableTooLarge {{ field: type_table_count, .. }}, \
 got {:?}",
 other.err()
 ),
 }
 }

 /// Build a module large enough that the post-header payload
 /// has bytes safely past the section table for tamper tests.
 fn build_big_module() -> VbcModule {
 let mut module = VbcModule::new("big_module_for_hash_tamper".to_string());
 // Pad with constants and strings so the compressed payload
 // grows beyond the section / table area. The exact tamper
 // offset isn't important — we just need a byte we know is
 // in the hashed payload region.
 for i in 0..32 {
 module.add_constant(Constant::Int(i as i64));
 module.intern_string(&format!("padding_string_{}", i));
 }
 module
 }

 /// `deserialize_module_validated` (strict-default) catches
 /// content-hash tampering. Pin: tampering the LAST byte of the
 /// file lands in the compressed-payload region and surfaces as
 /// `ContentHashMismatch`. Tampering the last byte is robust
 /// against header-layout evolution — it can never fall inside
 /// a fixed-size header field.
 #[test]
 fn validated_strict_rejects_payload_tampering() {
 let mut bytes = serialize_module(&build_big_module()).unwrap();
 // Corrupt the recorded content_hash field at offset 72 in the
 // header (per format::HEADER_SIZE layout: magic+version+flags+
 // 6 sections + content_hash@72 + dep_hash@80 + reserved@88).
 // The structural decode reads the header verbatim, so flipping
 // a hash byte succeeds at decode but trips verify_content_hash
 // — exactly the gate we're pinning.
 bytes[72] ^= 0xFF;

 let result = deserialize_module_validated(&bytes);
 assert!(
 matches!(result, Err(VbcError::ContentHashMismatch { .. })),
 "tampered payload must be rejected by strict default, got {:?}",
 result
 );
 }

 /// `deserialize_module_validated_with_options(_, fast())`
 /// honors `skip_hash_check = true` — the same tampered bytes
 /// that the strict path rejects now pass through (or fail at a
 /// later step that ISN'T ContentHashMismatch). Headline
 /// regression: pre-fix the fast preset had no path that could
 /// actually skip hash verification because no caller threaded
 /// the options through.
 #[test]
 fn validated_with_options_honors_skip_hash_check() {
 use crate::validate::ValidationOptions;
 let mut bytes = serialize_module(&build_big_module()).unwrap();
 // Corrupt the recorded content_hash field at offset 72 in the
 // header (per format::HEADER_SIZE layout: magic+version+flags+
 // 6 sections + content_hash@72 + dep_hash@80 + reserved@88).
 // The structural decode reads the header verbatim, so flipping
 // a hash byte succeeds at decode but trips verify_content_hash
 // — exactly the gate we're pinning.
 bytes[72] ^= 0xFF;

 // Strict default rejects (companion to the previous test).
 assert!(matches!(
 deserialize_module_validated(&bytes),
 Err(VbcError::ContentHashMismatch { .. })
 ));

 // Fast preset honors the skip — must NOT be ContentHashMismatch
 // (the gate we just confirmed is bypassed). Decompression
 // may still fail on the corrupt last byte, but that's a
 // distinct error class.
 let result = deserialize_module_validated_with_options(&bytes, &ValidationOptions::fast());
 assert!(
 !matches!(result, Err(VbcError::ContentHashMismatch { .. })),
 "fast() must skip hash verification — got ContentHashMismatch \
 which means the skip flag was ignored"
 );
 }

 /// `validated_with_options(_, strict())` matches the legacy
 /// `validated` entry-point's behaviour: rejects tampering with
 /// the same error class. Locks the equivalence so changes to
 /// one path don't silently diverge from the other.
 #[test]
 fn validated_with_options_strict_matches_legacy() {
 use crate::validate::ValidationOptions;
 let mut bytes = serialize_module(&build_big_module()).unwrap();
 // Corrupt the recorded content_hash field at offset 72 in the
 // header (per format::HEADER_SIZE layout: magic+version+flags+
 // 6 sections + content_hash@72 + dep_hash@80 + reserved@88).
 // The structural decode reads the header verbatim, so flipping
 // a hash byte succeeds at decode but trips verify_content_hash
 // — exactly the gate we're pinning.
 bytes[72] ^= 0xFF;

 let legacy = deserialize_module_validated(&bytes);
 let strict =
 deserialize_module_validated_with_options(&bytes, &ValidationOptions::strict());

 // Both must produce ContentHashMismatch — same reject reason.
 assert!(matches!(legacy, Err(VbcError::ContentHashMismatch { .. })));
 assert!(matches!(strict, Err(VbcError::ContentHashMismatch { .. })));
 }

 /// Untampered bytes must round-trip through the with-options
 /// entry point under both strict() and fast() — the skip flag
 /// should never produce a SPURIOUS rejection on valid input.
 #[test]
 fn validated_with_options_round_trips_clean_bytes() {
 use crate::validate::ValidationOptions;
 let module = build_big_module();
 let bytes = serialize_module(&module).unwrap();

 let strict_loaded =
 deserialize_module_validated_with_options(&bytes, &ValidationOptions::strict())
 .expect("clean bytes must load under strict");
 assert_eq!(strict_loaded.name, module.name);

 let fast_loaded =
 deserialize_module_validated_with_options(&bytes, &ValidationOptions::fast())
 .expect("clean bytes must load under fast");
 assert_eq!(fast_loaded.name, module.name);
 }
}

#[cfg(test)]
#[path = "../tests/format/explicit_generic_params.rs"]
mod explicit_generic_param_tests;

#[cfg(test)]
#[path = "../tests/format/declared_layout.rs"]
mod declared_layout_tests;

#[cfg(test)]
#[path = "../tests/format/field_visibility.rs"]
mod field_visibility_tests;
