//! VBC module serialization.
//!
//! This module provides serialization of VBC modules to binary format.
//! The output is a self-contained `.vbc` file that can be loaded for
//! interpretation, JIT, or AOT compilation.
//!
//! ## Compression Support
//!
//! VBC files can be compressed using zstd or lz4 to reduce storage and improve
//! load times (CPU-bound decompression is often faster than disk I/O for
//! compressed data).
//!
//! ```rust,ignore
//! use verum_vbc::serialize::{serialize_module, serialize_module_compressed};
//! use verum_vbc::compression::CompressionOptions;
//!
//! // Serialize without compression (default)
//! let bytes = serialize_module(&module)?;
//!
//! // Serialize with zstd compression
//! let compressed = serialize_module_compressed(&module, CompressionOptions::zstd())?;
//! ```

use serde::Serialize;
use verum_common::List;

mod cache;
pub use cache::{serialize_interpreter_cache, serialize_pruned_interpreter_cache};

use crate::compression::{CompressionOptions, compress};
use crate::encoding::*;
use crate::error::{VbcError, VbcResult};
use crate::format::{
    CompressionAlgorithm, HEADER_SIZE, VERSION_MAJOR, VERSION_MINOR, VbcFlags, VbcHeader,
};
use crate::module::{
    Constant, FfiLibrary, FfiStructLayout, FfiSymbol, FunctionDescriptor, SourceMap,
    SpecializationEntry, VbcModule,
};
use crate::types::{
    DeclaredFieldVisibility, FieldDescriptor, TypeDescriptor, TypeParamDescriptor, TypeRef, VariantDescriptor,
};

/// Keep the map wire format and visit each borrowed layout in name order.
/// The fields within a layout are positional and must never be sorted.
struct FieldLayouts<'a, V>(List<(&'a str, &'a V)>);

impl<V: Serialize> Serialize for FieldLayouts<'_, V> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_map(self.0.iter().copied())
    }
}

/// Bundle for serializing FFI tables together.
/// This groups libraries, symbols, and layouts for efficient serialization.
#[derive(Serialize)]
struct FfiBundle<'a> {
    libraries: &'a [FfiLibrary],
    symbols: &'a [FfiSymbol],
    layouts: &'a [FfiStructLayout],
}

/// Serializes a VBC module to binary format without compression.
pub fn serialize_module(module: &VbcModule) -> VbcResult<Vec<u8>> {
    serialize_module_compressed(module, CompressionOptions::none())
}

/// Serialize a module as an ARCHIVE MEMBER: everything the module owns, minus
/// the program-level tables described on `Serializer::program_tables`.
pub fn serialize_archive_member(module: &VbcModule) -> VbcResult<Vec<u8>> {
    let mut serializer = Serializer::new(CompressionOptions::none());
    serializer.program_tables = false;
    serializer.serialize(WriteInput::Module(module))?;
    Ok(serializer.finish())
}

/// Serializes a VBC module to binary format with optional compression.
///
/// The bytecode section is compressed using the specified algorithm if it
/// meets the size threshold. Other sections (string table, extensions) are
/// not compressed as they're typically smaller and already compact.
///
/// # Arguments
/// * `module` - The VBC module to serialize
/// * `options` - Compression options (algorithm, level, threshold)
///
/// # Example
/// ```rust,ignore
/// use verum_vbc::compression::CompressionOptions;
/// use verum_vbc::serialize::serialize_module_compressed;
///
/// // With zstd compression (default settings)
/// let bytes = serialize_module_compressed(&module, CompressionOptions::zstd())?;
///
/// // With lz4 for faster decompression
/// let bytes = serialize_module_compressed(&module, CompressionOptions::lz4())?;
/// ```
pub fn serialize_module_compressed(
    module: &VbcModule,
    options: CompressionOptions,
) -> VbcResult<Vec<u8>> {
    let mut serializer = Serializer::new(options);
    serializer.serialize(WriteInput::Module(module))?;
    Ok(serializer.finish())
}

/// Only the pruner can supply a projection checked after its final mutation.
enum WriteInput<'a> {
    Module(&'a VbcModule),
    Cache(&'a VbcModule),
    Pruned(&'a crate::cache_prune::CheckedProjection),
}

/// VBC module serializer.
struct Serializer {
    /// Write the PROGRAM-level tables (T0737's two trailing records)?
    ///
    /// `field_id_to_name` and `type_field_layouts` are built from the codegen
    /// context, which during a stdlib bake has accumulated EVERY type in the
    /// program — so each of the 574 archive members would carry a full copy.
    /// Measured when they were first written unconditionally: the embedded
    /// archive went from 20.9 MB to 474.5 MB.
    ///
    /// An archive member never needed them (nothing read them before they
    /// were serialised at all); the assembled program that the script cache
    /// stores does. So the archive writer turns this off and the cache
    /// leaves it on.
    program_tables: bool,
    /// Main output buffer.
    output: Vec<u8>,
    /// Compression options.
    compression: CompressionOptions,
    /// Compression algorithm actually used (may be None if data didn't compress well).
    used_algorithm: Option<CompressionAlgorithm>,
}

impl Serializer {
    /// Creates a new serializer with compression options.
    fn new(compression: CompressionOptions) -> Self {
        Self {
            output: Vec::with_capacity(64 * 1024), // 64KB initial capacity
            compression,
            used_algorithm: None,
            program_tables: true,
        }
    }

    /// Serializes a complete module.
    fn serialize(&mut self, input: WriteInput<'_>) -> VbcResult<()> {
        let (module, executable) = match input {
            WriteInput::Module(module) | WriteInput::Cache(module) => {
                crate::callable_identity::validate_module(module)
                    .map_err(|message| VbcError::Serialization(message.into_string()))?;
                crate::declaration_bindings_codec::validate_module(module)
                    .map_err(|message| VbcError::Serialization(message.into_string()))?;
                (module, matches!(input, WriteInput::Cache(_)))
            }
            WriteInput::Pruned(checked) => (checked.module(), true),
        };
        let providers = executable.then(|| cache::ProviderSources::new(module));
        let cache = providers.as_ref();
        let declarations = if cache.is_some() {
            crate::source_signature_codec::Format::Executable
        } else {
            crate::source_signature_codec::Format::Module
        };
        // Reserve space for header
        self.output.resize(HEADER_SIZE, 0);

        // 1. Serialize string table
        let string_table_offset = self.output.len() as u32;
        let string_table_size = self.serialize_string_table(module)?;

        // 2. Serialize type table
        let type_table_offset = self.output.len() as u32;
        let type_table_count = module.types.len() as u32;
        for type_desc in &module.types {
            crate::source_declaration_integrity::validate_type_descriptor(type_desc, &module.strings)
                .map_err(|message| crate::VbcError::Serialization(message.to_string()))?;
            self.serialize_type_descriptor(type_desc, cache, declarations)?;
        }

        // 3. Serialize function table
        let function_table_offset = self.output.len() as u32;
        let function_table_count = module.functions.len() as u32;
        let mut module_flags = module.header.flags;
        let mut signatures = crate::source_signature_codec::table::Writer::new(declarations);
        for func_desc in &module.functions {
            if func_desc.is_gpu_only {
                crate::format::check_gpu_only_version(module.header.version_minor, true)
                    .map_err(|message| VbcError::Serialization(message.into_string()))?;
                module_flags.insert(VbcFlags::HAS_GPU);
            }
            self.serialize_function_descriptor(func_desc, &mut signatures)?;
        }
        drop(signatures);

        // 4. Serialize constant pool
        let constant_pool_offset = self.output.len() as u32;
        let constant_pool_count = module.constants.len() as u32;
        for constant in &module.constants {
            self.serialize_constant(constant)?;
        }

        // 5. Serialize bytecode (with optional compression)
        let bytecode_offset = self.output.len() as u32;
        let (bytecode_size, _uncompressed_bytecode_size) =
            self.serialize_bytecode(&module.bytecode)?;

        // 6. Serialize specialization table
        let specialization_table_offset = self.output.len() as u32;
        let specialization_table_count = module.specializations.len() as u32;
        for spec in &module.specializations {
            self.serialize_specialization(spec)?;
        }

        // 7. Serialize source map (optional)
        let (source_map_offset, source_map_size) = if let Some(ref source_map) = module.source_map {
            let offset = self.output.len() as u32;
            let size = self.serialize_source_map(source_map)?;
            (offset, size)
        } else {
            (0, 0)
        };

        // 8. Serialize extensions (tensor metadata) if present
        let (extensions_offset, extensions_size, extra_flags) =
            self.serialize_extensions(module)?;

        // Compute content hash using blake3 (truncated to u64 for header).
        // blake3::Hash::as_bytes() always returns a 32-byte buffer; `[..8]`
        // on it is statically safe. We use `expect` rather than
        // `unwrap_or([0u8; 8])` because the silent-zero fallback would
        // DEFEAT the integrity check entirely — every module would write
        // a zero hash and every verify-side recompute would match it,
        // making tampering undetectable. Panic-on-impossible is
        // architecturally correct; an all-zero hash is worse than a
        // crash.
        let content_hash = {
            let hash = blake3::hash(&self.output[HEADER_SIZE..]);
            u64::from_le_bytes(
                hash.as_bytes()[..8]
                    .try_into()
                    .expect("blake3 always returns 32 bytes; [..8] always fits"),
            )
        };

        // Compute dependency hash using blake3 — same invariant.
        let mut dep_data = Vec::new();
        for dep in &module.dependencies {
            encode_u64(dep.hash, &mut dep_data);
        }
        let dependency_hash = {
            let hash = blake3::hash(&dep_data);
            u64::from_le_bytes(
                hash.as_bytes()[..8]
                    .try_into()
                    .expect("blake3 always returns 32 bytes; [..8] always fits"),
            )
        };

        // Build compression flag based on whether compression was used
        let compression_flag = if self.used_algorithm.is_some() {
            VbcFlags::COMPRESSED
        } else {
            VbcFlags::empty()
        };

        // Build and write header
        let header = VbcHeader {
            magic: declarations.magic(),
            version_major: VERSION_MAJOR,
            version_minor: VERSION_MINOR,
            flags: module_flags | extra_flags | compression_flag,
            module_name_offset: module
                .strings
                .iter()
                .find(|(s, _)| *s == module.name)
                .map(|(_, id)| id.0)
                .unwrap_or(0),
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
        };

        self.write_header(&header);

        Ok(())
    }

    /// Writes the header at the beginning of the output.
    fn write_header(&mut self, header: &VbcHeader) {
        let mut buf = Vec::with_capacity(HEADER_SIZE);

        buf.extend_from_slice(&header.magic);
        encode_u16(header.version_major, &mut buf);
        encode_u16(header.version_minor, &mut buf);
        encode_u32(header.flags.bits(), &mut buf);
        encode_u32(header.module_name_offset, &mut buf);
        encode_u32(header.type_table_offset, &mut buf);
        encode_u32(header.type_table_count, &mut buf);
        encode_u32(header.function_table_offset, &mut buf);
        encode_u32(header.function_table_count, &mut buf);
        encode_u32(header.constant_pool_offset, &mut buf);
        encode_u32(header.constant_pool_count, &mut buf);
        encode_u32(header.string_table_offset, &mut buf);
        encode_u32(header.string_table_size, &mut buf);
        encode_u32(header.bytecode_offset, &mut buf);
        encode_u32(header.bytecode_size, &mut buf);
        encode_u32(header.specialization_table_offset, &mut buf);
        encode_u32(header.specialization_table_count, &mut buf);
        encode_u32(header.source_map_offset, &mut buf);
        encode_u32(header.source_map_size, &mut buf);
        encode_u64(header.content_hash, &mut buf);
        encode_u64(header.dependency_hash, &mut buf);
        encode_u32(header.extensions_offset, &mut buf);
        encode_u32(header.extensions_size, &mut buf);

        debug_assert_eq!(buf.len(), HEADER_SIZE);
        self.output[..HEADER_SIZE].copy_from_slice(&buf);
    }

    /// Serializes the string table.
    fn serialize_string_table(&mut self, module: &VbcModule) -> VbcResult<u32> {
        module.strings.validate_identity()
            .map_err(|message| VbcError::Serialization(message.into_string()))?;
        let start = self.output.len();

        // Write each string: u32 length + UTF-8 bytes
        for (s, _) in module.strings.iter() {
            let bytes = s.as_bytes();
            encode_u32(bytes.len() as u32, &mut self.output);
            self.output.extend_from_slice(bytes);
        }

        Ok((self.output.len() - start) as u32)
    }

    /// Serializes bytecode with optional compression.
    ///
    /// # Format
    ///
    /// The bytecode section has a compression header followed by the data:
    /// - `u8`: Compression algorithm (0=None, 1=Zstd, 2=Lz4)
    /// - `u32`: Uncompressed size (only present if algorithm != None)
    /// - `bytes`: Compressed or uncompressed bytecode
    ///
    /// # Returns
    ///
    /// Returns `(stored_size, uncompressed_size)` where stored_size is what
    /// was actually written (including compression header).
    fn serialize_bytecode(&mut self, bytecode: &[u8]) -> VbcResult<(u32, u32)> {
        let uncompressed_size = bytecode.len() as u32;

        // Try to compress if compression is enabled
        if let Some((compressed, algorithm)) = compress(bytecode, &self.compression)? {
            // Compression succeeded and reduced size
            self.used_algorithm = Some(algorithm);

            // Write compression header
            self.output.push(algorithm as u8);
            encode_u32(uncompressed_size, &mut self.output);

            // Write compressed data
            let compressed_len = compressed.len() as u32;
            self.output.extend_from_slice(&compressed);

            // Return stored size (header + compressed data)
            // 1 byte algorithm + 4 bytes uncompressed_size + compressed_len
            Ok((1 + 4 + compressed_len, uncompressed_size))
        } else {
            // No compression - write raw data with None algorithm marker
            self.output.push(CompressionAlgorithm::None as u8);
            self.output.extend_from_slice(bytecode);

            // Return stored size (1 byte header + uncompressed data)
            Ok((1 + uncompressed_size, uncompressed_size))
        }
    }

    /// Serializes a type descriptor.
    fn serialize_type_descriptor(
        &mut self,
        desc: &TypeDescriptor,
        cache: Option<&cache::ProviderSources<'_>>,
        declarations: crate::source_signature_codec::Format,
    ) -> VbcResult<()> {
        encode_u32(desc.id.0, &mut self.output);
        encode_u32(desc.name.0, &mut self.output);
        self.output.push(desc.kind as u8);
        self.output.push(desc.visibility as u8);
        encode_u32(desc.size, &mut self.output);
        encode_u32(desc.alignment, &mut self.output);

        // Type parameters
        encode_varint(desc.type_params.len() as u64, &mut self.output);
        for param in &desc.type_params {
            self.serialize_type_param(param)?;
        }

        // Fields
        encode_varint(desc.fields.len() as u64, &mut self.output);
        for field in &desc.fields {
            self.serialize_field(field)?;
        }

        // Variants
        encode_varint(desc.variants.len() as u64, &mut self.output);
        for variant in &desc.variants {
            self.serialize_variant(variant)?;
        }

        // Drop/clone functions
        self.serialize_optional_u32(desc.drop_fn);
        self.serialize_optional_u32(desc.clone_fn);

        self.serialize_protocol_rows(&desc.protocols)?;
        if desc.kind == crate::types::TypeKind::Protocol {
            self.serialize_protocol_rows(desc.blanket_implementations.as_slice())?;
        }

        // Alias target (TypeKind::Alias only — encoded for every
        // descriptor as Option<TypeRef> for forward-compatibility).
        if let Some(ref target) = desc.alias_target {
            self.output.push(1);
            self.serialize_type_ref(target)?;
        } else {
            self.output.push(0);
        }

        // Transparent-wrapper flag — appended last so legacy decoders
        // that stop after `alias_target` simply ignore it; the
        // deserializer treats a missing trailing byte as `false` (the
        // safe default — record-form representation).  See
        // `TypeDescriptor::is_transparent_wrapper`.
        self.output.push(desc.is_transparent_wrapper as u8);

        // v2.9 — ALIAS-TARGET-NAME-CARRY (T0533): source-verbatim alias
        // target name (Option<StringId>), trailing + version-gated on the
        // read side.  Mirrors `return_type_name`'s optional-u32 encoding.
        self.serialize_optional_u32(desc.alias_target_name.map(|s| s.0));

        // v2.12 — TYPE-ORIGIN-MODULE carry (T0555): the declaring FILE
        // submodule's dotted path. Same trailing optional-u32 discipline;
        // pre-2.12 readers stop before it and decode `None`.
        self.serialize_optional_u32(desc.origin_module.map(|s| s.0));
        // v2.17: semantic property layout, independent of object slot extent.
        self.output.push(u8::from(desc.declared_layout.is_some()));
        if let Some(layout) = desc.declared_layout {
            encode_u64(layout.size, &mut self.output);
            encode_u64(layout.alignment, &mut self.output);
        }
        // v2.18: a missing declaration is distinct from unrestricted usage.
        self.output.push(desc.resource_discipline as u8);
        self.output.push(u8::from(desc.source_declaration.is_some()));
        if let Some(declaration) = &desc.source_declaration {
            let bytes = crate::source_signature_codec::encode_type(declaration, declarations)?;
            encode_varint(bytes.len() as u64, &mut self.output);
            self.output.extend_from_slice(&bytes);
        }
        if let Some(cache) = cache {
            self.serialize_inherent_sources(cache.retained(desc)?.into_iter())?;
        } else {
            self.serialize_inherent_sources(desc.source_inherent_implementations.iter())?;
        }
        self.output.push(u8::from(desc.structural_context_methods.is_some()));
        if let Some(methods) = &desc.structural_context_methods {
            if methods.len() > crate::module::MAX_CONTEXT_METHODS {
                return Err(VbcError::Serialization("too many structural context methods".into()));
            }
            encode_varint(methods.len() as u64, &mut self.output);
            for method in methods {
                let (bytes, _) = crate::source_signature_codec::encode(method, true, declarations)?;
                encode_varint(bytes.len() as u64, &mut self.output);
                self.output.extend_from_slice(&bytes);
            }
        }

        Ok(())
    }

    fn serialize_implementation(
        &mut self,
        source: &verum_ast::source_implementation::AssociatedImplementationSource,
    ) -> VbcResult<()> {
        crate::source_signature_codec::with_implementation_parts(source, |len, parts| {
            encode_varint(len as u64, &mut self.output);
            self.output.reserve(len);
            for part in parts {
                self.output.extend_from_slice(part);
            }
        })
    }

    fn serialize_inherent_sources<'a>(
        &mut self,
        sources: impl ExactSizeIterator<Item = &'a verum_ast::source_implementation::AssociatedImplementationSource>,
    ) -> VbcResult<()> {
        encode_varint(sources.len() as u64, &mut self.output);
        for source in sources {
            self.serialize_implementation(source)?;
        }
        Ok(())
    }

    fn serialize_protocol_rows(&mut self, rows: &[crate::types::ProtocolImpl]) -> VbcResult<()> {
        encode_varint(rows.len() as u64, &mut self.output);
        for row in rows {
            self.serialize_protocol_row(row)?;
        }
        Ok(())
    }

    fn serialize_protocol_row(&mut self, proto_impl: &crate::types::ProtocolImpl) -> VbcResult<()> {
        encode_u32(proto_impl.protocol.0, &mut self.output);
        encode_varint(proto_impl.methods.len() as u64, &mut self.output);
        for &method in &proto_impl.methods {
            encode_u32(method, &mut self.output);
        }
        // minor >= 4: associated-type bindings (`type Item = &T;`)
        // — varint count + [u32 name-StringId, TypeRef]*.  The
        // reader gates on header.version_minor, so pre-4 readers
        // reject the archive cleanly via is_version_compatible
        // rather than mis-parsing mid-stream (Pillar-3 increment 1
        // / ARRAY-ITER-CONCRETIZE-1).
        encode_varint(proto_impl.associated_types.len() as u64, &mut self.output);
        for (name, tref) in &proto_impl.associated_types {
            encode_u32(name.0, &mut self.output);
            self.serialize_type_ref(tref)?;
        }
        // v7: per-impl protocol type-args as source-rendered
        // string ids (see ProtocolImpl.protocol_args_text).
        // Readers gate on header.version_minor >= 7.
        encode_varint(proto_impl.protocol_args_text.len() as u64, &mut self.output);
        for sid in &proto_impl.protocol_args_text {
            encode_u32(sid.0, &mut self.output);
        }
        // v14: impl generic params with FUNCTION-typed bounds —
        // varint count + [u32 name-StringId, TypeRef]*. Same shape and
        // same gating as the associated-type bindings above; pre-14
        // data has none and defaults EMPTY (T0997).
        encode_varint(proto_impl.type_param_fn_bounds.len() as u64, &mut self.output);
        for (name, bound) in &proto_impl.type_param_fn_bounds {
            encode_u32(name.0, &mut self.output);
            encode_u32(bound.0, &mut self.output);
        }
        self.output.push(u8::from(proto_impl.source_implementation.is_some()));
        if let Some(source) = &proto_impl.source_implementation {
            self.serialize_implementation(source)?;
        }
        self.output.push(u8::from(proto_impl.application.is_some()));
        if let Some(head) = &proto_impl.application {
            self.output.extend_from_slice(&head.scope);
            encode_varint(head.arguments.len() as u64, &mut self.output);
            for argument in &head.arguments { self.serialize_type_ref(argument)?; }
        }
        Ok(())
    }

    /// Serializes a type parameter descriptor.
    fn serialize_type_param(&mut self, param: &TypeParamDescriptor) -> VbcResult<()> {
        encode_u32(param.name.0, &mut self.output);
        encode_u16(param.id.0, &mut self.output);
        self.output.push(param.variance as u8);

        // Bounds
        encode_varint(param.bounds.len() as u64, &mut self.output);
        for bound in &param.bounds {
            encode_u32(bound.0, &mut self.output);
        }

        // Default type
        if let Some(ref default) = param.default {
            self.output.push(1);
            self.serialize_type_ref(default)?;
        } else {
            self.output.push(0);
        }

        // minor >= 11: TYPEBOUND-CARRY (T0701 fn-bound leg).  The
        // Function-typed bound of a generic (`F: fn(I.Item) -> B`) is
        // the ONLY determination of an impl-level existential like `B`
        // (absent from the for-type args); pre-11 the wire dropped it,
        // so the sidecar built from `archive.load_module` (a wire
        // round-trip) lost the linkage and `m.next()` judged `Some(_)`
        // E404 while the receiver was fully concrete.  Reader gates on
        // header.version_minor; pre-11 readers reject via
        // is_version_compatible.
        encode_varint(param.type_bounds.len() as u64, &mut self.output);
        for tb in &param.type_bounds {
            self.serialize_type_ref(tb)?;
        }

        Ok(())
    }

    /// Serializes a field descriptor.
    fn serialize_field(&mut self, field: &FieldDescriptor) -> VbcResult<()> {
        encode_u32(field.name.0, &mut self.output);
        self.serialize_type_ref(&field.type_ref)?;
        encode_u32(field.offset, &mut self.output);
        self.output.push(field.visibility as u8);
        // minor >= 3: refinement predicate carriage (REFINE-FIELD-
        // DYNAMIC-BYPASS-1 phase 2). Fixed-width appends — the reader
        // gates on header.version_minor, so pre-3 readers reject the
        // archive cleanly via is_version_compatible rather than
        // mis-parsing mid-stream.
        encode_u32(field.refinement_src.0, &mut self.output);
        encode_u32(field.refinement_binding.0, &mut self.output);
        // v2.9 — UNIFIED-CROSS-MODULE-TYPE-IDENTITY (T0533/T0109): the
        // field's source-verbatim type NAME. Fixed-width trailing append;
        // reader gates on version_minor >= 9. Sibling of refinement_src.
        encode_u32(field.type_name.0, &mut self.output);
        // v2.18: semantic declaration, separate from runtime layout.
        match &field.declaration_type {
            Some(ty) => {
                self.output.push(1);
                self.serialize_type_ref(ty)?;
            }
            None => self.output.push(0),
        }
        // v2.25: full declaration policy; absence is explicitly unknown.
        match field.declared_visibility {
            None => self.output.push(0),
            Some(DeclaredFieldVisibility::Private) => self.output.push(1),
            Some(DeclaredFieldVisibility::Public) => self.output.push(2),
            Some(DeclaredFieldVisibility::Cog) => self.output.push(3),
            Some(DeclaredFieldVisibility::Super) => self.output.push(4),
            Some(DeclaredFieldVisibility::In(scope)) => {
                self.output.push(5);
                encode_u32(scope.0, &mut self.output);
            }
            Some(DeclaredFieldVisibility::Internal) => self.output.push(6),
            Some(DeclaredFieldVisibility::Protected) => self.output.push(7),
        }
        Ok(())
    }

    /// Serializes a variant descriptor.
    fn serialize_variant(&mut self, variant: &VariantDescriptor) -> VbcResult<()> {
        encode_u32(variant.name.0, &mut self.output);
        encode_u32(variant.tag, &mut self.output);
        self.output.push(variant.kind as u8);
        self.output.push(variant.arity);

        // Payload type
        if let Some(ref payload) = variant.payload {
            self.output.push(1);
            self.serialize_type_ref(payload)?;
        } else {
            self.output.push(0);
        }

        // Fields (for record variants)
        encode_varint(variant.fields.len() as u64, &mut self.output);
        for field in &variant.fields {
            self.serialize_field(field)?;
        }

        self.output.push(match variant.method_dispatch {
            None => 0,
            Some(method) => {
                use verum_ast::method_dispatch::ReceiverKind::*;
                let receiver = match method.receiver {
                    None => 1, SelfValue => 2, SelfRef => 3, SelfMut => 4,
                };
                receiver | (u8::from(method.is_async) << 3)
                    | (u8::from(method.has_generics) << 4)
                    | (u8::from(method.returns_self) << 5)
            }
        });
        Ok(())
    }

    /// Serializes a type reference.
    fn serialize_type_ref(&mut self, type_ref: &TypeRef) -> VbcResult<()> {
        match type_ref {
            TypeRef::Concrete(id) => {
                self.output.push(0x01);
                encode_u32(id.0, &mut self.output);
            }
            TypeRef::Generic(param_id) => {
                self.output.push(0x02);
                encode_u16(param_id.0, &mut self.output);
            }
            TypeRef::Instantiated { base, args } => {
                self.output.push(0x03);
                encode_u32(base.0, &mut self.output);
                encode_varint(args.len() as u64, &mut self.output);
                for arg in args {
                    self.serialize_type_ref(arg)?;
                }
            }
            TypeRef::Function {
                is_async,
                params,
                return_type,
                contexts,
            } => {
                self.output.push(0x04 | (u8::from(*is_async) << 4));
                encode_varint(params.len() as u64, &mut self.output);
                for param in params {
                    self.serialize_type_ref(param)?;
                }
                self.serialize_type_ref(return_type)?;
                encode_varint(contexts.len() as u64, &mut self.output);
                for ctx in contexts {
                    encode_u32(ctx.0, &mut self.output);
                }
            }
            TypeRef::Reference {
                inner,
                mutability,
                tier,
            } => {
                let tag = 0x05 | ((*mutability as u8) << 4) | ((*tier as u8) << 6);
                self.output.push(tag);
                self.serialize_type_ref(inner)?;
            }
            TypeRef::Tuple(elems) => {
                self.output.push(0x06);
                encode_varint(elems.len() as u64, &mut self.output);
                for elem in elems {
                    self.serialize_type_ref(elem)?;
                }
            }
            TypeRef::Array { element, length } => {
                self.output.push(0x07);
                self.serialize_type_ref(element)?;
                encode_u64(*length, &mut self.output);
            }
            TypeRef::Slice(inner) => {
                self.output.push(0x08);
                self.serialize_type_ref(inner)?;
            }
            TypeRef::Rank2Function {
                is_async,
                type_param_count,
                params,
                return_type,
                contexts,
            } => {
                self.output.push(0x0C | (u8::from(*is_async) << 4));
                encode_u16(*type_param_count, &mut self.output);
                encode_varint(params.len() as u64, &mut self.output);
                for param in params {
                    self.serialize_type_ref(param)?;
                }
                self.serialize_type_ref(return_type)?;
                encode_varint(contexts.len() as u64, &mut self.output);
                for ctx in contexts {
                    encode_u32(ctx.0, &mut self.output);
                }
            }
            TypeRef::AssociatedProjection { base, qualifier, assoc, args } => {
                if assoc.is_empty() || args.len() > crate::types::MAX_TYPE_APPLICATION_ARGUMENTS
                    || qualifier.as_ref().is_some_and(|application| application.args.len() > crate::types::MAX_TYPE_APPLICATION_ARGUMENTS) {
                    return Err(VbcError::Serialization("invalid associated projection application".into()));
                }
                self.output.push(0x0E);
                self.serialize_type_ref(base)?;
                self.output.push(u8::from(qualifier.is_some()));
                if let Some(application) = qualifier {
                    encode_u32(application.protocol.0, &mut self.output);
                    encode_varint(application.args.len() as u64, &mut self.output);
                    for argument in &application.args {
                        self.serialize_type_ref(argument)?;
                    }
                }
                let bytes = assoc.as_bytes();
                encode_varint(bytes.len() as u64, &mut self.output);
                self.output.extend_from_slice(bytes);
                encode_varint(args.len() as u64, &mut self.output);
                for argument in args {
                    self.serialize_type_ref(argument)?;
                }
            }
            TypeRef::RecordFieldProjection { owner, ordinal } => {
                self.output.push(0x0D);
                encode_u32(owner.0, &mut self.output);
                encode_u32(*ordinal, &mut self.output);
            }
            TypeRef::Dynamic(object) => {
                self.output.push(0x10);
                encode_varint(object.bounds.len() as u64, &mut self.output);
                for bound in &object.bounds {
                    self.serialize_protocol_application(bound)?;
                }
                encode_varint(object.bindings.len() as u64, &mut self.output);
                for binding in &object.bindings {
                    self.serialize_protocol_application(&binding.owner)?;
                    encode_varint(binding.member.len() as u64, &mut self.output);
                    self.output.extend_from_slice(binding.member.as_bytes());
                    self.serialize_type_ref(&binding.value)?;
                }
            }
            TypeRef::ConstSequence(values) => {
                values.validate()?;
                self.output.push(0x0F);
                values.encode(&mut self.output);
            }
            TypeRef::ConstValue(v) => {
                // CONST-GENERIC-VALUE-CARRY-1 (format 2.8): const-generic
                // value argument.  Fixed 8-byte two's-complement payload —
                // the archive reader gates on header.version_minor, so
                // pre-8 readers reject the archive cleanly via
                // is_version_compatible rather than mis-parsing.
                self.output.push(0x0B);
                encode_u64(*v as u64, &mut self.output);
            }
        }
        Ok(())
    }

    fn serialize_protocol_application(
        &mut self,
        application: &crate::types::ProtocolApplication,
    ) -> VbcResult<()> {
        encode_u32(application.protocol.0, &mut self.output);
        encode_varint(application.args.len() as u64, &mut self.output);
        for argument in &application.args {
            self.serialize_type_ref(argument)?;
        }
        Ok(())
    }

    /// Serializes a function descriptor.
    fn serialize_function_descriptor(
        &mut self,
        desc: &FunctionDescriptor,
        signatures: &mut crate::source_signature_codec::table::Writer,
    ) -> VbcResult<()> {
        crate::parameter_convention::validate_body(desc)
            .map_err(|message| VbcError::Serialization(message.into_string()))?;
        encode_u32(desc.id.0, &mut self.output);
        encode_u32(desc.name.0, &mut self.output);
        self.serialize_optional_u32(desc.parent_type.map(|t| t.0));
        self.output.push(desc.visibility as u8);

        // Flags
        let flags = (desc.is_inline_candidate as u8)
            | ((desc.is_generic as u8) << 1)
            | ((desc.is_generator as u8) << 2)
            | ((desc.has_source_body as u8) << 3)
            | ((desc.owned_value_parameters as u8) << 4)
            | ((desc.closure_capture_count.is_some() as u8) << 5)
            | ((u8::from(desc.invocation_type_params != 0)) << 6)
            | if desc.is_gpu_only { crate::format::FUNCTION_GPU_ONLY } else { 0 };
        self.output.push(flags);

        // Properties
        encode_u16(desc.properties.bits(), &mut self.output);

        // Bytecode location
        encode_u32(desc.bytecode_offset, &mut self.output);
        encode_u32(desc.bytecode_length, &mut self.output);
        encode_u16(desc.locals_count, &mut self.output);
        encode_u16(desc.register_count, &mut self.output);
        encode_u16(desc.max_stack, &mut self.output);
        if let Some(count) = desc.closure_capture_count {
            encode_u16(count, &mut self.output);
        }
        if desc.invocation_type_params != 0 {
            encode_u16(desc.invocation_type_params, &mut self.output);
        }

        // Type parameters
        encode_varint(desc.type_params.len() as u64, &mut self.output);
        for param in &desc.type_params {
            self.serialize_type_param(param)?;
        }

        // Parameters
        encode_varint(desc.params.len() as u64, &mut self.output);
        for param in &desc.params {
            encode_u32(param.name.0, &mut self.output);
            self.serialize_type_ref(&param.type_ref)?;
            self.output.push(param.is_mut as u8);
            self.serialize_optional_u32(param.default.map(|c| c.0));
        }

        // Return type
        self.serialize_type_ref(&desc.return_type)?;

        // Contexts
        encode_varint(desc.contexts.len() as u64, &mut self.output);
        for ctx in &desc.contexts {
            encode_u32(ctx.0, &mut self.output);
        }

        // Generator metadata (only if is_generator)
        if desc.is_generator {
            // has_yield_type flag
            self.output.push(desc.yield_type.is_some() as u8);
            if let Some(ref yield_type) = desc.yield_type {
                self.serialize_type_ref(yield_type)?;
            }
            encode_u16(desc.suspend_point_count, &mut self.output);
        }

        // #87 — intrinsic-name marker for inlinable stdlib constants
        // (`__const_val_<N>` etc.).  Trailing optional StringId for
        // forward-compatibility — legacy decoders that stop after
        // `suspend_point_count` simply ignore the trailing bytes; the
        // deserialiser treats a missing trailing field as `None`
        // (the safe default — ordinary function with no inline
        // marker).  See `FunctionDescriptor::intrinsic_name`.
        self.serialize_optional_u32(desc.intrinsic_name.map(|s| s.0));

        // #97 — is_const marker so the archive-driven typechecker can
        // distinguish const-as-zero-arg-function from genuine
        // zero-arg functions.  Trailing single byte for
        // forward-compatibility; legacy decoders ignore the trailing
        // byte and `is_const` defaults to `false`.  See
        // `FunctionDescriptor::is_const`.
        self.output.push(desc.is_const as u8);

        // v2.2 — FUNC-REGISTRY-QUALIFICATION-1: trailing register→owner-type
        // hints (AOT-only; the interpreter never reads them).  Unlike the
        // fixed is_const/intrinsic_name trailing bytes, this is VARIABLE
        // length, so the reader gates it on format minor >= 2 rather than the
        // `offset < data.len()` heuristic.  Every v2.2 descriptor writes the
        // count (0 when there are no hints).
        encode_varint(desc.register_type_hints.len() as u64, &mut self.output);
        for hint in &desc.register_type_hints {
            encode_u16(hint.register, &mut self.output);
            encode_u32(hint.type_name.0, &mut self.output);
        }

        // v2.6 — RETNAME-CARRY-1: source-level rendered return-type name,
        // carried verbatim so the loader never re-derives it from the
        // lossy lowered TypeRef (PTR carrier → "USize", Instantiated →
        // base-only).  Fixed-size optional u32; reader gates on format
        // minor >= 6.
        self.serialize_optional_u32(desc.return_type_name.map(|s| s.0));

        // v2.10 — PARAMNAME-CARRY: per-param source-verbatim declared
        // type spellings (the param twin of RETNAME-CARRY; see
        // `ParamDescriptor::type_name`).  Self-describing trailing
        // section — varint count (always the param count) then one
        // optional StringId per param — gated on format minor >= 10.
        encode_varint(desc.params.len() as u64, &mut self.output);
        for param in &desc.params {
            let carried = if param.type_name == crate::types::StringId::EMPTY {
                None
            } else {
                Some(param.type_name.0)
            };
            self.serialize_optional_u32(carried);
        }

        // v2.13 — FN-ORIGIN-MODULE carry: the declaring FILE submodule's
        // dotted path, the free-function twin of v2.12's
        // `TypeDescriptor.origin_module`.  Same trailing optional-u32
        // discipline; pre-2.13 readers stop before it and decode `None`.
        self.serialize_optional_u32(desc.origin_module.map(|s| s.0));

        // v2.16: declaration-owned explicit generic slots, not a guessed suffix.
        encode_varint(desc.explicit_type_param_ids.len() as u64, &mut self.output);
        for id in &desc.explicit_type_param_ids {
            self.serialize_optional_u32(id.map(|id| u32::from(id.0)));
        }

        // v2.20: explicit bounded receipt tail, using the canonical TypeRef wire.
        let uses = desc
            .value_uses
            .as_ref()
            .map(|p| p.uses.as_slice())
            .unwrap_or(&[]);
        if uses.len() > crate::value_use::MAX_VALUE_USES {
            return Err(crate::error::VbcError::Serialization(
                "value-use budget exceeded".to_owned(),
            ));
        }
        encode_varint(uses.len() as u64, &mut self.output);
        if let Some(plan) = desc.value_uses.as_ref().filter(|_| !uses.is_empty()) {
            use verum_common::value_use::{DuplicationOperation, ValueUseOperation, ValueUseSite};
            self.output.extend_from_slice(&plan.body_hash);
            self.output.extend_from_slice(&plan.signature_hash);
            for receipt in uses {
                encode_u32(receipt.event.id.0, &mut self.output);
                encode_u32(receipt.event.binding.0, &mut self.output);
                self.serialize_optional_u32(receipt.event.destination.map(|b| b.0));
                match receipt.event.site {
                    ValueUseSite::Local => self.output.push(0),
                    ValueUseSite::Argument(index) => {
                        self.output.push(1);
                        encode_u16(index, &mut self.output);
                    }
                    ValueUseSite::Return => self.output.push(2),
                }
                self.output.push(match receipt.event.operation {
                    ValueUseOperation::Unknown => 0,
                    ValueUseOperation::Borrow => 1,
                    ValueUseOperation::Copy(DuplicationOperation::Carrier) => 2,
                    ValueUseOperation::Copy(DuplicationOperation::ValueCopy) => 3,
                    ValueUseOperation::Transfer => 4,
                });
                encode_u32(receipt.instruction, &mut self.output);
                encode_u16(receipt.operand.0, &mut self.output);
                self.output.push(receipt.declaration_type.is_some() as u8);
                if let Some(ty) = &receipt.declaration_type {
                    self.serialize_type_ref(ty)?;
                }
            }
        }
        // v2.23: absence is distinct from a proved zero-parameter declaration.
        self.output.push(desc.semantic_params.is_some() as u8);
        if let Some(params) = &desc.semantic_params {
            if params.len() != desc.params.len() {
                return Err(crate::error::VbcError::Serialization(
                    "semantic parameter roster arity mismatch".into(),
                ));
            }
            encode_varint(params.len() as u64, &mut self.output);
            for ty in params {
                self.output.push(ty.is_some() as u8);
                if let Some(ty) = ty { self.serialize_type_ref(ty)?; }
            }
        }
        // v2.27: semantic results are independent of the erased ABI result.
        self.output.push(desc.semantic_return.is_some() as u8);
        if let Some(ty) = &desc.semantic_return { self.serialize_type_ref(ty)?; }
        signatures.write(
            &mut self.output,
            desc.source_signature.as_deref(),
            desc.parent_type.is_some(),
            desc.params.len(),
        )?;
        self.output.push(desc.declaration_identity.is_some() as u8);
        if let Some(identity) = &desc.declaration_identity {
            encode_u32(identity.source_name.0, &mut self.output);
            self.output.push(identity.lexical_parent.is_some() as u8);
            if let Some(parent) = identity.lexical_parent {
                encode_u32(parent.0, &mut self.output);
            }
        }
        self.output.push(desc.source_receiver.is_some() as u8);
        if let Some(receiver) = &desc.source_receiver { self.serialize_type_ref(receiver)?; }
        self.output.push(desc.source_definition.is_some() as u8);
        if let Some(identity) = &desc.source_definition {
            if identity.version != verum_ast::source_definition::VERSION || !desc.has_source_body {
                return Err(crate::error::VbcError::Serialization("invalid source definition identity".into()));
            }
            encode_u16(identity.version, &mut self.output);
            self.output.extend_from_slice(&identity.digest);
            self.output.push(identity.implementation_scope.is_some() as u8);
            if let Some(scope) = identity.implementation_scope {
                self.output.extend_from_slice(&scope);
            }
        }
        Ok(())
    }

    /// Serializes a constant.
    fn serialize_constant(&mut self, constant: &Constant) -> VbcResult<()> {
        self.output.push(constant.tag());
        match constant {
            Constant::Int(v) => encode_i64(*v, &mut self.output),
            // T0272: 16 raw bytes (hi u64, lo u64) + a sign byte. Fixed-size,
            // additive tag 0x09 — old readers reject it via InvalidConstantTag,
            // never mis-slice a following constant.
            Constant::Int128 { raw, signed } => {
                encode_u64((*raw >> 64) as u64, &mut self.output);
                encode_u64(*raw as u64, &mut self.output);
                self.output.push(*signed as u8);
            }
            Constant::Float(v) => encode_f64(*v, &mut self.output),
            Constant::String(id) => encode_u32(id.0, &mut self.output),
            Constant::Type(type_ref) => self.serialize_type_ref(type_ref)?,
            Constant::Function(id) => encode_u32(id.0, &mut self.output),
            Constant::Protocol(id) => encode_u32(id.0, &mut self.output),
            Constant::Array(items) => {
                encode_varint(items.len() as u64, &mut self.output);
                for item in items {
                    encode_u32(item.0, &mut self.output);
                }
            }
            Constant::Bytes(bytes) => {
                encode_varint(bytes.len() as u64, &mut self.output);
                self.output.extend_from_slice(bytes);
            }
        }
        Ok(())
    }

    /// Serializes a specialization entry.
    fn serialize_specialization(&mut self, spec: &SpecializationEntry) -> VbcResult<()> {
        encode_u32(spec.generic_fn.0, &mut self.output);
        encode_u64(spec.hash, &mut self.output);
        encode_u32(spec.bytecode_offset, &mut self.output);
        encode_u32(spec.bytecode_length, &mut self.output);
        encode_u16(spec.register_count, &mut self.output);

        encode_varint(spec.type_args.len() as u64, &mut self.output);
        for arg in &spec.type_args {
            self.serialize_type_ref(arg)?;
        }

        Ok(())
    }

    /// Serializes a source map.
    fn serialize_source_map(&mut self, source_map: &SourceMap) -> VbcResult<u32> {
        let start = self.output.len();

        // Files
        encode_varint(source_map.files.len() as u64, &mut self.output);
        for file in &source_map.files {
            encode_u32(file.0, &mut self.output);
        }

        // Entries
        encode_varint(source_map.entries.len() as u64, &mut self.output);
        for entry in &source_map.entries {
            encode_u32(entry.bytecode_offset, &mut self.output);
            encode_u16(entry.file_idx, &mut self.output);
            encode_u32(entry.line, &mut self.output);
            encode_u16(entry.column, &mut self.output);
        }

        Ok((self.output.len() - start) as u32)
    }

    /// Serializes the extensions section (tensor metadata, FFI, dependencies).
    ///
    /// Returns (offset, size, extra_flags) where extra_flags are VbcFlags
    /// indicating which tensor metadata is present.
    ///
    /// Extension section format:
    /// - u8 section_mask: bitmask of present sections
    ///  - 0x01: shape_metadata (tensor shapes)
    ///  - 0x02: device_hints (GPU/CPU placement)
    ///  - 0x04: distribution (distributed training)
    ///  - 0x08: autodiff_graph (gradient computation)
    ///  - 0x10: mlir_hints (optimization hints)
    ///  - 0x20: ffi_tables (libraries, symbols, layouts)
    ///  - 0x40: dependencies (module dependencies)
    ///  - 0x80: external_function_names (cross-module Call name table)
    /// - For each present section: u32 length + bincode data
    fn serialize_extensions(&mut self, module: &VbcModule) -> VbcResult<(u32, u32, VbcFlags)> {
        // Check if any tensor metadata is present
        let has_shapes = !module.shape_metadata.is_empty();
        let has_device_hints = !module.device_hints.is_empty();
        let has_distribution = !module.distribution.is_empty();
        let has_autodiff = !module.autodiff_graph.is_empty();
        let has_mlir_hints = !module.mlir_hints.is_empty();
        let has_ffi = !module.ffi_libraries.is_empty()
            || !module.ffi_symbols.is_empty()
            || !module.ffi_layouts.is_empty();
        let has_dependencies = !module.dependencies.is_empty();
        let has_external_funcs = !module.external_function_names.is_empty();
        // Task #11 Phase 3: mount_aliases trailing record gates
        // extensions section emission too — otherwise a module
        // whose ONLY non-default extension is the alias table
        // (typical for selectively-mount-rename stdlib modules)
        // would skip serialize_extensions entirely and lose the
        // alias data at the archive boundary.
        let has_mount_aliases = !module.mount_aliases.is_empty();
        // T0737: the six module-level tables the format used to drop on the
        // floor. `deserialize` hardcoded them empty and the comment there said
        // so; a script cache round trip therefore returned a module with no
        // global constructors, and every run after the first skipped static
        // initialisation. They gate emission for the same reason
        // `mount_aliases` does — a module whose only non-default extension is
        // one of these must still get an extensions region.
        let heavy_ok = self.program_tables;
        let has_module_tables = !module.global_ctors.is_empty()
            || !module.global_dtors.is_empty()
            || !module.context_names.is_empty()
            || (heavy_ok && !module.field_id_to_name.is_empty())
            || (heavy_ok && !module.type_field_layouts.is_empty())
            || module.user_function_start != 0;
        // Four more the format forgot, in a record of their own so the
        // six-field record written before this line stays readable.
        // `function_variants` is the one with teeth: monomorphisation
        // variant sets decide which specialisation a generic call selects.
        let has_module_tables2 = !module.cfg_keys.is_empty()
            || !module.function_variants.is_empty()
            || !module.theorems.is_empty()
            || !module.discharge_receipts.is_empty();
        let has_declaration_bindings = !module.declaration_type_bindings.is_empty();
        let has_typed_facts = !module.typed_facts.is_empty();

        if !has_shapes
            && !has_device_hints
            && !has_distribution
            && !has_autodiff
            && !has_mlir_hints
            && !has_ffi
            && !has_dependencies
            && !has_external_funcs
            && !has_mount_aliases
            && !has_module_tables
            && !has_module_tables2
            && !has_declaration_bindings
            && !has_typed_facts
        {
            // No extensions, return zeros
            return Ok((0, 0, VbcFlags::empty()));
        }

        let start = self.output.len();
        let mut extra_flags = VbcFlags::empty();

        // Extension section header: bitmask of present sections
        let mut section_mask: u8 = 0;
        if has_shapes {
            section_mask |= 0x01;
            extra_flags |= VbcFlags::HAS_TENSORS;
        }
        if has_device_hints {
            section_mask |= 0x02;
            extra_flags |= VbcFlags::HAS_GPU;
        }
        if has_distribution {
            section_mask |= 0x04;
        }
        if has_autodiff {
            section_mask |= 0x08;
            extra_flags |= VbcFlags::HAS_AUTODIFF;
        }
        if has_mlir_hints {
            section_mask |= 0x10;
        }
        if has_ffi {
            section_mask |= 0x20;
            // HAS_FFI flag is already set based on ffi_symbols in update_flags()
        }
        if has_dependencies {
            section_mask |= 0x40;
        }
        if has_external_funcs {
            section_mask |= 0x80;
        }
        self.output.push(section_mask);

        // Serialize each present section using bincode
        // Each section: u32 length + bincode data
        if has_shapes {
            let data = bincode::serialize(&module.shape_metadata).map_err(|e| {
                crate::error::VbcError::Serialization(format!("shape_metadata: {}", e))
            })?;
            encode_u32(data.len() as u32, &mut self.output);
            self.output.extend_from_slice(&data);
        }

        if has_device_hints {
            let data = bincode::serialize(&module.device_hints).map_err(|e| {
                crate::error::VbcError::Serialization(format!("device_hints: {}", e))
            })?;
            encode_u32(data.len() as u32, &mut self.output);
            self.output.extend_from_slice(&data);
        }

        if has_distribution {
            let data = bincode::serialize(&module.distribution).map_err(|e| {
                crate::error::VbcError::Serialization(format!("distribution: {}", e))
            })?;
            encode_u32(data.len() as u32, &mut self.output);
            self.output.extend_from_slice(&data);
        }

        if has_autodiff {
            let data = bincode::serialize(&module.autodiff_graph).map_err(|e| {
                crate::error::VbcError::Serialization(format!("autodiff_graph: {}", e))
            })?;
            encode_u32(data.len() as u32, &mut self.output);
            self.output.extend_from_slice(&data);
        }

        if has_mlir_hints {
            let data = bincode::serialize(&module.mlir_hints)
                .map_err(|e| crate::error::VbcError::Serialization(format!("mlir_hints: {}", e)))?;
            encode_u32(data.len() as u32, &mut self.output);
            self.output.extend_from_slice(&data);
        }

        // FFI tables: libraries, symbols, layouts bundled together
        if has_ffi {
            let ffi_bundle = FfiBundle {
                libraries: &module.ffi_libraries,
                symbols: &module.ffi_symbols,
                layouts: &module.ffi_layouts,
            };
            let data = bincode::serialize(&ffi_bundle)
                .map_err(|e| crate::error::VbcError::Serialization(format!("ffi_tables: {}", e)))?;
            encode_u32(data.len() as u32, &mut self.output);
            self.output.extend_from_slice(&data);
        }

        // Dependencies
        if has_dependencies {
            let data = bincode::serialize(&module.dependencies).map_err(|e| {
                crate::error::VbcError::Serialization(format!("dependencies: {}", e))
            })?;
            encode_u32(data.len() as u32, &mut self.output);
            self.output.extend_from_slice(&data);
        }

        // Cross-module call name table — populated at codegen finalize
        // (`build_module`'s tail in `crates/verum_vbc/src/codegen/mod.rs`)
        // and consumed by the archive loader to satisfy
        // `ArchiveBodyRemap::map_function`'s Tier-2 name fallback for
        // cross-module Call ids without each external reference paying
        // the cost of a full FunctionDescriptor stub.
        if has_external_funcs {
            let data = bincode::serialize(&module.external_function_names).map_err(|e| {
                crate::error::VbcError::Serialization(format!(
                    "external_function_names: {}",
                    e
                ))
            })?;
            encode_u32(data.len() as u32, &mut self.output);
            self.output.extend_from_slice(&data);
        }

        // Task #11 Phase 3: mount_aliases trailing section (continuation).
        //
        // The legacy `section_mask` byte exhausted all 8 bits at the
        // `external_function_names` (0x80) addition, so any further
        // archive section needs a continuation slot.  We append
        // mount_aliases here as a length-prefixed trailing record,
        // present iff `mount_aliases` is non-empty.  The deserializer
        // reads this slot only when there are bytes left in the
        // extensions region — so old archives without the trailing
        // record stay structurally valid (their extensions region
        // ends right after `external_function_names`).
        //
        // Wire form: `u32 byte_len + bincode(Vec<(StringId, FunctionId)>)`.
        if !module.mount_aliases.is_empty()
            || has_module_tables
            || has_module_tables2
            || has_declaration_bindings
            || has_typed_facts
        {
            // The slot is written even when EMPTY once a further record
            // follows it: these trailing records are positional, so a reader
            // would otherwise take the next record's length prefix for this
            // one's. An empty slot costs four bytes and old readers skip it
            // (they read len=0 and stop).
            let data = bincode::serialize(&module.mount_aliases).map_err(|e| {
                crate::error::VbcError::Serialization(format!("mount_aliases: {}", e))
            })?;
            encode_u32(data.len() as u32, &mut self.output);
            self.output.extend_from_slice(&data);
        }

        // T0737: module-level tables, second trailing record.
        // Wire form: `u32 byte_len + bincode((ctors, dtors, context_names,
        // field_id_to_name, type_field_layouts, user_function_start))`.
        // Present iff at least one of them is non-default; readers that
        // predate it simply stop at the end of the previous record.
        if has_module_tables || has_module_tables2 || has_declaration_bindings || has_typed_facts {
            // Sort once before bincode's sizing and writing passes. An archive
            // member omits both program tables without traversing either.
            let mut layouts = List::new();
            let field_names = if heavy_ok {
                layouts.extend(module.type_field_layouts.iter().map(|(name, fields)| (name.as_str(), fields)));
                layouts.sort_unstable_by_key(|(name, _)| *name);
                module.field_id_to_name.as_slice()
            } else {
                &[]
            };
            let payload = (
                &module.global_ctors,
                &module.global_dtors,
                &module.context_names,
                field_names,
                FieldLayouts(layouts),
                module.user_function_start,
            );
            let data = bincode::serialize(&payload).map_err(|e| {
                crate::error::VbcError::Serialization(format!("module_tables: {}", e))
            })?;
            encode_u32(data.len() as u32, &mut self.output);
            self.output.extend_from_slice(&data);
        }

        // T0737: third trailing record — cfg keys, monomorphisation variant
        // sets, theorems, discharge receipts. Written whenever EITHER this
        // record or the previous one has content, so the pair stays
        // positionally unambiguous.
        if has_module_tables || has_module_tables2 || has_declaration_bindings || has_typed_facts {
            let payload = (
                &module.cfg_keys,
                &module.function_variants,
                &module.theorems,
                &module.discharge_receipts,
            );
            let data = bincode::serialize(&payload).map_err(|e| {
                crate::error::VbcError::Serialization(format!("module_tables2: {}", e))
            })?;
            encode_u32(data.len() as u32, &mut self.output);
            self.output.extend_from_slice(&data);
        }

        // 2.32: declaration lexical environments occupy the fourth trailing
        // record. Earlier positional records above must exist even when empty.
        if has_declaration_bindings {
            let data = crate::declaration_bindings_codec::encode(&module.declaration_type_bindings)?;
            encode_u32(data.len() as u32, &mut self.output);
            self.output.extend_from_slice(&data);
        } else if has_typed_facts {
            // Preserve positional slot 4 (empty) ahead of slot 5 (`VBTF`).
            encode_u32(0, &mut self.output);
        }

        // T6604: fifth trailing record — verified `VBTF` typed execution facts,
        // gated by `VbcFlags::HAS_TYPED_FACTS` so legacy/v127 archives without
        // the flag keep their exact wire format unchanged.
        if has_typed_facts {
            let data = module.typed_facts.to_bytes();
            let len = u32::try_from(data.len()).map_err(|_| {
                crate::error::VbcError::Serialization("typed_facts exceed u32 wire limit".into())
            })?;
            encode_u32(len, &mut self.output);
            self.output.extend_from_slice(&data);
            extra_flags |= VbcFlags::HAS_TYPED_FACTS;
        }

        Ok((
            start as u32,
            (self.output.len() - start) as u32,
            extra_flags,
        ))
    }

    /// Serializes an optional u32.
    fn serialize_optional_u32(&mut self, value: Option<u32>) {
        if let Some(v) = value {
            self.output.push(1);
            encode_u32(v, &mut self.output);
        } else {
            self.output.push(0);
        }
    }

    /// Finishes serialization and returns the output buffer.
    fn finish(self) -> Vec<u8> {
        self.output
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_serialize_empty_module() {
        let module = VbcModule::new("test".to_string());
        let bytes = serialize_module(&module).unwrap();

        // Check header
        assert_eq!(&bytes[0..4], crate::format::MAGIC);
        assert!(bytes.len() >= HEADER_SIZE);
    }

    #[test]
    fn test_serialize_with_strings() {
        let mut module = VbcModule::new("test_module".to_string());
        module.intern_string("hello");
        module.intern_string("world");

        let bytes = serialize_module(&module).unwrap();
        assert!(bytes.len() > HEADER_SIZE);
    }

    #[test]
    fn test_serialize_with_constant() {
        let mut module = VbcModule::new("test".to_string());
        module.add_constant(Constant::Int(42));
        module.add_constant(Constant::Float(3.14));

        let bytes = serialize_module(&module).unwrap();
        assert!(bytes.len() > HEADER_SIZE);
    }

    #[test]
    fn test_int128_constant_round_trips_t0272() {
        use crate::deserialize::deserialize_module;
        let mut module = VbcModule::new("i128_test".to_string());
        // Values that cannot survive an i64 collapse, both signednesses.
        module.add_constant(Constant::Int128 {
            raw: i128::MAX as u128,
            signed: true,
        });
        module.add_constant(Constant::Int128 {
            raw: i128::MIN as u128,
            signed: true,
        });
        module.add_constant(Constant::Int128 {
            raw: u128::MAX,
            signed: false,
        });

        let bytes = serialize_module(&module).unwrap();
        let loaded = deserialize_module(&bytes).unwrap();
        assert_eq!(
            loaded.constants[0],
            Constant::Int128 {
                raw: i128::MAX as u128,
                signed: true
            }
        );
        assert_eq!(
            loaded.constants[1],
            Constant::Int128 {
                raw: i128::MIN as u128,
                signed: true
            }
        );
        assert_eq!(
            loaded.constants[2],
            Constant::Int128 {
                raw: u128::MAX,
                signed: false
            }
        );
    }

    #[test]
    fn test_serialize_with_tensor_metadata() {
        use crate::deserialize::deserialize_module;
        use crate::metadata::{
            autodiff::{CheckpointBoundary, VjpRule},
            device::{BlockId, DevicePreference, ValueId},
            distribution::{MeshTopology, ShardingSpec},
            mlir::{FusionGroup, RegionId},
            shape::{DType, InstructionId, ShapeDim, StaticShape, SymbolDef},
        };

        let mut module = VbcModule::new("tensor_test".to_string());

        // Add shape metadata
        let batch_symbol = module
            .shape_metadata
            .define_symbol(SymbolDef::new("batch_size").with_bounds(1, 256));
        module.shape_metadata.add_static_shape(
            InstructionId(0),
            StaticShape::new(
                vec![ShapeDim::Symbolic(batch_symbol), ShapeDim::Static(1024)],
                DType::F32,
            ),
        );

        // Add device hints
        module
            .device_hints
            .set_placement(BlockId(0), DevicePreference::cuda());
        module
            .device_hints
            .set_placement(BlockId(1), DevicePreference::CPU);

        // Add distribution metadata
        module.distribution.set_mesh(MeshTopology::grid(4, 8));
        module
            .distribution
            .add_sharding(ValueId(0), ShardingSpec::shard_dim(2, 0, "hosts"));

        // Add autodiff graph
        module
            .autodiff_graph
            .add_vjp(VjpRule::new(crate::FunctionId(0), crate::FunctionId(1)));
        module.autodiff_graph.add_checkpoint(
            CheckpointBoundary::new(InstructionId(10), InstructionId(50))
                .with_memory_savings(1024 * 1024),
        );

        // Add MLIR hints
        module.mlir_hints.add_mlir_region(RegionId(0));
        module.mlir_hints.add_fusion_group(
            FusionGroup::new(
                0,
                vec![InstructionId(0), InstructionId(1), InstructionId(2)],
            )
            .with_pattern("matmul_bias")
            .with_speedup(1.5),
        );

        // Serialize
        let bytes = serialize_module(&module).unwrap();

        // Deserialize
        let loaded = deserialize_module(&bytes).unwrap();

        // Verify shape metadata
        assert!(!loaded.shape_metadata.is_empty());
        assert!(loaded.shape_metadata.get_shape(InstructionId(0)).is_some());
        let shape = loaded.shape_metadata.get_shape(InstructionId(0)).unwrap();
        assert_eq!(shape.ndim(), 2);
        assert_eq!(shape.dtype, DType::F32);

        // Verify device hints
        assert!(!loaded.device_hints.is_empty());
        assert!(matches!(
            loaded.device_hints.get_placement(BlockId(0)),
            DevicePreference::GPU { .. }
        ));
        assert!(matches!(
            loaded.device_hints.get_placement(BlockId(1)),
            DevicePreference::CPU
        ));

        // Verify distribution
        assert!(!loaded.distribution.is_empty());
        assert!(loaded.distribution.is_distributed());
        assert!(loaded.distribution.get_sharding(ValueId(0)).is_some());

        // Verify autodiff
        assert!(!loaded.autodiff_graph.is_empty());
        assert!(
            loaded
                .autodiff_graph
                .get_vjp(crate::FunctionId(0))
                .is_some()
        );
        assert_eq!(loaded.autodiff_graph.checkpoints.len(), 1);
        assert_eq!(
            loaded.autodiff_graph.checkpoint_memory_savings(),
            1024 * 1024
        );

        // Verify MLIR hints
        assert!(!loaded.mlir_hints.is_empty());
        assert_eq!(loaded.mlir_hints.mlir_regions.len(), 1);
        assert_eq!(loaded.mlir_hints.fusion_groups.len(), 1);
        let fusion_group = &loaded.mlir_hints.fusion_groups[0];
        assert_eq!(fusion_group.pattern, Some("matmul_bias".to_string()));
        assert_eq!(fusion_group.estimated_speedup, 1.5);

        // Verify flags are set correctly
        assert!(loaded.header.flags.contains(VbcFlags::HAS_TENSORS));
        assert!(loaded.header.flags.contains(VbcFlags::HAS_GPU));
        assert!(loaded.header.flags.contains(VbcFlags::HAS_AUTODIFF));
    }

    #[test]
    fn test_serialize_with_ffi_and_dependencies() {
        use crate::deserialize::deserialize_module;
        use crate::module::{
            CType, FfiLibrary, FfiPlatform, FfiSignature, FfiStructField, FfiStructLayout,
            FfiSymbol, MemoryEffects, ModuleDependency,
        };
        use smallvec::smallvec;

        let mut module = VbcModule::new("ffi_test".to_string());

        // Add FFI library
        let lib_name = module.intern_string(verum_common::platform_libs::MACOS_LIBSYSTEM);
        module.ffi_libraries.push(FfiLibrary {
            name: lib_name,
            platform: FfiPlatform::Darwin,
            required: true,
            version: None,
        });

        // Add second library for Windows
        let win_lib_name = module.intern_string(verum_common::platform_libs::WINDOWS_KERNEL32);
        let win_version = module.intern_string("10.0");
        module.ffi_libraries.push(FfiLibrary {
            name: win_lib_name,
            platform: FfiPlatform::Windows,
            required: false,
            version: Some(win_version),
        });

        // Add FFI symbol (getpid)
        let getpid_name = module.intern_string("getpid");
        module.ffi_symbols.push(FfiSymbol::new(
            getpid_name,
            FfiSignature::new(CType::I32, smallvec![]),
        ));

        // Add FFI symbol (malloc)
        let malloc_name = module.intern_string("malloc");
        let mut malloc_sym = FfiSymbol::new(
            malloc_name,
            FfiSignature::new(CType::Ptr, smallvec![CType::Size]),
        );
        malloc_sym.memory_effects = MemoryEffects::ALLOCS;
        module.ffi_symbols.push(malloc_sym);

        // Add FFI symbol with variadic signature (printf)
        let printf_name = module.intern_string("printf");
        let mut printf_sig = FfiSignature::new(CType::I32, smallvec![CType::CStr]);
        printf_sig.is_variadic = true;
        printf_sig.fixed_param_count = 1;
        let mut printf_sym = FfiSymbol::new(printf_name, printf_sig);
        printf_sym.memory_effects = MemoryEffects::IO;
        module.ffi_symbols.push(printf_sym);

        // Add FFI struct layout
        let point_name = module.intern_string("Point");
        let x_name = module.intern_string("x");
        let y_name = module.intern_string("y");
        module.ffi_layouts.push(FfiStructLayout {
            name: point_name,
            size: 16,
            align: 8,
            fields: vec![
                FfiStructField {
                    name: x_name,
                    c_type: CType::F64,
                    offset: 0,
                    size: 8,
                    align: 8,
                    nested_layout: None,
                },
                FfiStructField {
                    name: y_name,
                    c_type: CType::F64,
                    offset: 8,
                    size: 8,
                    align: 8,
                    nested_layout: None,
                },
            ],
            verum_type: None,
        });

        // Add dependencies
        let dep1_name = module.intern_string("std.core");
        module.dependencies.push(ModuleDependency {
            name: dep1_name,
            hash: 0x1234567890abcdef,
        });
        let dep2_name = module.intern_string("std.io");
        module.dependencies.push(ModuleDependency {
            name: dep2_name,
            hash: 0xfedcba0987654321,
        });

        // Update flags
        module.update_flags();

        // Serialize
        let bytes = serialize_module(&module).unwrap();

        // Deserialize
        let loaded = deserialize_module(&bytes).unwrap();

        // Verify FFI libraries
        assert_eq!(loaded.ffi_libraries.len(), 2);
        assert_eq!(
            loaded.get_string(loaded.ffi_libraries[0].name),
            Some(verum_common::platform_libs::MACOS_LIBSYSTEM)
        );
        assert_eq!(loaded.ffi_libraries[0].platform, FfiPlatform::Darwin);
        assert!(loaded.ffi_libraries[0].required);
        assert_eq!(
            loaded.get_string(loaded.ffi_libraries[1].name),
            Some(verum_common::platform_libs::WINDOWS_KERNEL32)
        );
        assert_eq!(loaded.ffi_libraries[1].platform, FfiPlatform::Windows);
        assert!(!loaded.ffi_libraries[1].required);

        // Verify FFI symbols
        assert_eq!(loaded.ffi_symbols.len(), 3);
        assert_eq!(
            loaded.get_string(loaded.ffi_symbols[0].name),
            Some("getpid")
        );
        assert_eq!(loaded.ffi_symbols[0].signature.return_type, CType::I32);
        assert!(loaded.ffi_symbols[0].signature.param_types.is_empty());

        assert_eq!(
            loaded.get_string(loaded.ffi_symbols[1].name),
            Some("malloc")
        );
        assert_eq!(loaded.ffi_symbols[1].signature.return_type, CType::Ptr);
        assert_eq!(loaded.ffi_symbols[1].signature.param_types.len(), 1);
        assert!(
            loaded.ffi_symbols[1]
                .memory_effects
                .contains(MemoryEffects::ALLOCS)
        );

        assert_eq!(
            loaded.get_string(loaded.ffi_symbols[2].name),
            Some("printf")
        );
        assert!(loaded.ffi_symbols[2].signature.is_variadic);
        assert_eq!(loaded.ffi_symbols[2].signature.fixed_param_count, 1);
        assert!(
            loaded.ffi_symbols[2]
                .memory_effects
                .contains(MemoryEffects::IO)
        );

        // Verify FFI struct layout
        assert_eq!(loaded.ffi_layouts.len(), 1);
        assert_eq!(loaded.get_string(loaded.ffi_layouts[0].name), Some("Point"));
        assert_eq!(loaded.ffi_layouts[0].size, 16);
        assert_eq!(loaded.ffi_layouts[0].align, 8);
        assert_eq!(loaded.ffi_layouts[0].fields.len(), 2);
        assert_eq!(
            loaded.get_string(loaded.ffi_layouts[0].fields[0].name),
            Some("x")
        );
        assert_eq!(loaded.ffi_layouts[0].fields[0].c_type, CType::F64);
        assert_eq!(loaded.ffi_layouts[0].fields[0].offset, 0);

        // Verify dependencies
        assert_eq!(loaded.dependencies.len(), 2);
        assert_eq!(
            loaded.get_string(loaded.dependencies[0].name),
            Some("std.core")
        );
        assert_eq!(loaded.dependencies[0].hash, 0x1234567890abcdef);
        assert_eq!(
            loaded.get_string(loaded.dependencies[1].name),
            Some("std.io")
        );
        assert_eq!(loaded.dependencies[1].hash, 0xfedcba0987654321);

        // Verify HAS_FFI flag is set
        assert!(loaded.header.flags.contains(VbcFlags::HAS_FFI));
    }

    #[cfg(feature = "compression")]
    #[test]
    fn test_compression_roundtrip_zstd() {
        use crate::compression::CompressionOptions;
        use crate::deserialize::deserialize_module;

        let mut module = VbcModule::new("compression_test".to_string());

        // Add a significant amount of bytecode (compressible data)
        // NOP instructions compress very well
        module.bytecode = vec![0x00; 4096]; // 4KB of zeros (highly compressible)

        // Add some strings and constants
        module.intern_string("hello");
        module.intern_string("world");
        module.add_constant(Constant::Int(42));
        module.add_constant(Constant::Float(3.14159));

        // Serialize with zstd compression
        let compressed_bytes =
            serialize_module_compressed(&module, CompressionOptions::zstd()).unwrap();

        // Serialize without compression for comparison
        let uncompressed_bytes = serialize_module(&module).unwrap();

        // Compressed should be smaller (zeros compress very well)
        assert!(
            compressed_bytes.len() < uncompressed_bytes.len(),
            "Compressed size ({}) should be less than uncompressed size ({})",
            compressed_bytes.len(),
            uncompressed_bytes.len()
        );

        // Verify COMPRESSED flag is set
        let flags_offset = 8; // After magic (4) + version (4)
        let flags_bits = u32::from_le_bytes(
            compressed_bytes[flags_offset..flags_offset + 4]
                .try_into()
                .unwrap(),
        );
        let flags = VbcFlags::from_bits_truncate(flags_bits);
        assert!(
            flags.contains(VbcFlags::COMPRESSED),
            "COMPRESSED flag should be set"
        );

        // Deserialize and verify roundtrip
        let loaded = deserialize_module(&compressed_bytes).unwrap();
        assert_eq!(loaded.name, "compression_test");
        assert_eq!(loaded.bytecode.len(), 4096);
        assert!(loaded.bytecode.iter().all(|&b| b == 0x00));
        assert_eq!(
            loaded.get_string(crate::types::StringId(0)),
            Some("")
        );
        assert_eq!(
            loaded.get_string(crate::types::StringId(loaded.header.module_name_offset)),
            Some("compression_test")
        );
        assert_eq!(loaded.constants.len(), 2);
    }

    #[cfg(feature = "compression")]
    #[test]
    fn test_compression_roundtrip_lz4() {
        use crate::compression::CompressionOptions;
        use crate::deserialize::deserialize_module;

        let mut module = VbcModule::new("lz4_test".to_string());

        // Add compressible bytecode
        module.bytecode = vec![0xAA; 2048]; // Repeated pattern

        // Serialize with lz4 compression
        let compressed_bytes =
            serialize_module_compressed(&module, CompressionOptions::lz4()).unwrap();

        // Serialize without compression for comparison
        let uncompressed_bytes = serialize_module(&module).unwrap();

        // Compressed should be smaller
        assert!(
            compressed_bytes.len() < uncompressed_bytes.len(),
            "Compressed size ({}) should be less than uncompressed size ({})",
            compressed_bytes.len(),
            uncompressed_bytes.len()
        );

        // Deserialize and verify roundtrip
        let loaded = deserialize_module(&compressed_bytes).unwrap();
        assert_eq!(loaded.name, "lz4_test");
        assert_eq!(loaded.bytecode.len(), 2048);
        assert!(loaded.bytecode.iter().all(|&b| b == 0xAA));
    }

    #[cfg(feature = "compression")]
    #[test]
    fn test_compression_skipped_for_small_data() {
        use crate::compression::CompressionOptions;
        use crate::deserialize::deserialize_module;

        let mut module = VbcModule::new("small_test".to_string());

        // Add small bytecode (below compression threshold)
        module.bytecode = vec![0x00; 100]; // 100 bytes - below 512 threshold

        // Serialize with compression enabled
        let bytes = serialize_module_compressed(&module, CompressionOptions::zstd()).unwrap();

        // COMPRESSED flag should NOT be set (too small to compress)
        let flags_offset = 8;
        let flags_bits =
            u32::from_le_bytes(bytes[flags_offset..flags_offset + 4].try_into().unwrap());
        let flags = VbcFlags::from_bits_truncate(flags_bits);
        assert!(
            !flags.contains(VbcFlags::COMPRESSED),
            "COMPRESSED flag should NOT be set for small data"
        );

        // Roundtrip should still work
        let loaded = deserialize_module(&bytes).unwrap();
        assert_eq!(loaded.bytecode.len(), 100);
    }

    #[test]
    fn test_no_compression_roundtrip() {
        use crate::deserialize::deserialize_module;

        let mut module = VbcModule::new("no_compress_test".to_string());
        module.bytecode = vec![0x55; 1024];

        // Serialize without compression
        let bytes = serialize_module(&module).unwrap();

        // COMPRESSED flag should NOT be set
        let flags_offset = 8;
        let flags_bits =
            u32::from_le_bytes(bytes[flags_offset..flags_offset + 4].try_into().unwrap());
        let flags = VbcFlags::from_bits_truncate(flags_bits);
        assert!(
            !flags.contains(VbcFlags::COMPRESSED),
            "COMPRESSED flag should NOT be set"
        );

        // Roundtrip should work
        let loaded = deserialize_module(&bytes).unwrap();
        assert_eq!(loaded.bytecode.len(), 1024);
        assert!(loaded.bytecode.iter().all(|&b| b == 0x55));
    }
}
