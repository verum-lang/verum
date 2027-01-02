//! Interpreter cache publication, after linking and execution. Never use
//! this projection for an archive, a compiler input or an AOT artifact.

use super::{
    CompressionOptions, Serializer, VERSION_MAJOR, VERSION_MINOR, VbcError, VbcModule, VbcResult,
    WriteInput,
};
use crate::{
    source_signature_codec::{check_implementation_evidence, with_implementation_parts},
    types::{TypeDescriptor, TypeId},
};
use verum_ast::{decl::ImplItemKind, source_implementation::AssociatedImplementationSource};
use verum_common::{List, Set, Text};

/// Conservatively prune unreachable functions/types (T6605) and write a
/// strict `VEX1` interpreter cache image. Falls back transparently to
/// [`serialize_interpreter_cache`] whenever pruning is skipped or fails strict
/// validation.
pub fn serialize_pruned_interpreter_cache(module: &mut VbcModule) -> VbcResult<List<u8>> {
    if let Some(checked) = crate::cache_prune::checked_projection(module)
        && check_cache_input(checked.module()).is_ok()
        && let Ok(bytes) = write_cache(WriteInput::Pruned(&checked))
    {
        return Ok(bytes);
    }
    serialize_interpreter_cache(module)
}

/// Write a linked program for strict interpreter replay. Applies
/// `strip_compile_only_metadata` to the caller's disposable module. Only
/// the output omits unneeded inherent declarations. The executable uses
/// bounded typed records and is admitted by `InterpreterImage::decode_cache`
/// with both hashes and all ordinary declaration and instruction checks.
/// The caller binds this image to the build and its source dependencies.
pub fn serialize_interpreter_cache(module: &mut VbcModule) -> VbcResult<List<u8>> {
    check_cache_input(module)?;
    module.strip_compile_only_metadata();
    write_cache(WriteInput::Cache(module))
}

fn check_cache_input(module: &VbcModule) -> VbcResult<()> {
    if !module.header.is_magic_valid() {
        return Err(VbcError::InvalidMagic(module.header.magic));
    }
    if !module.header.is_version_compatible() {
        return Err(VbcError::UnsupportedVersion {
            major: module.header.version_major,
            minor: module.header.version_minor,
            supported_major: VERSION_MAJOR,
            supported_minor: VERSION_MINOR,
        });
    }
    // A failed compaction retries this writer with the unpruned input.
    // Invalid source offsets must not become a successful cache entry.
    for dep in &module.dependencies {
        if module.get_string(dep.name).is_none() {
            return Err(VbcError::invalid_string(dep.name));
        }
    }
    Ok(())
}

fn write_cache(input: WriteInput<'_>) -> VbcResult<List<u8>> {
    let mut serializer = Serializer::new(CompressionOptions::none());
    serializer.serialize(input)?;
    Ok(serializer.finish().into())
}

/// The only executable owner check on inherent rows is
/// `validate_context_target_owner`. It follows `context_method_arguments`,
/// so a witness must match a structural operation's name, a function's
/// parent ID and the method's two source offsets. Retain every candidate
/// regardless of installation, visibility, module or reachability. In
/// particular this also covers unused and bytecode-only functions. Only
/// strict admission decides whether the actual provider is valid.
pub(super) struct ProviderSources<'a> {
    methods: Set<(TypeId, &'a str, u32, u32)>,
    anonymous_bindings: bool,
}

impl<'a> ProviderSources<'a> {
    pub(super) fn new(module: &'a VbcModule) -> Self {
        let operations: Set<_> = module
            .types
            .iter()
            .filter_map(|ty| ty.structural_context_methods.as_ref())
            .flat_map(|methods| methods.iter().map(|method| method.name.as_str()))
            .collect();
        let mut methods = Set::new();
        if !operations.is_empty() {
            for function in &module.functions {
                if let Some(receiver) = function.parent_type
                    && let Some(decl) = &function.source_signature
                    && operations.contains(&decl.name.as_str())
                {
                    methods.insert((receiver, decl.name.as_str(), decl.span.start, decl.span.end));
                }
            }
        }
        Self {
            methods,
            anonymous_bindings: module.declaration_type_bindings.contains_key(&Text::new()),
        }
    }

    pub(super) fn retained<'d>(
        &self,
        descriptor: &'d TypeDescriptor,
    ) -> VbcResult<List<&'d AssociatedImplementationSource>> {
        let mut retained = List::new();
        for source in &descriptor.source_inherent_implementations {
            let declaration = source
                .declaration_ref()
                .map_err(|reason| VbcError::Serialization(reason.into_string()))?;
            // An empty binding owner must have an explicit source witness
            // (declaration_bindings_codec::validate_module).
            if (self.anonymous_bindings && source.origin_module().is_empty())
                || declaration.items.iter().any(|item| {
                    let ImplItemKind::Function(method) = &item.kind else {
                        return false;
                    };
                    self.methods.contains(&(
                        descriptor.id,
                        method.name.as_str(),
                        method.span.start,
                        method.span.end,
                    ))
                })
            {
                retained.push(source);
            } else {
                // The full descriptor has already passed count and role
                // checks. Charge each omitted immutable carrier its normal
                // envelope and replay checks, including pure-write evidence.
                with_implementation_parts(source, |_, _| ())?;
                check_implementation_evidence(source)
                    .map_err(|reason| VbcError::Serialization(reason.into_string()))?;
            }
        }
        Ok(retained)
    }
}
