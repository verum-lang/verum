//! VBC module validation.
//!
//! This module provides validation of VBC modules to ensure they are
//! well-formed before execution. Validation catches errors early and
//! provides meaningful error messages.
//!
//! # Validation Levels
//!
//! 1. **Header validation**: Magic number, version, section bounds
//! 2. **Type table validation**: No circular types, valid references
//! 3. **Function table validation**: Valid bytecode offsets, register counts
//! 4. **Bytecode validation**: Valid opcodes, register bounds, type consistency
//! 5. **Cross-reference validation**: All references resolve

use crate::bytecode::decode_instruction;
use crate::error::{VbcError, VbcResult};
use crate::format::{HEADER_SIZE, MAGIC, VERSION_MAJOR, VERSION_MINOR, VbcHeader};
use crate::instruction::{CbgrSubOpcode, Instruction, Reg, RegRange};
use crate::module::{Constant, ExternalTarget, FunctionDescriptor, VbcModule};
use crate::types::{TypeDescriptor, TypeId, TypeRef};
use std::collections::HashMap;
use verum_common::{List, Map};

/// Validation options.
#[derive(Debug, Clone, Default)]
pub struct ValidationOptions {
    /// Skip content hash verification.
    pub skip_hash_check: bool,
    /// Skip bytecode validation (faster but less safe).
    pub skip_bytecode_validation: bool,
    /// Maximum allowed type nesting depth.
    pub max_type_depth: usize,
}

impl ValidationOptions {
    /// Creates strict validation options.
    pub fn strict() -> Self {
        Self {
            skip_hash_check: false,
            skip_bytecode_validation: false,
            max_type_depth: 100,
        }
    }

    /// Creates fast validation options (skips expensive checks).
    ///
    /// Honored only by `deserialize_module_validated_with_options`
    /// (deserialize.rs) — the legacy `deserialize_module_validated`
    /// entry point ignores the options and always uses
    /// `ValidationOptions::strict()`. To actually skip hash
    /// verification, callers must invoke the `_with_options` variant.
    pub fn fast() -> Self {
        Self {
            skip_hash_check: true,
            skip_bytecode_validation: true,
            max_type_depth: 100,
        }
    }
}

/// Validates a VBC module.
pub fn validate_module(module: &VbcModule) -> VbcResult<()> {
    validate_module_with_options(module, &ValidationOptions::strict())
}

/// Validates a VBC module with custom options.
pub fn validate_module_with_options(
    module: &VbcModule,
    options: &ValidationOptions,
) -> VbcResult<()> {
    Validator::new(Input::Existing(module), options, Unit::Executable, None).validate()
}

pub(crate) fn validate_for_interpreter(
    module: &VbcModule,
    contexts: &mut crate::module::ContextIds,
) -> VbcResult<()> {
    Validator::new(Input::Existing(module), &ValidationOptions::strict(), Unit::Executable, Some(contexts)).validate()
}

/// Resolve and immediately validate one freshly relocated executable.
/// Binding supplies only the symbolic targets. The string table, callable
/// identities and the bytecode still require every existing-module check.
pub(crate) fn bind_and_validate_projection(
    module: &mut VbcModule,
    contexts: &mut crate::module::ContextIds,
) -> VbcResult<()> {
    let targets = module.bind_external_bands(|_, _, _| {});
    let options = ValidationOptions::strict();
    let mut validator =
        Validator::new(Input::Existing(module), &options, Unit::Executable, Some(contexts));
    validator.call_targets = targets;
    validator.validate()
}

/// Only the decoder can supply this immutable, identity-checked input. Consume
/// its facts before exposing a mutable module, including on archive loads.
pub(crate) fn validate_decoded_module(
    decoded: crate::deserialize::DecodedModule,
    options: &ValidationOptions,
    contexts: Option<&mut crate::module::ContextIds>,
) -> VbcResult<VbcModule> {
    let (module, targets) = decoded.into_parts();
    Validator::new(Input::Decoded(&module, targets), options, Unit::Executable, contexts).validate()?;
    Ok(module)
}

/// Reuse declaration checks only while the decoder still owns the exact
/// module. Imports still require one valid relocation record and every
/// instruction is validated, including in bodies the linker may discard.
pub(crate) fn validate_archive_member(decoded: crate::deserialize::DecodedModule) -> VbcResult<VbcModule> {
    let (module, targets) = decoded.into_parts();
    Validator::new(Input::Decoded(&module, targets), &ValidationOptions::strict(), Unit::ArchiveMember, None).validate()?;
    Ok(module)
}

enum Input<'a> {
    Existing(&'a VbcModule),
    Decoded(&'a VbcModule, Map<u32, ExternalTarget>),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Unit {
    Executable,
    ArchiveMember,
}

/// A symbolic operand is executable only when its carried name has one exact
/// declaration and the loader selected that same slot. The loader's cache is
/// derived state; it cannot establish a declaration on its own.
fn verified_call_targets(
    module: &VbcModule,
    unit: Unit,
    mut targets: Map<u32, ExternalTarget>,
) -> Map<u32, ExternalTarget> {
    if unit == Unit::Executable && module.resolved_band_map.is_empty() { return Map::new(); }
    for (&reference, target) in targets.iter_mut() {
        let resolved = module.resolve_band_id(reference);
        match *target {
            ExternalTarget::Defined(slot) if resolved == Some(crate::FunctionId(slot)) => {}
            ExternalTarget::Imported if unit == Unit::ArchiveMember && resolved.is_none() => {}
            _ => *target = ExternalTarget::Invalid,
        }
    }
    targets
}

/// VBC module validator.
struct Validator<'a> {
    contexts: Option<&'a mut crate::module::ContextIds>,
    unit: Unit,
    needs_declaration_checks: bool,
    call_targets: Map<u32, ExternalTarget>,
    module: &'a VbcModule,
    options: &'a ValidationOptions,
    errors: Vec<VbcError>,
}

/// Render a location only if an operand fails validation.
struct InstructionSite {
    function: u32,
    offset: usize,
}

impl std::fmt::Display for InstructionSite {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "fn#{}@0x{:x}", self.function, self.offset)
    }
}

#[derive(Clone, Copy)]
struct WitnessScope<'a> {
    parameters: &'a [crate::types::TypeParamDescriptor],
    member_slots: &'a [u16],
    local_binders: u32,
}

impl<'a> WitnessScope<'a> {
    fn declared(parameters: &'a [crate::types::TypeParamDescriptor]) -> Self {
        Self { parameters, member_slots: &[], local_binders: 0 }
    }

    fn admits(self, id: crate::types::TypeParamId) -> bool {
        let Some(index) = u32::from(id.0).checked_sub(self.local_binders) else {
            return true;
        };
        self.parameters.iter().any(|param| u32::from(param.id.0) == index)
            || self.member_slots.contains(&(index as u16))
    }
}

/// Validate the scalar register window at admission, including the source
/// operands of an in-place operation. Return the first invalid operand in
/// wire order. This runs once per image, never in the dispatch loop.
#[inline]
fn scalar_operand_error(
    instruction: &Instruction,
    limit: u16,
    offset: usize,
    context: impl std::fmt::Display,
) -> Option<VbcError> {
    use Instruction::*;
    let reg = match *instruction {
        LoadI { dst, .. }
        | LoadF { dst, .. }
        | LoadSmallI { dst, .. }
        | LoadTrue { dst }
        | LoadFalse { dst }
        | LoadUnit { dst }
        | LoadNil { dst }
        | CtxGet { dst, .. }
        | CtxProvide { value: dst, .. }
        | PushContext { handler: dst, .. } => (dst.0 >= limit).then_some(dst),
        Mov { dst, src }
        | CvtIF { dst, src }
        | CvtFI { dst, src, .. }
        | CvtIC { dst, src }
        | CvtCI { dst, src }
        | CvtBI { dst, src }
        | CvtToI { dst, src }
        | CvtToF { dst, src }
        | UnaryI { dst, src, .. }
        | UnaryF { dst, src, .. }
        | Not { dst, src } => [dst, src].into_iter().find(|r| r.0 >= limit),
        BinaryI { dst, a, b, .. }
        | BinaryF { dst, a, b, .. }
        | BinaryG { dst, a, b, .. }
        | Bitwise { dst, a, b, .. }
        | CmpI { dst, a, b, .. }
        | CmpF { dst, a, b, .. }
        | CmpG { dst, a, b, .. }
        | CmpU { dst, a, b, .. } => [dst, a, b].into_iter().find(|r| r.0 >= limit),
        ArithExtended { sub_op, ref operands }
            if sub_op == crate::instruction::ArithSubOpcode::ZextI.to_byte() =>
        {
            match crate::encoding::decode_integer_extension(operands) {
                Ok((dst, src, _, _)) => [dst, src].into_iter().find(|r| r.0 >= limit),
                Err(error) => return Some(VbcError::InvalidInstructionEncoding {
                    offset,
                    reason: format!("invalid ZextI at {context}: {error}"),
                }),
            }
        }
        _ => None,
    }?;
    Some(VbcError::RegisterOutOfBounds {
        reg: reg.0,
        max: limit,
        context: context.to_string(),
    })
}

impl<'a> Validator<'a> {
    /// Creates a new validator.
    fn new(input: Input<'a>, options: &'a ValidationOptions, unit: Unit,
           contexts: Option<&'a mut crate::module::ContextIds>) -> Self {
        let (module, needs_declaration_checks, call_targets) = match input {
            Input::Existing(module) => (module, true, Map::new()),
            Input::Decoded(module, targets) => (module, false, targets),
        };
        Self {
            contexts,
            module,
            needs_declaration_checks,
            options,
            unit,
            call_targets,
            errors: Vec::new(),
        }
    }

    /// Runs all validation checks.
    fn validate(mut self) -> VbcResult<()> {
        // 1. Header validation
        self.validate_header()?;
        // Only an assembled module can request a retired feature level.
        // Current wire images have already passed the exact format gate.
        if self.module.header.version_minor < crate::format::SHARED_RECEIVER_MAPPERS_VERSION {
            crate::source_signature_codec::check_declaration_versions(self.module)?;
        }

        // 2. Only the decoder owns a proof of contiguous string offsets.
        // Its parser checked each exact start and the final extent, and no
        // mutable access escaped. Always recheck existing modules. Operand
        // references and both fingerprints retain their independent checks.
        if self.needs_declaration_checks {
            self.validate_string_table();
        }

        // Initialize verified external call targets BEFORE validating type
        // descriptors so `drop_fn`, `clone_fn`, and protocol method slots are
        // checked against the same declared binding authority (T2405).
        let targets = if self.needs_declaration_checks
            && self.call_targets.is_empty()
            && !self.module.external_function_names.is_empty()
        {
            self.module.external_declaration_targets()
        } else {
            std::mem::take(&mut self.call_targets)
        };
        if self.unit == Unit::Executable {
            // Even unused imports can acquire a wrapper during dispatch setup.
            // Check the original declaration verdict before unbound imports
            // become invalid *call operands* in an executable.
            for (id, _) in &self.module.external_function_names {
                if !matches!(targets.get(&id.0), Some(ExternalTarget::Defined(_) | ExternalTarget::Imported)) {
                    self.errors.push(VbcError::InvalidFunctionId(id.0));
                }
            }
            // A mutable caller can add map keys with no declaration at all.
            // In particular a local slot is checked as a direct call, but
            // dispatch consults this map before reading that slot.
            if self.needs_declaration_checks
                && let Some(&key) = self.module.resolved_band_map.keys()
                    .filter(|key| !targets.contains_key(*key))
                    .min()
            {
                self.errors.push(VbcError::InvalidFunctionId(key));
            }
        }
        self.call_targets = verified_call_targets(self.module, self.unit, targets);

        // 3. Type table validation
        self.validate_types();

        // 4. Function table validation
        self.validate_functions();

        // 5. Constant pool validation
        self.validate_constants();

        // 6. Cross-reference validation
        self.validate_cross_references();

        // 7. Per-instruction bytecode validation (red-team Round 1 §3.1).
        //  Walks every function's bytecode, decodes each instruction,
        //  and validates cross-references (FunctionId in range,
        //  register references within the function's register count,
        //  branch targets land on instruction boundaries inside the
        //  function, constant IDs in range). This is the load-time
        //  defense against hand-crafted bytecode that violates
        //  type-table invariants — without it the interpreter trusts
        //  the bytecode stream and only catches violations when
        //  execution happens to reach the malformed instruction.
        if !self.options.skip_bytecode_validation {
            self.validate_bytecode();
        }

        // 8. Verified typed execution facts (`VBTF v1`, T6604): fail closed on
        // any digest, arity, or function-identity drift before admission.
        if !self.module.typed_facts.is_empty() {
            if let Err(err) = self.module.typed_facts.verify_against(self.module) {
                self.errors.push(VbcError::Deserialization(err.to_string()));
            }
        }

        // Return errors
        if self.errors.is_empty() {
            Ok(())
        } else if self.errors.len() == 1 {
            Err(self.errors.pop().unwrap())
        } else {
            Err(VbcError::MultipleErrors(std::mem::take(&mut self.errors)))
        }
    }

    /// Validates the header.
    fn validate_header(&mut self) -> VbcResult<()> {
        let header = &self.module.header;

        // Magic number
        if header.magic != MAGIC {
            return Err(VbcError::InvalidMagic(header.magic));
        }

        // Byte readers require the exact current layout. An assembled module
        // has no serialized tables and can still request instruction floors.
        if header.version_major != VERSION_MAJOR || header.version_minor > VERSION_MINOR {
            return Err(VbcError::UnsupportedVersion {
                major: header.version_major,
                minor: header.version_minor,
                supported_major: VERSION_MAJOR,
                supported_minor: VERSION_MINOR,
            });
        }

        // Counts match actual content
        if header.type_table_count as usize != self.module.types.len() {
            self.errors.push(VbcError::InvalidHeader {
                field: "type_table_count",
                offset: 0x14,
            });
        }

        if header.function_table_count as usize != self.module.functions.len() {
            self.errors.push(VbcError::InvalidHeader {
                field: "function_table_count",
                offset: 0x1C,
            });
        }

        if header.constant_pool_count as usize != self.module.constants.len() {
            self.errors.push(VbcError::InvalidHeader {
                field: "constant_pool_count",
                offset: 0x24,
            });
        }

        Ok(())
    }

    /// Validates the string table.
    fn validate_string_table(&mut self) {
        if let Err(message) = self.module.strings.validate_identity() {
            self.errors.push(VbcError::Deserialization(message.into_string()));
        }
        // Check for empty module name
        if self.module.name.is_empty() {
            // Not an error, but could be a warning
        }
    }

    /// Validates all type descriptors.
    fn validate_types(&mut self) {
        for (idx, type_desc) in self.module.types.iter().enumerate() {
            self.validate_type_descriptor(type_desc, idx);
        }
    }

    /// Validates a single type descriptor.
    fn validate_type_descriptor(&mut self, desc: &TypeDescriptor, _index: usize) {
        // The decoder checked this exact descriptor and its string table.
        // Module-wide references below still require independent validation.
        if self.needs_declaration_checks
            && let Err(reason) = crate::source_declaration_integrity::validate_type_descriptor(desc, &self.module.strings)
        {
            self.errors.push(VbcError::Deserialization(reason.to_string()));
        }
        // Validate name reference
        if self.module.get_string(desc.name).is_none() && desc.name.0 != 0 {
            self.errors.push(VbcError::InvalidStringId(desc.name.0));
        }

        let scope = Some(WitnessScope::declared(&desc.type_params));
        if let Some(target) = &desc.alias_target {
            self.validate_scoped_type_ref(target, 0, false, scope);
        }
        // Validate field types
        for field in &desc.fields {
            // The integrity check above establishes the exact declaration,
            // prefix and universe-valued owner for any record projection.
            self.validate_scoped_type_ref(&field.type_ref, 0, true, scope);
            if let Some(declaration) = &field.declaration_type {
                self.validate_scoped_type_ref(declaration, 0, true, scope);
            }
        }

        self.validate_variants(desc);

        // The implementation owns these binders independently of the nominal
        // receiver. Its argument count belongs to the declared protocol.
        if !desc.blanket_implementations.is_empty()
            && self.module.header.version_minor < crate::format::OPEN_PROTOCOL_IMPLEMENTATIONS_VERSION
        {
            self.errors.push(VbcError::Deserialization("open implementations require VBC 2.80".into()));
        }
        for row in desc.protocols.iter().chain(&desc.blanket_implementations) {
            let Some(application) = &row.application else { continue };
            if row.source_implementation.is_none() {
                let reason = if crate::types::protocol_uses_associated_families(
                    row.protocol,
                    |id| self.module.get_type(id),
                ) {
                    "associated family implementation lacks its declaration-owned source telescope"
                } else {
                    "implementation lacks its declaration-owned source telescope"
                };
                self.errors.push(VbcError::Deserialization(reason.into()));
            }
            if self.module.get_type(TypeId(row.protocol.0))
                .is_none_or(|protocol| protocol.kind != crate::types::TypeKind::Protocol
                    || protocol.type_params.len() != application.arguments.len())
            {
                self.errors.push(VbcError::Deserialization("applied implementation lacks its declared protocol arguments".into()));
            }
            for argument in &application.arguments { self.validate_type_ref(argument, 0); }
        }
        // Validate lifetime hooks and protocol vtable slots against concrete
        // functions or verified external symbol bindings (T2405).
        if let Some(id) = desc.drop_fn {
            self.validate_type_function_slot(id);
        }
        if let Some(id) = desc.clone_fn {
            self.validate_type_function_slot(id);
        }
        for row in desc.protocols.iter().chain(&desc.blanket_implementations) {
            for &id in &row.methods {
                self.validate_type_function_slot(id);
            }
        }
        // Validate size/alignment
        if desc.alignment > 0 && !desc.alignment.is_power_of_two() {
            self.errors.push(VbcError::InvalidHeader {
                field: "alignment",
                offset: 0,
            });
        }
    }

    fn validate_type_function_slot(&mut self, id: u32) {
        if id == u32::MAX {
            return;
        }
        if (id as usize) < self.module.functions.len() {
            return;
        }
        if matches!(
            self.call_targets.get(&id),
            Some(ExternalTarget::Defined(_)) | Some(ExternalTarget::Imported)
        ) {
            return;
        }
        self.errors.push(VbcError::InvalidFunctionId(id));
    }

    fn validate_variants(&mut self, desc: &TypeDescriptor) {
        use crate::types::{TypeKind, TypeParamId};
        use verum_ast::decl::{ProtocolItemKind, TypeDeclBody};

        let protocol = desc.source_declaration.as_ref().and_then(|source| match &source.body {
            TypeDeclBody::Protocol(body) => Some((body, source.generics.len())),
            _ => None,
        });
        let mut methods = protocol.into_iter().flat_map(|(body, _)| {
            body.items.iter().filter_map(|item| match &item.kind {
                ProtocolItemKind::Function { decl, .. } => Some(decl),
                _ => None,
            })
        });
        let owner_slots = protocol.and_then(|(_, arity)| {
            let mut slots: HashMap<_, _> = desc.type_params.iter().map(|parameter| {
                Some((self.module.get_string(parameter.name)?.to_owned(), parameter.id.0))
            }).collect::<Option<_>>()?;
            slots.entry("Self".into()).or_insert(TypeParamId::protocol_self(arity)?.0);
            Some(slots)
        });
        let owner_scope = WitnessScope::declared(&desc.type_params);
        for variant in &desc.variants {
            let method = methods.next();
            if let Some(payload) = &variant.payload {
                if let Some(method) = method {
                    let Some(owner_slots) = &owner_slots else {
                        self.errors.push(VbcError::Deserialization("invalid protocol member binder".into()));
                        continue;
                    };
                    if owner_slots.len().saturating_add(method.generics.len()) >= usize::from(u16::MAX) {
                        self.errors.push(VbcError::Deserialization("protocol member exceeds witness index space".into()));
                        continue;
                    }
                    let (mut visible, shadow) = TypeParamId::extend_function_scope(method, owner_slots.clone());
                    visible.extend(shadow);
                    let slots: smallvec::SmallVec<[u16; 8]> = visible.into_values().collect();
                    let scope = WitnessScope { member_slots: &slots, ..WitnessScope::declared(&[]) };
                    self.validate_scoped_type_ref(payload, 0, false, Some(scope));
                } else if desc.kind == TypeKind::Protocol && desc.source_declaration.is_none() {
                    // Legacy method catalogues do not carry the method's lexical declaration.
                    self.validate_type_ref(payload, 0);
                } else {
                    self.validate_scoped_type_ref(payload, 0, false, Some(owner_scope));
                }
            }
            for field in &variant.fields {
                self.validate_scoped_type_ref(&field.type_ref, 0, false, Some(owner_scope));
                if let Some(declaration) = &field.declaration_type {
                    self.validate_scoped_type_ref(declaration, 0, false, Some(owner_scope));
                }
            }
        }
    }

    /// Validates a type reference (with depth check for circularity).
    fn validate_type_ref(&mut self, type_ref: &TypeRef, depth: usize) {
        self.validate_type_ref_in_record(type_ref, depth, false);
    }

    fn validate_type_ref_in_record(&mut self, type_ref: &TypeRef, depth: usize, record_field: bool) {
        self.validate_scoped_type_ref(type_ref, depth, record_field, None);
    }

    fn validate_function_operand(&mut self, ty: &TypeRef, function: &FunctionDescriptor) {
        let scope = WitnessScope::declared(&function.type_params);
        self.validate_scoped_type_ref(ty, 0, false, Some(scope));
    }

    fn validate_call_witnesses(&mut self, args: &[TypeRef], function: &FunctionDescriptor) {
        for arg in args {
            self.validate_function_operand(arg, function);
        }
    }

    fn validate_scoped_type_ref(
        &mut self,
        type_ref: &TypeRef,
        depth: usize,
        record_field: bool,
        scope: Option<WitnessScope<'_>>,
    ) {
        if depth > self.options.max_type_depth {
            self.errors.push(VbcError::CircularType(TypeId(0)));
            return;
        }

        match type_ref {
            TypeRef::Concrete(id) => {
                if !id.is_builtin() && !id.is_semantic_type() && self.module.get_type(*id).is_none()
                {
                    self.errors.push(VbcError::InvalidTypeId(id.0));
                }
            }
            TypeRef::Generic(id) => {
                if scope.is_some_and(|scope| !scope.admits(*id)) {
                    self.errors
                        .push(VbcError::InvalidTypeParamId(u32::from(id.0)));
                }
            }
            TypeRef::RecordFieldProjection { owner, .. } => {
                if !record_field {
                    self.errors.push(VbcError::Deserialization(
                        "record field projection requires its declaration telescope or an actual receiver witness".into()));
                }
                if self.module.get_type(*owner).is_none() {
                    self.errors.push(VbcError::InvalidTypeId(owner.0));
                }
            }
            TypeRef::Instantiated { base, args } => {
                if !base.is_builtin()
                    && !base.is_semantic_type()
                    && self.module.get_type(*base).is_none()
                {
                    self.errors.push(VbcError::InvalidTypeId(base.0));
                }
                for arg in args {
                    self.validate_scoped_type_ref(arg, depth + 1, record_field, scope);
                }
            }
            TypeRef::Function {
                params,
                return_type,
                ..
            } => {
                for param in params {
                    self.validate_scoped_type_ref(param, depth + 1, record_field, scope);
                }
                self.validate_scoped_type_ref(return_type, depth + 1, record_field, scope);
            }
            TypeRef::Reference { inner, .. } => {
                self.validate_scoped_type_ref(inner, depth + 1, record_field, scope);
            }
            TypeRef::Tuple(elems) => {
                for elem in elems {
                    self.validate_scoped_type_ref(elem, depth + 1, record_field, scope);
                }
            }
            TypeRef::Array { element, .. } => {
                self.validate_scoped_type_ref(element, depth + 1, record_field, scope);
            }
            TypeRef::Slice(inner) => {
                self.validate_scoped_type_ref(inner, depth + 1, record_field, scope);
            }
            TypeRef::AssociatedProjection {
                base,
                qualifier,
                args,
                assoc,
            } => {
                self.validate_scoped_type_ref(base, depth + 1, record_field, scope);
                if assoc.is_empty() || args.len() > crate::types::MAX_TYPE_APPLICATION_ARGUMENTS {
                    self.errors.push(VbcError::Deserialization(
                        "invalid associated projection application".into(),
                    ));
                }
                for argument in args {
                    self.validate_scoped_type_ref(argument, depth + 1, record_field, scope);
                }
                if let Some(application) = qualifier {
                    self.validate_scoped_type_ref(
                        &TypeRef::Concrete(TypeId(application.protocol.0)),
                        depth + 1,
                        record_field,
                        scope,
                    );
                    if application.args.len() > crate::types::MAX_TYPE_APPLICATION_ARGUMENTS {
                        self.errors.push(VbcError::Deserialization(
                            "protocol application exceeds argument budget".into(),
                        ));
                    }
                    for argument in &application.args {
                        self.validate_scoped_type_ref(argument, depth + 1, record_field, scope);
                    }
                }
            }
            TypeRef::Dynamic(object) => {
                if let Err(message) = crate::dynamic_protocol::validate(object, &|id| self.module.get_type(id)) {
                    self.errors.push(VbcError::Deserialization(message.into_string()));
                }
                let scope = scope.unwrap_or(WitnessScope::declared(&[]));
                let Some(local_binders) = scope.local_binders.checked_add(1) else {
                    self.errors.push(VbcError::Deserialization("dynamic subject scope overflow".into()));
                    return;
                };
                let scope = Some(WitnessScope {local_binders, ..scope});
                for ty in object.types() {
                    self.validate_scoped_type_ref(ty, depth + 1, record_field, scope);
                }
            }
            TypeRef::ConstSequence(values) => {
                if let Err(error) = values.validate() { self.errors.push(error); }
            }
            TypeRef::ConstValue(_) => {
                // Const-generic VALUE — nothing to validate (no ids).
            }
            TypeRef::Rank2Function {
                type_param_count,
                params,
                return_type,
                ..
            } => {
                let scope = scope.map(|scope| WitnessScope {
                    local_binders: scope
                        .local_binders
                        .saturating_add(u32::from(*type_param_count)),
                    ..scope
                });
                for param in params {
                    self.validate_scoped_type_ref(param, depth + 1, record_field, scope);
                }
                self.validate_scoped_type_ref(return_type, depth + 1, record_field, scope);
            }
        }
    }

    /// Validates all function descriptors.
    fn validate_functions(&mut self) {
        if self.needs_declaration_checks
            && let Err(message) = crate::callable_identity::validate_module(self.module)
        {
            self.errors.push(VbcError::Deserialization(message.into_string()));
        }
        for (idx, func_desc) in self.module.functions.iter().enumerate() {
            self.validate_function_descriptor(func_desc, idx);
        }
    }

    /// Validates a single function descriptor.
    fn validate_function_descriptor(&mut self, desc: &FunctionDescriptor, _index: usize) {
        let intrinsic = desc.intrinsic_name.and_then(|id| self.module.get_string(id));
        let operation = intrinsic.and_then(crate::intrinsics::lookup_intrinsic);
        if let Some(info) = &operation
            && let Some(message) = info.intrinsic.opcode_declaration_error(self.module, desc)
        {
            let owner = self.module.get_string(desc.name).unwrap_or("<unnamed>");
            let carrier = self.module.display_type_ref(&desc.return_type);
            self.errors.push(VbcError::Deserialization(format!("{owner}: {message} (VBC result {carrier})")));
        }
        if let Err(message) = crate::format::check_gpu_only_version(
            self.module.header.version_minor,
            desc.is_gpu_only,
        ) {
            self.errors.push(VbcError::Deserialization(message.into_string()));
        }
        if desc.invocation_type_params != 0 && self.module.header.version_minor < crate::format::RANKED_CLOSURE_VERSION {
            self.errors.push(VbcError::Deserialization("locally quantified closure requires VBC minor 128".into()));
        }
        if desc.closure_capture_count.is_some() && self.module.header.version_minor < 61 {
            self.errors.push(VbcError::Deserialization("closure environment convention requires VBC minor 61".into()));
        }
        if desc.owned_value_parameters && self.module.header.version_minor < 60 {
            self.errors.push(VbcError::Deserialization("owned parameter convention requires VBC minor 60".into()));
        }
        if let Err(message) = crate::parameter_convention::validate_body(desc) {
            self.errors.push(VbcError::Deserialization(message.into_string()));
        }
        // Validate name reference
        if self.module.get_string(desc.name).is_none() && desc.name.0 != 0 {
            self.errors.push(VbcError::InvalidStringId(desc.name.0));
        }

        // Validate parent type reference. Built-in primitives (<16) and
        // well-known semantic types (LIST/MAP/MAYBE/RESULT/etc., 512-1023)
        // have implicit interpreter-known layouts and are not required
        // to live in the per-module TypeDescriptor table — only user-
        // defined types must be in the table.
        if let Some(parent) = desc.parent_type
            && !parent.is_builtin()
            && !parent.is_semantic_type()
            && self.module.get_type(parent).is_none()
        {
            self.errors.push(VbcError::InvalidTypeId(parent.0));
        }

        // Validate bytecode bounds
        if desc.bytecode_offset.checked_add(desc.bytecode_length)
            .is_none_or(|end| end as usize > self.module.bytecode.len())
        {
            self.errors.push(VbcError::InvalidBytecodeOffset {
                func: desc.id,
                offset: desc.bytecode_offset,
                size: self.module.bytecode.len() as u32,
            });
        }

        // All declaration-owned types share the same function scope, including
        // semantic signatures, yielded values, generic defaults and bounds.
        let scope = WitnessScope::declared(&desc.type_params);
        let errors_before_types = self.errors.len();
        for ty in desc.type_references() {
            self.validate_scoped_type_ref(ty, 0, false, Some(scope));
        }

        // Compare only after bounding both type trees. Runtime forwards with
        // explicit borrows require matching source, semantic and ABI evidence.
        if self.errors.len() == errors_before_types
            && !desc.has_source_body && intrinsic.is_some() && operation.is_none()
            && let Some(source) = &desc.source_signature
        {
            for (index, param) in source.params.iter().enumerate() {
                let Some((tier, mutability)) = crate::intrinsics::runtime_forward_borrow(param) else {
                    continue;
                };
                let abi = desc.params.get(index).map(|p| &p.type_ref);
                let semantic = desc.semantic_parameter_types()
                    .and_then(|params| params.get(index)).and_then(Option::as_ref);
                if abi != semantic || !matches!(abi, Some(TypeRef::Reference {
                    tier: actual_tier, mutability: actual_mutability, ..
                }) if *actual_tier == tier && *actual_mutability == mutability)
                {
                    let owner = self.module.get_string(desc.name).unwrap_or("<unnamed>");
                    self.errors.push(VbcError::Deserialization(format!(
                        "{owner}: runtime forward parameter {} disagrees with its declared borrow",
                        index + 1
                    )));
                }
            }
        }

        // Validate register count is reasonable (max ~16K for good performance)
        if desc.register_count > 16384 {
            // This is a warning, not an error - large register counts are valid
            // but may indicate a code generation issue
        }
    }

    /// Validates all constants.
    fn validate_constants(&mut self) {
        for constant in &self.module.constants {
            self.validate_constant(constant);
        }
    }

    /// Validates a single constant.
    fn validate_constant(&mut self, constant: &Constant) {
        match constant {
            Constant::String(id) if self.module.get_string(*id).is_none() => {
                self.errors.push(VbcError::InvalidStringId(id.0));
            }
            Constant::Type(type_ref) => {
                self.validate_type_ref(type_ref, 0);
            }
            Constant::Function(id) if self.module.get_function(*id).is_none() => {
                self.errors.push(VbcError::InvalidFunctionId(id.0));
            }
            Constant::Array(items) => {
                for item in items {
                    if self.module.get_constant(*item).is_none() {
                        self.errors.push(VbcError::InvalidConstId(item.0));
                    }
                }
            }
            _ => {}
        }
    }

    /// Validates per-function bytecode by decoding each instruction in the
    /// function's bytecode region and verifying its cross-references.
    ///
    /// This is the load-time defense against hand-crafted bytecode that
    /// the type-checker / codegen pipeline would never produce. Catches:
    ///
    ///  * Out-of-range `FunctionId` in `Call` / `TailCall` / `CallG`
    ///    fail before any code runs.
    ///  * Out-of-range register references — would write past the
    ///  function's register file, corrupting an adjacent frame.
    ///  * Branch offsets that fall outside the function's bytecode
    ///  region or land mid-instruction — would let crafted bytecode
    ///  decode arbitrary opcodes from the operand stream of a
    ///  legitimate instruction.
    ///  * Out-of-range `ConstId` / `StringId` — would return None /
    ///  bogus interned strings at execution time.
    ///
    /// Performance: walks bytecode linearly once, so cost is O(N) in
    /// total instruction count. Skip via
    /// `ValidationOptions::skip_bytecode_validation = true` for
    /// trusted-source loads (e.g. self-emitted bytecode in the same
    /// process).
    fn validate_bytecode(&mut self) {
        if self.unit == Unit::ArchiveMember {
            // Validate even unused imports in wire order for deterministic diagnostics.
            for (id, _) in &self.module.external_function_names {
                if matches!(self.call_targets.get(&id.0), None | Some(ExternalTarget::Invalid)) {
                    self.errors.push(VbcError::InvalidFunctionId(id.0));
                }
            }
        }
        // Snapshot the cross-reference table sizes so the per-function
        // walk doesn't need to repeatedly index `self.module`.
        let function_count = self.module.functions.len() as u32;
        let constant_count = self.module.constants.len() as u32;
        // `StringId` is a byte offset into the serialised string table,
        // not a sequential index — `intern()` returns
        // `StringId(next_offset)` and `next_offset += 4 + s.len()`.
        // The valid bound is therefore the byte-offset cap
        // (`serialized_size()`), not the unique-string count
        // (`strings.len()`).  Pre-fix the validator compared every
        // bytecode `StringId` to `len()` and rejected anything past a
        // few bytes of strings, which fired the moment any module
        // emitted a Panic / CallM / Assert with a non-trivial
        // message-string offset.
        let string_count = self.module.strings.serialized_size();
        // Reuse capacity within one module, growing only for decoded entries.
        // Never reserve memory from an unvalidated function length.
        let mut instr_starts = List::new();
        let mut pending_jumps = List::new();
        let mut handler_edges = verum_common::Set::new();
        let mut dispositions = verum_common::Set::new();
        let mut cleanup_prefixes = verum_common::List::new();
        let mut handler_targets = verum_common::Set::new();
        for func_desc in &self.module.functions {
            let before = self.errors.len();
            instr_starts.clear();
            pending_jumps.clear();
            handler_edges.clear();
            dispositions.clear();
            cleanup_prefixes.clear();
            self.validate_function_bytecode(
                func_desc,
                function_count,
                constant_count,
                string_count,
                &mut instr_starts,
                &mut pending_jumps,
                &mut handler_edges,
                &mut dispositions,
                &mut cleanup_prefixes,
                &mut handler_targets,
            );
            // The wire body is always checked first. Compiler modules may
            // also have a structured projection used by both backends.
            if self.errors.len() == before && let Some(body) = &func_desc.instructions {
                for (index, op) in body.iter().enumerate() {
                    if let Some(error) = scalar_operand_error(
                        op, func_desc.register_count, index,
                        format_args!("fn#{} instruction #{index}", func_desc.id.0),
                    ) {
                        self.errors.push(error);
                    }
                    if let Some(ids) = &mut self.contexts {
                        ids.observe(op);
                    }
                }
            }
        }
    }

    /// Walks one function's bytecode, decoding each instruction and
    /// validating its cross-references.
    fn validate_function_bytecode(
        &mut self,
        func: &FunctionDescriptor,
        function_count: u32,
        constant_count: u32,
        string_count: u32,
        instr_starts: &mut List<u32>,
        pending_jumps: &mut List<(u32, u32)>,
        handler_edges: &mut verum_common::Set<(u32, u32)>,
        dispositions: &mut verum_common::Set<u32>,
        cleanup_prefixes: &mut verum_common::List<(u32, u32)>,
        handler_targets: &mut verum_common::Set<u32>,
    ) {
        let func_start = func.bytecode_offset as usize;

        // The function-table validator (`validate_function_descriptor`)
        // already caught out-of-bounds `bytecode_offset + length`; skip
        // the walk for invalid descriptors so we don't double-report.
        let Some(func_end_u32) = func.bytecode_offset.checked_add(func.bytecode_length) else {
            return;
        };
        let func_end = func_end_u32 as usize;
        if func_end > self.module.bytecode.len() {
            return;
        }

        let max_reg = func.register_count;
        enum CleanupPrefix {
            Locals(u32),
            Nursery { start: u32, handle: crate::instruction::Reg, success: crate::instruction::Reg, exited: bool },
        }
        let mut cleanup_prefix = None;
        let mut falls_through = true;

        let mut offset = func_start;
        let mut bound_call = None;
        while offset < func_end {
            let instr_start = offset;
            // Decoding advances in byte order, so the legal starts are already
            // sorted. A receiver prefix and the call it annotates share one entry.
            let has_receiver = bound_call.take() == Some(offset);
            if !has_receiver {
                instr_starts.push(instr_start as u32);
            }

            // Decode this instruction. Decoder failures surface as a
            // typed error; we log and stop walking this function (the
            // remaining bytes are unparseable as instructions).
            let instr = match decode_instruction(&self.module.bytecode, &mut offset) {
                Ok(instr) => instr,
                Err(err) => {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start,
                        reason: err.to_string(),
                    });
                    return;
                }
            };

            // The decoder must not advance past the function's
            // bytecode region. If it did, the function descriptor's
            // `bytecode_length` is too small for the decoded
            // instruction stream — flag and stop.
            if offset > func_end {
                self.errors.push(VbcError::InvalidInstructionEncoding {
                    offset: instr_start,
                    reason: format!(
                        "decoded instruction extends past function end \
                         (instr_start={}, decoded_end={}, func_end={})",
                        instr_start, offset, func_end
                    ),
                });
                return;
            }

            if let Some(ids) = &mut self.contexts
                && func.instructions.is_none()
            {
                ids.observe(&instr);
            }

            if let Instruction::CallM { method_id, .. } = &instr
                && !has_receiver
                && self.module.get_string(crate::types::StringId(*method_id))
                    .is_some_and(|s| s.starts_with(crate::receiver_methods::STATIC_PROTOCOL_PREFIX))
            {
                self.errors.push(VbcError::InvalidInstructionEncoding { offset: instr_start,
                    reason: "static protocol call requires its declared receiver".into() });
            }
            if let Instruction::BindMethodReceiver { type_ref } | Instruction::BindProtocolReceiver { receiver: type_ref, .. } = &instr {
                if let Instruction::BindProtocolReceiver { application, .. } = &instr {
                    self.validate_call_witnesses(std::slice::from_ref(type_ref), func);
                    self.validate_call_witnesses(std::slice::from_ref(application), func);
                    let declared = match application {
                        TypeRef::Instantiated { base, args } if !args.is_empty() => {
                            self.module.header.version_minor >= crate::format::PROTOCOL_IMPLEMENTATION_ARGUMENT_VERSION
                                && self.module.get_type(*base).is_some_and(|ty| ty.kind == crate::types::TypeKind::Protocol
                                    && ty.type_params.len() == args.len())
                        }
                        TypeRef::Concrete(protocol) => {
                            self.module.header.version_minor >= crate::format::OPEN_PROTOCOL_IMPLEMENTATIONS_VERSION
                                && self.module.get_type(*protocol).is_some_and(|ty| ty.kind == crate::types::TypeKind::Protocol
                                    && ty.type_params.is_empty())
                        }
                        _ => false,
                    };
                    if !declared {
                        self.errors.push(VbcError::InvalidInstructionEncoding { offset: instr_start,
                            reason: "applied receiver requires a complete declared protocol".into() });
                    }
                } else {
                    self.validate_type_ref(type_ref, 0);
                }
                if offset >= func_end || self.module.bytecode.get(offset) != Some(&crate::instruction::Opcode::CallM.to_byte()) {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start,
                        reason: "receiver declaration must immediately precede a method call".into(),
                    });
                } else {
                    bound_call = Some(offset);
                }
            }
            if let Instruction::TryBegin { handler_offset } = &instr {
                handler_edges.insert((instr_start as u32, (offset as i64 + i64::from(*handler_offset)) as u32));
            }
            // The exceptional fall-through is a single straight line. The
            // status register and nursery owner remain reserved for the join.
            let continues_cleanup = match &instr {
                Instruction::DropTyped { src, .. } => {
                    if !falls_through {
                        cleanup_prefix = Some(CleanupPrefix::Locals(instr_start as u32));
                    } else if let Some(CleanupPrefix::Nursery { handle, success, exited, .. }) = &cleanup_prefix
                        && (*exited || src == handle || src == success)
                    {
                        cleanup_prefix = None;
                    }
                    true
                }
                Instruction::NurseryAwaitAll { nursery, success } if !falls_through && nursery != success => {
                    cleanup_prefix = Some(CleanupPrefix::Nursery {
                        start: instr_start as u32, handle: *nursery, success: *success, exited: false,
                    });
                    true
                }
                Instruction::NurseryExit { nursery } => match &mut cleanup_prefix {
                    Some(CleanupPrefix::Nursery { handle, exited, .. }) if handle == nursery && !*exited => {
                        *exited = true;
                        true
                    }
                    _ => false,
                },
                _ => false,
            };
            if !continues_cleanup {
                let cleanup = match cleanup_prefix.take() {
                    Some(CleanupPrefix::Locals(start)) => Some((start, crate::format::TYPED_UNWIND_CLEANUP_VERSION)),
                    Some(CleanupPrefix::Nursery { start, exited: true, .. }) =>
                        Some((start, crate::format::NURSERY_UNWIND_CLEANUP_VERSION)),
                    _ => None,
                };
                if matches!(instr, Instruction::RethrowException) && let Some((start, required)) = cleanup {
                    if self.module.header.version_minor < required {
                        let kind = if required == crate::format::TYPED_UNWIND_CLEANUP_VERSION { "typed" } else { "nursery" };
                        self.errors.push(VbcError::InvalidInstructionEncoding {
                            offset: start as usize,
                            reason: format!("{kind} unwind cleanup requires VBC minor {required} or newer").into(),
                        });
                    }
                    dispositions.insert(start);
                    cleanup_prefixes.push((start, instr_start as u32));
                } else if matches!(instr, Instruction::DiscardException { .. } | Instruction::RethrowException | Instruction::TakePanic { .. }) {
                    dispositions.insert(instr_start as u32);
                    if falls_through {
                        self.errors.push(VbcError::InvalidInstructionEncoding { offset: instr_start,
                            reason: "exception disposition must start an exclusively exceptional handler".into() });
                    }
                }
            }
            falls_through = !matches!(instr, Instruction::Jmp { .. } | Instruction::Switch { .. }
                | Instruction::Ret { .. } | Instruction::RetV | Instruction::TailCall { .. }
                | Instruction::Panic { .. } | Instruction::PanicValue { .. } | Instruction::PanicAt { .. } | Instruction::Trap | Instruction::Unreachable
                | Instruction::Throw { .. } | Instruction::RethrowException);
            self.validate_instruction(
                &instr,
                instr_start,
                offset,
                func,
                max_reg,
                function_count,
                constant_count,
                string_count,
                pending_jumps,
            );
        }

        if !dispositions.is_empty() {
            handler_targets.clear();
            handler_targets.extend(handler_edges.iter().map(|(_, target)| *target));
            for &site in dispositions.iter() {
                if !handler_targets.contains(&site) {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: site as usize,
                        reason: "exception disposition requires a handler entry".into(),
                    });
                }
            }
        }
        for &(source_offset, target) in pending_jumps.iter() {
            let earlier = cleanup_prefixes.as_slice().partition_point(|(start, _)| *start < target);
            let inside_cleanup = cleanup_prefixes.as_slice()[..earlier].last()
                .is_some_and(|(_, end)| target <= *end);
            if inside_cleanup || (dispositions.contains(&target) && !handler_edges.contains(&(source_offset, target))) {
                self.errors.push(VbcError::InvalidInstructionEncoding { offset: source_offset as usize,
                    reason: "ordinary control flow cannot enter an exception disposition".into() });
            }
            if (target as usize) < func_start
                || target > func_end_u32
                || (target < func_end_u32 && instr_starts.binary_search(&target).is_err())
            {
                self.errors.push(VbcError::JumpOutOfBounds {
                    target: target as i32,
                    max: func_end_u32,
                    offset: source_offset,
                });
            }
        }
    }

    /// Validates a single decoded instruction's cross-references.
    ///
    /// Branch targets are deferred to a post-walk pass via
    /// `pending_jumps` so we can verify they land on a known
    /// instruction-start boundary.
    #[allow(clippy::too_many_arguments)]
    fn validate_instruction(
        &mut self,
        instr: &Instruction,
        instr_start: usize,
        next_offset: usize,
        func: &FunctionDescriptor,
        max_reg: u16,
        function_count: u32,
        constant_count: u32,
        string_count: u32,
        pending_jumps: &mut List<(u32, u32)>,
    ) {
        let func_name = InstructionSite { function: func.id.0, offset: instr_start };

        match instr {
            Instruction::CubicalExtended { sub_op, dst, args } => {
                use crate::instruction::CubicalSubOpcode;
                let operation = CubicalSubOpcode::from_byte(*sub_op);
                if matches!(operation, Some(CubicalSubOpcode::GlueEmpty | CubicalSubOpcode::Unglue))
                    && self.module.header.version_minor < crate::format::CUBICAL_GLUE_VERSION
                {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start,
                        reason: "Glue operations require VBC 2.151 or newer".into(),
                    });
                }
                if !operation.is_some_and(|op| usize::from(op.meta().arity) == args.len()) {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start,
                        reason: "unknown cubical operation or invalid operand count".into(),
                    });
                }
                self.check_reg(*dst, max_reg, &func_name);
                for argument in args {
                    self.check_reg(*argument, max_reg, &func_name);
                }
            }
            Instruction::TensorExtended { sub_op, operands }
                if *sub_op == crate::instruction::TensorSubOpcode::StorageGeometry as u8 =>
            {
                match crate::bytecode::decode_tensor_geometry_operands(operands) {
                    Ok((dst, field, owner, axis)) => {
                        if field.borrows_address()
                            && self.module.header.version_minor < crate::format::TENSOR_ADDRESS_VERSION
                        {
                            self.errors.push(VbcError::InvalidInstructionEncoding {
                                offset: instr_start,
                                reason: "tensor addresses require VBC 2.153".into(),
                            });
                        }
                        for reg in [dst, owner].into_iter().chain(axis) {
                            self.check_reg(reg, max_reg, &func_name);
                        }
                    }
                    Err(error) => self.errors.push(error),
                }
            }
            Instruction::TensorExtended { sub_op, operands }
                if *sub_op == crate::instruction::TensorSubOpcode::ReduceFromArgs as u8 =>
            {
                match crate::encoding::decode_tensor_reduction_operands(operands, &mut 0) {
                    Ok(args) => {
                        for reg in [args.dst, args.storage, args.operation].into_iter().chain(args.axis) {
                            self.check_reg(reg, max_reg, &func_name);
                        }
                    }
                    Err(error) => self.errors.push(error),
                }
            }
            Instruction::TensorExtended { sub_op, operands }
                if matches!(
                    crate::instruction::TensorSubOpcode::from_byte(*sub_op),
                    Some(crate::instruction::TensorSubOpcode::Arange
                        | crate::instruction::TensorSubOpcode::Linspace)
                ) =>
            {
                match crate::encoding::decode_tensor_range_operands(operands, &mut 0) {
                    Ok(registers) => {
                        for reg in registers {
                            self.check_reg(reg, max_reg, &func_name);
                        }
                    }
                    Err(error) => self.errors.push(error),
                }
            }
            Instruction::TensorExtended { sub_op, operands }
                if *sub_op == crate::instruction::TensorSubOpcode::GetElementFromArgs as u8 =>
            {
                match crate::encoding::decode_tensor_scalar_operands(operands, &mut 0) {
                    Ok(registers) => {
                        for reg in registers {
                            self.check_reg(reg, max_reg, &func_name);
                        }
                    }
                    Err(error) => self.errors.push(error),
                }
            }
            Instruction::TensorExtended { sub_op, operands }
                if matches!(
                    crate::instruction::TensorSubOpcode::from_byte(*sub_op),
                    Some(crate::instruction::TensorSubOpcode::Complex128FromComponents
                        | crate::instruction::TensorSubOpcode::Complex128Components)
                ) =>
            {
                if self.module.header.version_minor < crate::format::COMPLEX128_COMPONENTS_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start,
                        reason: "complex128 tensor components require VBC 2.122".into(),
                    });
                }
                let mut offset = 0;
                for _ in 0..2 {
                    match crate::encoding::decode_reg(operands, &mut offset) {
                        Ok(reg) => self.check_reg(reg, max_reg, &func_name),
                        Err(error) => {
                            self.errors.push(error);
                            return;
                        }
                    }
                }
                if offset != operands.len() {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start,
                        reason: "trailing complex128 tensor component operands".into(),
                    });
                }
            }
            Instruction::Raw { opcode: crate::instruction::Opcode::MlExtended, data }
                if data.first() == Some(&(crate::instruction::MlSubOpcode::GradCustom as u8)) =>
            {
                let mut cursor = 1;
                let registers = crate::encoding::decode_payload_range(data, &mut cursor)
                    .and_then(|range| {
                        if range.end != data.len() {
                            return Err(VbcError::InvalidInstructionEncoding {
                                offset: range.end,
                                reason: "trailing data after GRAD_CUSTOM".into(),
                            });
                        }
                        crate::encoding::decode_grad_custom(&data[range], &mut 0)
                    });
                match registers {
                    Ok(regs) => {
                        for reg in regs {
                            self.check_reg(reg, max_reg, &func_name);
                        }
                    }
                    Err(error) => self.errors.push(error),
                }
            }
            Instruction::Raw { opcode: crate::instruction::Opcode::MlExtended, data }
                if matches!(data.first().copied().and_then(crate::instruction::MlSubOpcode::from_byte),
                    Some(crate::instruction::MlSubOpcode::HessianBegin | crate::instruction::MlSubOpcode::HessianFinish | crate::instruction::MlSubOpcode::HessianProduct)) =>
            {
                if self.module.header.version_minor < crate::format::VECTOR_HESSIAN_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding { offset: instr_start,
                        reason: "vector Hessian operations require VBC 2.125".into() });
                }
                match crate::encoding::decode_hessian_operands(data) {
                    Ok((dst, source, output,direction)) => {
                        self.check_reg(dst, max_reg, &func_name);
                        self.check_reg(source, max_reg, &func_name);
                        for operand in [output,direction].into_iter().flatten() { self.check_reg(operand,max_reg,&func_name); }
                    }
                    Err(error) => self.errors.push(error),
                }
            }
            Instruction::Raw { opcode: crate::instruction::Opcode::MlExtended, data }
                if data.first().copied().and_then(crate::instruction::MlSubOpcode::from_byte).is_none() =>
            {
                self.errors.push(VbcError::InvalidInstructionEncoding {
                    offset: instr_start,
                    reason: "unknown ML sub-opcode".into(),
                });
            }
            Instruction::Raw { opcode: crate::instruction::Opcode::MlExtended, data }
                if matches!(data.first().copied().and_then(crate::instruction::MlSubOpcode::from_byte),
                    Some(crate::instruction::MlSubOpcode::GradScopePush | crate::instruction::MlSubOpcode::GradScopeInference | crate::instruction::MlSubOpcode::GradScopePop)) =>
            {
                if self.module.header.version_minor < crate::format::GRAD_RECORDING_GUARD_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding { offset: instr_start,
                        reason: "gradient recording guards require VBC 2.123".into() });
                }
                match crate::encoding::decode_grad_guard(data) {
                    Ok((_, dst, src)) => {
                        self.check_reg(dst, max_reg, &func_name);
                        if let Some(src) = src { self.check_reg(src, max_reg, &func_name); }
                    }
                    Err(error) => self.errors.push(error),
                }
            }
            Instruction::Raw { opcode: crate::instruction::Opcode::MlExtended, data }
                if matches!(data.first().copied().and_then(crate::instruction::MlSubOpcode::from_byte),
                    Some(crate::instruction::MlSubOpcode::JvpSeed | crate::instruction::MlSubOpcode::JvpFinish)) =>
            {
                if self.module.header.version_minor < crate::format::FORWARD_TANGENT_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: "seeded forward-mode differentiation requires VBC 2.107".into(),
                    });
                }
                match crate::encoding::decode_jvp_registers(data) {
                    Ok(registers) => {
                        for reg in registers { self.check_reg(reg, max_reg, &func_name); }
                    }
                    Err(error) => self.errors.push(error),
                }
            }
            Instruction::ProvideContextMethods { ctx_type, value, receiver, methods, .. } => {
                self.check_reg(*value, max_reg, &func_name);
                self.validate_type_ref(receiver, 0);
                if self.module.header.version_minor < crate::format::STRUCTURAL_CONTEXT_METHOD_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding { offset: instr_start,
                        reason: "structural context binding requires VBC 2.89".into() });
                }
                if let Err(message) = self.module.validate_context_methods(*ctx_type, receiver, methods) {
                    self.errors.push(VbcError::InvalidInstructionEncoding { offset: instr_start, reason: message.to_string() });
                } else {
                    for target in methods {
                        if let Err(message) = self.module.validate_context_target_owner(func, *target) {
                            self.errors.push(VbcError::InvalidInstructionEncoding { offset: instr_start, reason: message.to_string() });
                        }
                    }
                }
            }
            Instruction::CallContextMethod { dst, receiver, ctx_type, member, args } => {
                self.check_reg(*dst, max_reg, &func_name);
                self.check_reg(*receiver, max_reg, &func_name);
                self.check_reg_range(*args, max_reg, &func_name);
                let signature = self.module.structural_context(*ctx_type).ok()
                    .and_then(|context| context.variants.get(usize::from(*member)))
                    .and_then(|slot| slot.payload.as_ref());
                if self.module.header.version_minor < crate::format::STRUCTURAL_CONTEXT_METHOD_VERSION
                    || !matches!(signature, Some(crate::types::TypeRef::Function { params, .. }) if params.len() == usize::from(args.count)) {
                    self.errors.push(VbcError::InvalidInstructionEncoding { offset: instr_start,
                        reason: "structural context call lacks its declared operation or arguments".into() });
                }
            }
            Instruction::RefChecked { dst, src, mutable } | Instruction::RefUnsafe { dst, src, mutable } => {
                self.check_reg(*dst, max_reg, &func_name);
                self.check_reg(*src, max_reg, &func_name);
                if *mutable && self.module.header.version_minor < crate::format::MUTABLE_REFERENCE_TIER_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start,
                        reason: "mutable checked or unsafe borrow requires VBC 2.74".into(),
                    });
                }
            }
            Instruction::AtomicFence { ordering }
                if *ordering != 0xff && crate::instruction::MemoryOrdering::from_immediate(*ordering).is_none() =>
            {
                self.errors.push(VbcError::InvalidInstructionEncoding {
                    offset: instr_start,
                    reason: format!("invalid immediate fence ordering {ordering}"),
                });
            }
            Instruction::CbgrExtended { sub_op, operands }
                if *sub_op == crate::instruction::CbgrSubOpcode::ToRawPtr as u8 =>
            {
                if let Ok((dst, src, layout)) = crate::encoding::decode_raw_pointer_operands(operands) {
                    self.check_reg(dst, max_reg, &func_name);
                    self.check_reg(src, max_reg, &func_name);
                    if let Some(register) = layout {
                        self.check_reg(register, max_reg, &func_name);
                        if self.module.header.version_minor < crate::format::RAW_SCALAR_PLACE_VERSION {
                            self.errors.push(VbcError::InvalidInstructionEncoding {
                                offset: instr_start, reason: "typed raw pointer conversion requires VBC 2.86".into(),
                            });
                        }
                    }
                } else {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: "invalid raw pointer conversion operands".into(),
                    });
                }
            }
            Instruction::MemExtended { sub_op, operands }
                if *sub_op == crate::instruction::MemSubOpcode::X25519ScalarMult.to_byte() =>
            {
                if self.module.header.version_minor < crate::format::X25519_SCALAR_MULT_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: "X25519 scalar multiplication requires VBC 2.100".into(),
                    });
                }
                match crate::encoding::decode_x25519_operands(operands, &mut 0) {
                    Ok((dst, words)) => {
                        self.check_reg(dst, max_reg, &func_name);
                        for reg in words { self.check_reg(reg, max_reg, &func_name); }
                    }
                    Err(error) => self.errors.push(error),
                }
            }
            Instruction::TextExtended { sub_op, operands }
                if *sub_op == crate::instruction::TextSubOpcode::AppendReserved.to_byte() =>
            {
                if self.module.header.version_minor < crate::format::TEXT_APPEND_RESERVED_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: "reserved Text append requires VBC 2.159".into(),
                    });
                }
                match crate::encoding::decode_text_append(operands) {
                    Ok(registers) => {
                        for register in registers { self.check_reg(register, max_reg, &func_name); }
                    }
                    Err(error) => self.errors.push(error),
                }
            }
            Instruction::TextExtended { sub_op, operands }
                if *sub_op == crate::instruction::TextSubOpcode::Slice.to_byte() =>
            {
                if self.module.header.version_minor < crate::format::TEXT_SLICE_OPS_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: "checked Text slice requires VBC 2.163".into(),
                    });
                }
                match crate::encoding::decode_text_slice(operands) {
                    Ok(registers) => {
                        for register in registers { self.check_reg(register, max_reg, &func_name); }
                    }
                    Err(error) => self.errors.push(error),
                }
            }
            Instruction::TextExtended { sub_op, operands }
                if matches!(
                    crate::instruction::TextSubOpcode::from_byte(*sub_op),
                    Some(
                        crate::instruction::TextSubOpcode::HasPrefix
                            | crate::instruction::TextSubOpcode::HasSuffix
                            | crate::instruction::TextSubOpcode::Trim
                    )
                ) =>
            {
                if self.module.header.version_minor < crate::format::TEXT_SLICE_OPS_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: "checked Text affix/trim requires VBC 2.163".into(),
                    });
                }
                match crate::encoding::decode_text_ternary(operands, "Text affix/trim") {
                    Ok(registers) => {
                        for register in registers { self.check_reg(register, max_reg, &func_name); }
                    }
                    Err(error) => self.errors.push(error),
                }
            }
            Instruction::TextExtended { sub_op, operands }
                if *sub_op == crate::instruction::TextSubOpcode::Split.to_byte() =>
            {
                if self.module.header.version_minor < crate::format::TEXT_SPLIT_HASH_OPS_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: "checked Text split requires VBC 2.164".into(),
                    });
                }
                match crate::encoding::decode_text_ternary(operands, "Text split") {
                    Ok(registers) => {
                        for register in registers { self.check_reg(register, max_reg, &func_name); }
                    }
                    Err(error) => self.errors.push(error),
                }
            }
            Instruction::TextExtended { sub_op, operands }
                if *sub_op == crate::instruction::TextSubOpcode::FxHash.to_byte() =>
            {
                if self.module.header.version_minor < crate::format::TEXT_SPLIT_HASH_OPS_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: "checked Text FxHash requires VBC 2.164".into(),
                    });
                }
                match crate::encoding::decode_text_binary(operands, "Text FxHash") {
                    Ok(registers) => {
                        for register in registers { self.check_reg(register, max_reg, &func_name); }
                    }
                    Err(error) => self.errors.push(error),
                }
            }
            Instruction::TextExtended { sub_op, operands }
                if matches!(
                    crate::instruction::TextSubOpcode::from_byte(*sub_op),
                    Some(
                        crate::instruction::TextSubOpcode::Eq
                            | crate::instruction::TextSubOpcode::Cmp
                    )
                ) =>
            {
                let label = if *sub_op == crate::instruction::TextSubOpcode::Eq.to_byte() {
                    "Text eq"
                } else {
                    "Text cmp"
                };
                if self.module.header.version_minor < crate::format::TEXT_EQ_CMP_OPS_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start,
                        reason: format!("checked {label} requires VBC 2.165"),
                    });
                }
                match crate::encoding::decode_text_ternary(operands, label) {
                    Ok(registers) => {
                        for register in registers { self.check_reg(register, max_reg, &func_name); }
                    }
                    Err(error) => self.errors.push(error),
                }
            }
            Instruction::TextExtended { sub_op, operands }
                if *sub_op == crate::instruction::TextSubOpcode::TryZeroOwned.to_byte() =>
            {
                if self.module.header.version_minor < crate::format::TEXT_ERASURE_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: "owned Text erasure requires VBC minor 85 or newer".into(),
                    });
                }
                let mut cursor = 0;
                let mut register = || crate::encoding::decode_reg(operands, &mut cursor);
                match (register(), register()) {
                    (Ok(dst), Ok(receiver)) if cursor == operands.len() => {
                        self.check_reg(dst, max_reg, &func_name);
                        self.check_reg(receiver, max_reg, &func_name);
                    }
                    _ => self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: "owned Text erasure requires exactly two registers".into(),
                    }),
                }
            }
            Instruction::SysExtended { sub_op, operands }
                if *sub_op == crate::instruction::SysSubOpcode::BacktraceFrames.to_byte() =>
            {
                if self.module.header.version_minor < crate::format::BACKTRACE_FRAMES_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: "stack capture requires VBC minor 83 or newer".into(),
                    });
                }
                let mut cursor = 0;
                match crate::encoding::decode_reg(operands, &mut cursor) {
                    Ok(register) if cursor == operands.len() => self.check_reg(register, max_reg, &func_name),
                    Ok(_) => self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: "unexpected operands after the stack capture destination".into(),
                    }),
                    Err(error) => self.errors.push(error),
                }
            }
            Instruction::FfiExtended { sub_op, operands }
                if matches!(crate::instruction::SystemSubOpcode::from_byte(*sub_op),
                    Some(crate::instruction::SystemSubOpcode::StructFieldLoad
                        | crate::instruction::SystemSubOpcode::StructFieldStore)) =>
            {
                if self.module.header.version_minor < crate::format::FOREIGN_SCALAR_FIELD_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: "foreign scalar field access requires VBC 2.92".into(),
                    });
                }
                match crate::encoding::ForeignScalarField::decode(operands, &mut 0) {
                    Ok((regs, _)) => for reg in regs { self.check_reg(reg, max_reg, &func_name); },
                    Err(error) => self.errors.push(error),
                }
            }
            Instruction::FfiExtended { sub_op, operands }
                if *sub_op == crate::instruction::SystemSubOpcode::StructFieldAddr.to_byte() =>
            {
                match crate::encoding::decode_field_address(operands, &mut 0) {
                    Ok((registers, _, storage)) => {
                        for reg in registers { self.check_reg(reg, max_reg, &func_name); }
                        if matches!(storage, crate::encoding::FieldAddressStorage::Foreign(_))
                            && self.module.header.version_minor < crate::format::FOREIGN_FIELD_ADDRESS_VERSION
                        {
                            self.errors.push(VbcError::InvalidInstructionEncoding {
                                offset: instr_start,
                                reason: "a distinct foreign field offset requires VBC 2.90".into(),
                            });
                        }
                    }
                    Err(error) => self.errors.push(error),
                }
            }
            Instruction::TimeExtended { sub_op, operands }
                if *sub_op == crate::instruction::TimeSubOpcode::Rdtscp.to_byte() =>
            {
                if self.module.header.version_minor < crate::format::RDTSCP_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: "RDTSCP requires VBC 2.141".into(),
                    });
                }
                match crate::encoding::decode_rdtscp(operands, &mut 0) {
                    Ok(dst) => self.check_reg(dst, max_reg, &func_name),
                    Err(error) => self.errors.push(error),
                }
            }
            Instruction::SysExtended { sub_op, operands }
                if *sub_op == crate::instruction::SysSubOpcode::LinuxSignalWatch.to_byte() =>
            {
                use crate::signal_watch::SignalWatchOp;
                let Some((op, dst, arg)) = SignalWatchOp::decode_operands(operands) else {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: "invalid Linux signal watch operands".into(),
                    });
                    return;
                };
                self.check_reg(dst, max_reg, &func_name);
                self.check_reg(arg, max_reg, &func_name);
                let required = if matches!(op, SignalWatchOp::Reset | SignalWatchOp::Ignore) {
                    crate::format::LINUX_SIGNAL_DISPOSITION_VERSION
                } else { 49 };
                if self.module.header.version_minor < required {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start,
                        reason: format!("Linux signal watch {op:?} requires VBC minor {required} or newer"),
                    });
                }
            }
            Instruction::SysExtended { sub_op, operands } => {
                use crate::instruction::SysSubOpcode;
                let Some(operation) = SysSubOpcode::from_byte(*sub_op) else { return };
                if operation == SysSubOpcode::DebugDisassemble {
                    if self.module.header.version_minor < crate::format::DISASSEMBLY_VERSION {
                        self.errors.push(VbcError::InvalidInstructionEncoding {
                            offset: instr_start, reason: "DEBUG_DISASSEMBLE requires VBC 2.153".into(),
                        });
                    }
                    match crate::encoding::decode_disassembly(operands, &mut 0) {
                        Ok([dst, source]) => {
                            self.check_reg(dst, max_reg, &func_name);
                            self.check_reg(source, max_reg, &func_name);
                        }
                        Err(error) => self.errors.push(error),
                    }
                    return;
                }
                if matches!(operation, SysSubOpcode::DebugInstructionCount | SysSubOpcode::DebugResetInstructionCount) {
                    if self.module.header.version_minor < crate::format::INSTRUCTION_COUNTER_VERSION {
                        self.errors.push(VbcError::InvalidInstructionEncoding {
                            offset: instr_start, reason: "instruction counter requires VBC 2.152".into(),
                        });
                    }
                    match crate::encoding::decode_instruction_counter_destination(operands, &mut 0) {
                        Ok(register) => self.check_reg(register, max_reg, &func_name),
                        Err(error) => self.errors.push(error),
                    }
                    return;
                }
                if matches!(operation, SysSubOpcode::IoWaitReadable | SysSubOpcode::IoWaitWritable) {
                    if self.module.header.version_minor < crate::format::IO_READINESS_VERSION {
                        self.errors.push(VbcError::InvalidInstructionEncoding {
                            offset: instr_start,
                            reason: "descriptor waits require VBC 2.146".into(),
                        });
                    }
                    match crate::encoding::decode_io_wait_operands(operands) {
                        Ok(registers) => {
                            for reg in registers {
                                self.check_reg(reg, max_reg, &func_name);
                            }
                        }
                        Err(error) => self.errors.push(error),
                    }
                    return;
                }
                let Some(count) = operation.context_register_count() else { return };
                let required = match operation {
                    SysSubOpcode::ContextSlotGetPointer | SysSubOpcode::ContextSlotSetPointer =>
                        crate::format::CONTEXT_POINTER_SLOT_VERSION,
                    SysSubOpcode::ContextSlotPresent | SysSubOpcode::ContextSlotBind =>
                        crate::format::CONTEXT_VALUE_SLOT_VERSION,
                    _ => crate::format::CONTEXT_SLOT_VERSION,
                };
                if self.module.header.version_minor < required {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: format!("context slots require VBC minor {required} or newer"),
                    });
                }
                let mut cursor = 0;
                for _ in 0..count {
                    match crate::encoding::decode_reg(operands, &mut cursor) {
                        Ok(register) => self.check_reg(register, max_reg, &func_name),
                        Err(error) => { self.errors.push(error); break; }
                    }
                }
                if cursor != operands.len() {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: "invalid context store operands".into(),
                    });
                }
            }
            Instruction::CbgrExtended { sub_op, operands }
                if matches!(
                    CbgrSubOpcode::from_byte(*sub_op),
                    Some(CbgrSubOpcode::RefField | CbgrSubOpcode::RefFieldNamed)
                ) =>
            {
                match crate::encoding::decode_record_field_projection(operands, &mut 0) {
                    Ok(([dst, base], field)) => {
                        self.check_reg(dst, max_reg, &func_name);
                        self.check_reg(base, max_reg, &func_name);
                        if *sub_op == CbgrSubOpcode::RefFieldNamed.to_byte()
                            && self.module.get_string(crate::types::StringId(field)).is_none()
                        {
                            self.errors.push(VbcError::InvalidStringId(field));
                        }
                    }
                    Err(error) => self.errors.push(error),
                }
            }
            Instruction::CbgrExtended { sub_op: 0x55, .. } => {
                self.errors.push(VbcError::InvalidInstructionEncoding {
                    offset: instr_start,
                    reason: "retired CBGR statistics word cannot represent a snapshot, rebuild the module".into(),
                });
            }
            Instruction::CbgrExtended { sub_op, operands }
                if *sub_op == crate::instruction::CbgrSubOpcode::GetStats.to_byte() =>
            {
                if self.module.header.version_minor < crate::format::CBGR_STATS_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: "CBGR_GET_STATS requires VBC 2.154".into(),
                    });
                }
                match crate::encoding::decode_cbgr_stats_destination(operands, &mut 0) {
                    Ok(register) => self.check_reg(register, max_reg, &func_name),
                    Err(error) => self.errors.push(error),
                }
            }
            Instruction::CbgrExtended { sub_op, operands }
                if *sub_op == crate::instruction::CbgrSubOpcode::RefListElement.to_byte() =>
            {
                match crate::encoding::decode_element_projection(operands, &mut 0) {
                    Ok((registers, access)) => {
                        for register in registers { self.check_reg(register, max_reg, &func_name); }
                        if access == crate::encoding::ElementProjectionAccess::Mutable
                            && self.module.header.version_minor < crate::format::MUTABLE_ELEMENT_PROJECTION_VERSION
                        {
                            self.errors.push(VbcError::InvalidInstructionEncoding {
                                offset: instr_start,
                                reason: "writable element projection requires VBC minor 70 or newer".into(),
                            });
                        }
                    }
                    Err(error) => self.errors.push(error),
                }
            }
            Instruction::SyncExtended { sub_op, operands }
                if *sub_op == crate::instruction::SyncSubOpcode::AtomicRmw as u8 =>
            {
                match crate::atomic_rmw::decode(operands, self.module.header.version_minor) {
                    Ok(rmw) => for reg in [rmw.dst, rmw.ptr, rmw.value] {
                        self.check_reg(reg, max_reg, &func_name);
                    },
                    Err(error) => self.errors.push(error),
                }
            }
            Instruction::SyncExtended { sub_op, operands }
                if matches!(
                    crate::instruction::SyncSubOpcode::from_byte(*sub_op),
                    Some(crate::instruction::SyncSubOpcode::CompilerFence | crate::instruction::SyncSubOpcode::ThreadFence)
                ) =>
            {
                let mut offset = 0;
                if self.module.header.version_minor < crate::format::ORDERED_FENCE_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start,
                        reason: "ordered fence requires VBC minor 69 or newer".into(),
                    });
                }
                match crate::encoding::decode_reg(operands, &mut offset) {
                    Ok(reg) if offset == operands.len() => self.check_reg(reg, max_reg, &func_name),
                    _ => self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start,
                        reason: "ordered fence requires exactly one register".into(),
                    }),
                }
            }
            Instruction::MemExtended { sub_op, operands } => {
                use crate::instruction::MemSubOpcode;
                let layout = match MemSubOpcode::from_byte(*sub_op) {
                    Some(MemSubOpcode::VolatileCopy | MemSubOpcode::VolatileSet) => {
                        if self.module.header.version_minor < crate::format::VOLATILE_BLOCK_VERSION {
                            self.errors.push(VbcError::InvalidInstructionEncoding {
                                offset: instr_start,
                                reason: "volatile block transfer requires VBC minor 143 or newer".into(),
                            });
                        }
                        match crate::encoding::PackedArrayLayout::Access.decode(operands, &mut 0) {
                            Ok(block) => {
                                for reg in block.regs {
                                    self.check_reg(reg, max_reg, &func_name);
                                }
                            }
                            Err(error) => self.errors.push(error),
                        }
                        return;
                    }
                    Some(MemSubOpcode::DerefRawPtr) => Some(("DerefRawPtr", 0, 2)),
                    Some(MemSubOpcode::PtrIsNull) => Some(("PtrIsNull", 0, 2)),
                    Some(MemSubOpcode::ListStorageEmptyLike) =>
                        Some(("ListStorageEmptyLike", crate::format::LIST_STORAGE_EMPTY_LIKE_VERSION, 2)),
                    Some(MemSubOpcode::DequeStorageResize) =>
                        Some(("DequeStorageResize", crate::format::DEQUE_STORAGE_RESIZE_VERSION, 3)),
                    Some(MemSubOpcode::BytesFindByte) =>
                        Some(("BytesFindByte", crate::format::BYTES_SPAN_OPS_VERSION, 5)),
                    Some(MemSubOpcode::BytesCmp) =>
                        Some(("BytesCmp", crate::format::BYTES_SPAN_OPS_VERSION, 7)),
                    Some(MemSubOpcode::ListStorageTransfer) =>
                        Some(("ListStorageTransfer", crate::format::LIST_STORAGE_TRANSFER_VERSION, 6)),
                    Some(MemSubOpcode::ListFill) =>
                        Some(("ListFill", crate::format::LIST_FILL_VERSION, 3)),
                    Some(MemSubOpcode::MapProbeHash) => {
                        if self.module.header.version_minor < crate::format::MAP_PROBE_HASH_VERSION {
                            self.errors.push(VbcError::InvalidInstructionEncoding {
                                offset: instr_start,
                                reason: format!(
                                    "MapProbeHash requires VBC minor {} or newer",
                                    crate::format::MAP_PROBE_HASH_VERSION
                                ),
                            });
                        }
                        use crate::encoding::{MapProbeError, decode_map_probe};
                        if let Err(error) = decode_map_probe(operands, 0, |reg| {
                            self.check_reg(reg, max_reg, &func_name);
                        }) {
                            self.errors.push(match error {
                                MapProbeError::Register { error, .. } => error,
                                MapProbeError::Immediates { .. } => VbcError::InvalidInstructionEncoding {
                                    offset: instr_start,
                                    reason: "MapProbeHash requires 5 registers and [slot_size, hash_offset] immediates".into(),
                                },
                                MapProbeError::Layout(reason) => VbcError::InvalidInstructionEncoding {
                                    offset: instr_start,
                                    reason: reason.into_string(),
                                },
                            });
                        }
                        return;
                    }
                    Some(MemSubOpcode::MapProbeKey) => {
                        if self.module.header.version_minor < crate::format::MAP_DIRECT_OPS_VERSION {
                            self.errors.push(VbcError::InvalidInstructionEncoding {
                                offset: instr_start,
                                reason: format!(
                                    "MapProbeKey requires VBC minor {} or newer",
                                    crate::format::MAP_DIRECT_OPS_VERSION
                                ),
                            });
                        }
                        use crate::encoding::{MapProbeError, decode_map_probe_key};
                        if let Err(error) = decode_map_probe_key(operands, 0, |reg| {
                            self.check_reg(reg, max_reg, &func_name);
                        }) {
                            self.errors.push(match error {
                                MapProbeError::Register { error, .. } => error,
                                MapProbeError::Immediates { .. } => VbcError::InvalidInstructionEncoding {
                                    offset: instr_start,
                                    reason: "MapProbeKey requires 6 registers, [slot_size, hash_offset, key_offset], and a TypeRef".into(),
                                },
                                MapProbeError::Layout(reason) => VbcError::InvalidInstructionEncoding {
                                    offset: instr_start,
                                    reason: reason.into_string(),
                                },
                            });
                        }
                        return;
                    }
                    Some(MemSubOpcode::MapReadValue) => {
                        if self.module.header.version_minor < crate::format::MAP_DIRECT_OPS_VERSION {
                            self.errors.push(VbcError::InvalidInstructionEncoding {
                                offset: instr_start,
                                reason: format!(
                                    "MapReadValue requires VBC minor {} or newer",
                                    crate::format::MAP_DIRECT_OPS_VERSION
                                ),
                            });
                        }
                        use crate::encoding::{MapProbeError, decode_map_slot_value};
                        if let Err(error) = decode_map_slot_value::<4>(operands, 0, "MapReadValue", |reg| {
                            self.check_reg(reg, max_reg, &func_name);
                        }) {
                            self.errors.push(match error {
                                MapProbeError::Register { error, .. } => error,
                                MapProbeError::Immediates { .. } => VbcError::InvalidInstructionEncoding {
                                    offset: instr_start,
                                    reason: "MapReadValue requires 4 registers and [slot_size, value_offset] immediates".into(),
                                },
                                MapProbeError::Layout(reason) => VbcError::InvalidInstructionEncoding {
                                    offset: instr_start,
                                    reason: reason.into_string(),
                                },
                            });
                        }
                        return;
                    }
                    Some(MemSubOpcode::MapReplaceValue) => {
                        if self.module.header.version_minor < crate::format::MAP_DIRECT_OPS_VERSION {
                            self.errors.push(VbcError::InvalidInstructionEncoding {
                                offset: instr_start,
                                reason: format!(
                                    "MapReplaceValue requires VBC minor {} or newer",
                                    crate::format::MAP_DIRECT_OPS_VERSION
                                ),
                            });
                        }
                        use crate::encoding::{MapProbeError, decode_map_slot_value};
                        if let Err(error) = decode_map_slot_value::<5>(operands, 0, "MapReplaceValue", |reg| {
                            self.check_reg(reg, max_reg, &func_name);
                        }) {
                            self.errors.push(match error {
                                MapProbeError::Register { error, .. } => error,
                                MapProbeError::Immediates { .. } => VbcError::InvalidInstructionEncoding {
                                    offset: instr_start,
                                    reason: "MapReplaceValue requires 5 registers and [slot_size, value_offset] immediates".into(),
                                },
                                MapProbeError::Layout(reason) => VbcError::InvalidInstructionEncoding {
                                    offset: instr_start,
                                    reason: reason.into_string(),
                                },
                            });
                        }
                        return;
                    }
                    Some(_) => None,
                    None => {
                        self.errors.push(VbcError::InvalidInstructionEncoding {
                            offset: instr_start,
                            reason: format!("unknown memory sub-opcode 0x{sub_op:02x}"),
                        });
                        return;
                    }
                };
                if let Some((name, version, operand_count)) = layout {
                    if self.module.header.version_minor < version {
                        self.errors.push(VbcError::InvalidInstructionEncoding {
                            offset: instr_start,
                            reason: format!("{name} requires VBC minor {version} or newer"),
                        });
                    }
                    let mut offset = 0;
                    for _ in 0..operand_count {
                        match crate::encoding::decode_reg(operands, &mut offset) {
                            Ok(reg) => self.check_reg(reg, max_reg, &func_name),
                            Err(error) => {
                                self.errors.push(error);
                                return;
                            }
                        }
                    }
                    if offset != operands.len() {
                        self.errors.push(VbcError::InvalidInstructionEncoding {
                            offset: instr_start,
                            reason: format!("trailing {name} operands"),
                        });
                    }
                } else if let Some(layout) = crate::encoding::PackedArrayLayout::for_subopcode(*sub_op) {
                    match layout.decode(operands, &mut 0) {
                        Ok(array) => {
                            for reg in array.regs {
                                self.check_reg(reg, max_reg, &func_name);
                            }
                        }
                        Err(error) => self.errors.push(VbcError::InvalidInstructionEncoding {
                            offset: instr_start,
                            reason: format!("invalid packed array instruction: {error}"),
                        }),
                    }
                }
            }
            Instruction::PanicAt { message, file, line, column } | Instruction::TakePanic { message, file, line, column } => {
                if self.module.header.version_minor < crate::format::PANIC_SITE_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding { offset: instr_start,
                        reason: "structured panic site requires VBC minor 76 or newer".into() });
                }
                let operands = [message, file, line, column];
                for register in operands { self.check_reg(*register, max_reg, &func_name); }
                if matches!(instr, Instruction::TakePanic { .. }) && operands.iter().enumerate()
                    .any(|(index, register)| operands[..index].contains(register)) {
                    self.errors.push(VbcError::InvalidInstructionEncoding { offset: instr_start,
                        reason: "panic site result registers must be distinct".into() });
                }
            }
            Instruction::DiscardException { .. } | Instruction::RethrowException => {
                if self.module.header.version_minor < crate::format::EXCEPTION_DISPOSITION_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start,
                        reason: "exception disposition requires VBC minor 65 or newer".into(),
                    });
                }
                if let Instruction::DiscardException { dst } = instr {
                    self.check_reg(*dst, max_reg, &func_name);
                }
            }
            Instruction::BoundedInteger { dst, a, b, type_ref, .. } => {
                if self.module.header.version_minor < crate::format::BOUNDED_INTEGER_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: "bounded integer arithmetic requires VBC 2.147".into(),
                    });
                }
                self.check_reg(*dst, max_reg, &func_name);
                for input in [*a, *b] {
                    self.check_reg(input, max_reg, &func_name);
                    if let Err(reason) = crate::type_layout::check_integer_parameter(self.module, func, input, type_ref) {
                        self.errors.push(VbcError::InvalidInstructionEncoding {
                            offset: instr_start, reason: reason.into(),
                        });
                    }
                }
                self.validate_function_operand(type_ref, func);
                if let Err(reason) = crate::type_layout::bounded_integer_with(type_ref, |id| self.module.get_type(id)) {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: reason.into(),
                    });
                }
            }
            Instruction::Exp10 { dst, src, type_ref }
            | Instruction::RemQuo { dst, a: src, type_ref, .. } => {
                if self.module.header.version_minor < crate::format::FLOAT_MATH_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: "typed floating operations require VBC 2.140".into(),
                    });
                }
                self.check_reg(*src, max_reg, &func_name);
                self.check_reg(*dst, max_reg, &func_name);
                let rhs = if let Instruction::RemQuo { b, .. } = instr {
                    self.check_reg(*b, max_reg, &func_name);
                    Some(*b)
                } else { None };
                for input in [Some(*src), rhs].into_iter().flatten() {
                    if let Err(reason) = crate::type_layout::check_float_parameter(self.module, func, input, type_ref) {
                        self.errors.push(VbcError::InvalidInstructionEncoding {
                            offset: instr_start, reason: reason.into(),
                        });
                    }
                }
                self.validate_function_operand(type_ref, func);
                if let Err(reason) = crate::type_layout::float_math_width_with(type_ref, |id| self.module.get_type(id)) {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: reason.into(),
                    });
                }
            }
            Instruction::ScalarBitcast { dst, src, source, target } => {
                if self.module.header.version_minor < crate::format::SCALAR_BITCAST_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: "ScalarBitcast requires VBC 2.139".into(),
                    });
                }
                self.check_reg(*src, max_reg, &func_name);
                self.check_reg(*dst, max_reg, &func_name);
                self.validate_function_operand(source, func);
                self.validate_function_operand(target, func);
                if let Err(reason) = crate::type_layout::scalar_bitcast_with(source, target, |id| self.module.get_type(id)) {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: reason.into(),
                    });
                }
            }
            Instruction::InitMemory { dst, type_ref, .. } => {
                if self.module.header.version_minor < crate::format::TYPED_STORAGE_INIT_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: "InitMemory requires VBC 2.149".into(),
                    });
                }
                self.check_reg(*dst, max_reg, &func_name);
                self.validate_function_operand(type_ref, func);
                if let Err(reason) = crate::type_layout::storage_init_layout_with(type_ref, |id| self.module.get_type(id)) {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: reason.into(),
                    });
                }
            }
            Instruction::CloneTyped { dst, src, type_ref } => {
                if self.module.header.version_minor < 57 {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start,
                        reason: "CloneTyped requires VBC minor 57 or newer".into(),
                    });
                }
                self.check_reg(*dst, max_reg, &func_name);
                self.check_reg(*src, max_reg, &func_name);
                self.validate_function_operand(type_ref, func);
            }
            Instruction::RetainCopy { dst, src, counter, type_ref } => {
                if self.module.header.version_minor < 56 {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start,
                        reason: "RetainCopy requires VBC minor 56 or newer".into(),
                    });
                }
                self.check_reg(*dst, max_reg, &func_name);
                self.check_reg(*src, max_reg, &func_name);
                self.check_reg(*counter, max_reg, &func_name);
                self.validate_function_operand(type_ref, func);
            }
            Instruction::DerefWideRef { dst, reference } => {
                self.check_reg(*dst, max_reg, &func_name);
                self.check_reg(*reference, max_reg, &func_name);
            }
            Instruction::PtrWriteRecord { address, value, type_ref, unaligned } => {
                if *unaligned && self.module.header.version_minor < crate::format::UNALIGNED_RECORD_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: "unaligned record write requires VBC minor 142 or newer".into(),
                    });
                }
                if self.module.header.version_minor < crate::format::PTR_WRITE_RECORD_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: "PtrWriteRecord requires VBC minor 68 or newer".into(),
                    });
                }
                self.check_reg(*address, max_reg, &func_name);
                self.check_reg(*value, max_reg, &func_name);
                self.validate_function_operand(type_ref, func);
                if type_ref.base_type_id().and_then(|id| self.module.get_type(id))
                    .is_none_or(|decl| decl.kind != crate::types::TypeKind::Record || decl.fields.len() < 2)
                {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: "PtrWriteRecord requires a declared multi-field record".into(),
                    });
                }
            }
            Instruction::HeapSlot { dst, address, action, type_ref } => {
                self.check_reg(*dst, max_reg, &func_name);
                self.check_reg(*address, max_reg, &func_name);
                if let Some(value) = action.initializer() {
                    self.check_reg(value, max_reg, &func_name);
                }
                if action.is_shared() && self.module.header.version_minor < crate::format::SHARED_SLOT_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: "Shared allocation ownership requires VBC 2.145".into(),
                    });
                }
                if *action == crate::instruction::HeapSlotAction::Drop
                    && self.module.header.version_minor < crate::format::HEAP_SLOT_DROP_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: "allocated Heap destruction requires VBC 2.113".into(),
                    });
                }
                if *action == crate::instruction::HeapSlotAction::TryReleaseCallable {
                    if self.module.header.version_minor < crate::format::HEAP_SLOT_CALLABLE_RELEASE_VERSION {
                        self.errors.push(VbcError::InvalidInstructionEncoding {
                            offset: instr_start, reason: "conditional Heap callable release requires VBC 2.94".into(),
                        });
                    }
                    if !matches!(type_ref, TypeRef::Function { is_async: false, contexts, .. } if contexts.is_empty()) {
                        self.errors.push(VbcError::InvalidInstructionEncoding {
                            offset: instr_start, reason: "conditional Heap callable release requires a synchronous function".into(),
                        });
                    }
                }
                self.validate_function_operand(type_ref, func);
            }
            Instruction::DropTyped { src, type_ref } => {
                self.check_reg(*src, max_reg, &func_name);
                self.validate_function_operand(type_ref, func);
            }
            Instruction::StaticSlotRef { dst, type_ref, .. } => {
                if self.module.header.version_minor < crate::format::STATIC_SLOT_REFERENCE_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: "a persistent slot borrow requires VBC 2.87".into(),
                    });
                }
                self.check_reg(*dst, max_reg, &func_name);
                self.validate_function_operand(type_ref, func);
            }
            Instruction::ProgramStaticGet { dst: reg, .. } | Instruction::ProgramStaticSet { value: reg, .. } => {
                if self.module.header.version_minor < crate::format::STATIC_SLOT_REFERENCE_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: "program static storage requires VBC 2.87".into(),
                    });
                }
                self.check_reg(*reg, max_reg, &func_name);
            }
            Instruction::LocalStorage { local, type_ref } => {
                if self.module.header.version_minor < crate::format::RAW_SCALAR_PLACE_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: "a scalar local storage declaration requires VBC 2.86".into(),
                    });
                }
                self.check_reg(*local, max_reg, &func_name);
                self.validate_function_operand(type_ref, func);
            }
            Instruction::TypeLayout { dst, type_ref, property: crate::instruction::LayoutProperty::NativeScalarType }
                if self.module.header.version_minor < crate::format::RAW_SCALAR_PLACE_VERSION =>
            {
                self.errors.push(VbcError::InvalidInstructionEncoding {
                    offset: instr_start, reason: "native scalar storage requires VBC 2.86".into(),
                });
                self.check_reg(*dst, max_reg, &func_name);
                self.validate_function_operand(type_ref, func);
            }
            Instruction::TypeLayout { dst, type_ref, property: crate::instruction::LayoutProperty::PackedArrayFormat }
                if self.module.header.version_minor < crate::format::PACKED_ARRAY_FORMAT_VERSION =>
            {
                self.errors.push(VbcError::InvalidInstructionEncoding {
                    offset: instr_start, reason: "packed array format requires VBC 2.79".into(),
                });
                self.check_reg(*dst, max_reg, &func_name);
                self.validate_function_operand(type_ref, func);
            }
            Instruction::LoadT { dst, type_ref }
            | Instruction::TypeResource { dst, type_ref }
            | Instruction::TargetHasAtomic { dst, type_ref }
            | Instruction::TypeIdentity { dst, type_ref } | Instruction::TypeInspect { dst, type_ref, .. }
            | Instruction::TypeLayout { dst, type_ref, .. } => {
                self.check_reg(*dst, max_reg, &func_name);
                self.validate_function_operand(type_ref, func);
            }
            Instruction::TargetHasFeature { dst, feature } => {
                self.check_reg(*dst, max_reg, &func_name);
                self.check_reg(*feature, max_reg, &func_name);
            }
            Instruction::SetCallWitness { type_args } => {
                self.validate_call_witnesses(type_args, func);
            }
            // -----------------------------------------------------------
            // Function-call cross-references — `func_id` in range AND
            // argument arity matches the target function's declared
            // parameter count (round-2 §3.2 — closes the arity-
            // mismatch attack at the load-time gate, replacing the
            // codegen-only enforcement that the round-2 audit listed
            // as the residual defense).
            // -----------------------------------------------------------
            Instruction::Call { dst, func_id, args } => {
                if let Some(target) = self.call_target(*func_id, function_count) {
                    self.check_call_arity(target, args.count as u32, &func_name);
                }
                self.check_reg(*dst, max_reg, &func_name);
                self.check_reg_range(*args, max_reg, &func_name);
            }
            Instruction::CallG {
                dst,
                func_id,
                type_args,
                args,
            } => {
                if let Some(target) = self.call_target(*func_id, function_count) {
                    self.check_call_arity(target, args.count as u32, &func_name);
                }
                self.check_reg(*dst, max_reg, &func_name);
                self.validate_call_witnesses(type_args, func);
                self.check_reg_range(*args, max_reg, &func_name);
            }
            Instruction::Spawn { dst, func_id, args, lexical_types } => {
                if let Some(target) = self.call_target(*func_id, function_count) {
                    self.check_call_arity(target, u32::from(args.count), &func_name);
                    if self.module.get_function(crate::FunctionId(target))
                        .is_some_and(|function| function.type_params.len() != lexical_types.len())
                    {
                        self.errors.push(VbcError::InvalidInstructionEncoding {
                            offset: instr_start, reason: "spawn witness count differs from target declaration".into(),
                        });
                    }
                }
                if !lexical_types.is_empty() && self.module.header.version_minor < crate::format::WITNESSED_SPAWN_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start, reason: "deferred spawn witnesses require VBC 2.78".into(),
                    });
                }
                self.validate_call_witnesses(lexical_types, func);
                self.check_reg(*dst, max_reg, &func_name);
                self.check_reg_range(*args, max_reg, &func_name);
            }
            Instruction::TailCall { func_id, args } => {
                if let Some(target) = self.call_target(*func_id, function_count) {
                    self.check_call_arity(target, args.count as u32, &func_name);
                }
                self.check_reg_range(*args, max_reg, &func_name);
            }
            // CallM uses method_id which is a string-id (the bare
            // method name); validate as such.
            Instruction::CallM {
                dst,
                receiver,
                method_id,
                args,
            } => {
                if *method_id >= string_count {
                    self.errors.push(VbcError::InvalidStringId(*method_id));
                }
                self.check_reg(*dst, max_reg, &func_name);
                self.check_reg(*receiver, max_reg, &func_name);
                self.check_reg_range(*args, max_reg, &func_name);
            }
            Instruction::CallV {
                dst,
                vtable_slot: _,
                receiver,
                args,
            } => {
                self.check_reg(*dst, max_reg, &func_name);
                self.check_reg(*receiver, max_reg, &func_name);
                self.check_reg_range(*args, max_reg, &func_name);
            }
            Instruction::CallR { dst, func, argc } => {
                self.check_reg(*dst, max_reg, &func_name);
                if let Err(reg) = RegRange::for_call_r(*func, *argc, max_reg) {
                    self.check_reg(reg, max_reg, &func_name);
                }
            }
            Instruction::CallClosure { dst, closure, args } | Instruction::CallClosureTyped { dst, closure, args, .. } => {
                if let Instruction::CallClosureTyped { type_ref, .. } = instr {
                    self.validate_function_operand(type_ref, func);
                    let signature_supported = if self.module.header.version_minor >= crate::format::WITNESSED_CALLABLE_SIGNATURE_VERSION {
                        crate::mono::witnessed_signature(type_ref)
                    } else {
                        crate::mono::closed_signature(type_ref)
                    };
                    if self.module.header.version_minor < crate::format::TYPED_CALLABLE_VERSION
                        || !signature_supported
                        || !matches!(type_ref, TypeRef::Function { params, .. } if params.len() == usize::from(args.count)) {
                        self.errors.push(VbcError::InvalidInstructionEncoding { offset: instr_start,
                            reason: "typed closure call requires VBC 2.77 and a closed signature of the declared arity, or VBC 2.98 and caller-declared witnesses".into() });
                    }
                }
                self.check_reg(*dst, max_reg, &func_name);
                self.check_reg(*closure, max_reg, &func_name);
                self.check_reg_range(*args, max_reg, &func_name);
            }

            // -----------------------------------------------------------
            // Constant-pool / string-table references.
            // -----------------------------------------------------------
            Instruction::LoadK { dst, const_id } => {
                if *const_id >= constant_count {
                    self.errors.push(VbcError::InvalidConstId(*const_id));
                }
                self.check_reg(*dst, max_reg, &func_name);
            }

            // -----------------------------------------------------------
            // Branch instructions — defer target check to post-walk.
            // -----------------------------------------------------------
            Instruction::Jmp { offset } => {
                let target = (next_offset as i64 + *offset as i64) as u32;
                pending_jumps.push((instr_start as u32, target));
            }
            Instruction::JmpIf { cond, offset } => {
                self.check_reg(*cond, max_reg, &func_name);
                let target = (next_offset as i64 + *offset as i64) as u32;
                pending_jumps.push((instr_start as u32, target));
            }
            Instruction::JmpNot { cond, offset } => {
                self.check_reg(*cond, max_reg, &func_name);
                let target = (next_offset as i64 + *offset as i64) as u32;
                pending_jumps.push((instr_start as u32, target));
            }
            Instruction::JmpCmp {
                op: _,
                a,
                b,
                offset,
            } => {
                self.check_reg(*a, max_reg, &func_name);
                self.check_reg(*b, max_reg, &func_name);
                let target = (next_offset as i64 + *offset as i64) as u32;
                pending_jumps.push((instr_start as u32, target));
            }

            // -----------------------------------------------------------
            // Switch — multiple branch targets (default + per-case).
            // Every offset must land on a known instruction-start
            // boundary inside the function's bytecode region.
            // -----------------------------------------------------------
            Instruction::Switch {
                value,
                default_offset,
                cases,
            } => {
                self.check_reg(*value, max_reg, &func_name);
                let default_target = (next_offset as i64 + *default_offset as i64) as u32;
                pending_jumps.push((instr_start as u32, default_target));
                for (_case_value, case_offset) in cases {
                    let target = (next_offset as i64 + *case_offset as i64) as u32;
                    pending_jumps.push((instr_start as u32, target));
                }
            }

            // -----------------------------------------------------------
            // TryBegin — handler offset is a branch target like Jmp's.
            // Crafted bytecode could land the handler mid-instruction
            // and cause the interpreter to decode arbitrary opcodes
            // when an exception fires.
            // -----------------------------------------------------------
            Instruction::TryBegin { handler_offset } => {
                let target = (next_offset as i64 + *handler_offset as i64) as u32;
                pending_jumps.push((instr_start as u32, target));
            }

            // -----------------------------------------------------------
            // Closure construction — `func_id` references the function
            // table. Every captured-value register must also be in
            // bounds.
            // -----------------------------------------------------------
            Instruction::NewClosure {
                dst,
                func_id,
                captures,
                capture_types,
                lexical_types,
                owns_captures,
            } => {
                if *owns_captures
                    && self.module.header.version_minor < crate::format::OWNED_CLOSURE_ENVIRONMENT_VERSION
                {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start,
                        reason: "owned closure environments require VBC minor 63 or newer".into(),
                    });
                }
                let target = self.call_target(*func_id, function_count)
                    .and_then(|id| self.module.get_function(crate::FunctionId(id)));
                if let Some(target) = target.filter(|t| t.invocation_type_params != 0) {
                    if target.type_params.len().checked_sub(usize::from(target.invocation_type_params)) != Some(lexical_types.len()) {
                        self.errors.push(VbcError::InvalidInstructionEncoding {
                            offset: instr_start, reason: "ranked closure has an incorrect lexical witness count".into(),
                        });
                    }
                    self.validate_call_witnesses(lexical_types, func);
                    if let Some(types) = capture_types {
                        for ty in types.iter().flatten() { self.validate_function_operand(ty, func); }
                    }
                }
                self.check_reg(*dst, max_reg, &func_name);
                for r in captures {
                    self.check_reg(*r, max_reg, &func_name);
                }
                for ty in lexical_types { self.validate_type_ref(ty, 0); }
                if let Some(types) = capture_types {
                    for ty in types.iter().flatten() { self.validate_type_ref(ty, 0); }
                }
            }

            // -----------------------------------------------------------
            // Panic — message_id references the string table.
            // -----------------------------------------------------------
            Instruction::Trap | Instruction::DebugTrap
            | Instruction::Assume { .. } | Instruction::Prefetch { .. } => {
                if self.module.header.version_minor < crate::format::CONTROL_HINTS_VERSION {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start,
                        reason: "control operation requires VBC 2.136 or newer".into(),
                    });
                }
                match instr {
                    Instruction::Assume { cond } => self.check_reg(*cond, max_reg, &func_name),
                    Instruction::Prefetch { addr, locality, .. } => {
                        self.check_reg(*addr, max_reg, &func_name);
                        self.check_reg(*locality, max_reg, &func_name);
                    }
                    _ => {}
                }
            }
            Instruction::PanicValue { message } => self.check_reg(*message, max_reg, &func_name),
            Instruction::Panic { message_id } if *message_id >= string_count => {
                self.errors.push(VbcError::InvalidStringId(*message_id));
            }

            // -----------------------------------------------------------
            // Type-table cross-references — `New` / `NewG` allocate
            // an instance of a type indexed by `type_id`. Built-in
            // type IDs (LIST, MAP, SET, ARRAY, INT, ...) live in a
            // reserved low-numbered range; user types start at
            // `TypeId::FIRST_USER` and go up to `module.types.len()`.
            //

            // We accept any built-in type unconditionally (validated
            // by `TypeId::is_builtin()`); user types must index into
            // the module's type table. Crafted bytecode pointing at
            // a non-existent user type would otherwise surface only
            // when the runtime tried to consult the type's layout.
            // -----------------------------------------------------------
            Instruction::IsType { dst, value, type_id } => {
                self.check_type_operand(*type_id);
                self.check_reg(*dst, max_reg, &func_name);
                self.check_reg(*value, max_reg, &func_name);
            }
            Instruction::New {
                dst,
                type_id,
                field_count: _,
            } => {
                self.check_type_operand(*type_id);
                self.check_reg(*dst, max_reg, &func_name);
            }
            Instruction::NewG {
                dst,
                type_id,
                type_args,
            } => {
                self.check_type_operand(*type_id);
                self.check_reg(*dst, max_reg, &func_name);
                for r in type_args {
                    self.check_reg(*r, max_reg, &func_name);
                }
                if let Err(reason) = self
                    .module
                    .resolve_new_generic_layout(crate::types::TypeId(*type_id), type_args.len())
                {
                    self.errors.push(VbcError::InvalidInstructionEncoding {
                        offset: instr_start,
                        reason: reason.into(),
                    });
                }
            }

            // -----------------------------------------------------------
            // Scalar and basic context operands. Other residual
            // opcodes still rely on their individual interpreter checks.
            _ => {
                if let Some(error) = scalar_operand_error(instr, max_reg, instr_start, func_name) {
                    self.errors.push(error);
                }
            }
        }
    }

    fn check_type_operand(&mut self, id: u32) {
        let tid = TypeId(id);
        if !tid.is_builtin() && !tid.is_semantic_type() && self.module.get_type(tid).is_none() {
            self.errors.push(VbcError::InvalidTypeId(id));
        }
    }

    /// Checks a single register reference against the function's
    /// `register_count`.
    fn check_reg(&mut self, reg: Reg, max: u16, context: &InstructionSite) {
        if reg.0 >= max {
            self.errors.push(VbcError::RegisterOutOfBounds {
                reg: reg.0,
                max,
                context: context.to_string(),
            });
        }
    }

    fn call_target(&mut self, id: u32, function_count: u32) -> Option<u32> {
        if id < function_count { return Some(id); }
        if self.unit == Unit::ArchiveMember
            && id < crate::module::XMOD_CALL_ID_BAND_BASE
            && self
                .module
                .functions
                .iter()
                .enumerate()
                .any(|(index, func)| func.id.0 as usize != index)
        {
            return None;
        }
        match self.call_targets.get(&id) {
            Some(ExternalTarget::Defined(slot)) => Some(*slot),
            Some(ExternalTarget::Imported) => None,
            _ => {
                self.errors.push(VbcError::InvalidFunctionId(id));
                None
            }
        }
    }

    /// Checks a `Call` / `TailCall` / `CallG` instruction's argument
    /// arity matches the target function's declared parameter count.
    ///
    /// Closes round-2 §3.2 (Mismatched arity calls) at the load-time
    /// gate. Pre-fix the interpreter trusted the bytecode and read
    /// `args.count` registers directly, copying them into the new
    /// frame — a hand-crafted module with mismatched arity would
    /// silently corrupt the callee's frame (extra args overwriting
    /// callee locals, missing args reading uninitialised slots).
    /// The codegen layer enforced arity, but only for compiler-
    /// emitted bytecode; this check covers any-source bytecode.
    fn check_call_arity(&mut self, func_id: u32, arg_count: u32, context: &InstructionSite) {
        if let Some(target) = self.module.get_function(crate::FunctionId(func_id)) {
            let expected = target.params.len() as u32;
            if expected != arg_count {
                self.errors.push(VbcError::InvalidInstructionEncoding {
                    offset: 0,
                    reason: format!(
                        "call-arity mismatch in {}: target FunctionId({}) declares \
                         {} parameters, but call site passes {}",
                        context, func_id, expected, arg_count
                    ),
                });
            }
        }
        // If `func_id` is OOR, the in-range check earlier reports
        // `InvalidFunctionId`; the arity check is skipped to avoid
        // double-reporting on the same defect.
    }

    /// Checks a contiguous register range against the function's
    /// `register_count`. `RegRange { start, count }` represents
    /// `[start, start + count)` — every reg in the range must be
    /// in-bounds.
    fn check_reg_range(&mut self, range: RegRange, max: u16, context: &InstructionSite) {
        if range.count == 0 {
            return;
        }
        let last = range.start.0.saturating_add(range.count as u16 - 1);
        if last >= max {
            self.errors.push(VbcError::RegisterOutOfBounds {
                reg: last,
                max,
                context: context.to_string(),
            });
        }
    }

    /// Validates cross-references between sections.
    fn validate_cross_references(&mut self) {
        // Validate specialization entries
        for spec in &self.module.specializations {
            if self.module.get_function(spec.generic_fn).is_none() {
                self.errors
                    .push(VbcError::InvalidFunctionId(spec.generic_fn.0));
            }
            for type_arg in &spec.type_args {
                self.validate_type_ref(type_arg, 0);
            }
        }

        // Validate source map entries
        if let Some(ref source_map) = self.module.source_map {
            for entry in &source_map.entries {
                if entry.bytecode_offset as usize >= self.module.bytecode.len() {
                    // Invalid source map entry (could be a warning)
                }
                if entry.file_idx as usize >= source_map.files.len() {
                    self.errors.push(VbcError::InvalidHeader {
                        field: "source_map_file_idx",
                        offset: 0,
                    });
                }
            }
        }
    }
}

/// Quick validation check (header only).
pub fn validate_header_only(data: &[u8]) -> VbcResult<VbcHeader> {
    if data.len() < HEADER_SIZE {
        return Err(VbcError::eof(0, HEADER_SIZE));
    }

    // Magic
    let magic: [u8; 4] = data[0..4].try_into().unwrap();
    if magic != MAGIC {
        return Err(VbcError::InvalidMagic(magic));
    }

    // Version
    let version_major = u16::from_le_bytes([data[4], data[5]]);
    let version_minor = u16::from_le_bytes([data[6], data[7]]);
    if !crate::format::is_current_version(version_major, version_minor) {
        return Err(VbcError::UnsupportedVersion {
            major: version_major,
            minor: version_minor,
            supported_major: VERSION_MAJOR,
            supported_minor: VERSION_MINOR,
        });
    }

    // Parse remaining header fields
    use crate::deserialize::deserialize_module;
    let module = deserialize_module(data)?;
    Ok(module.header)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::module::VbcModule;

    #[test]
    fn test_validate_empty_module() {
        let module = VbcModule::new("test".to_string());
        assert!(validate_module(&module).is_ok());
    }

    #[test]
    fn test_validate_with_invalid_string_ref() {
        use crate::types::{StringId, TypeDescriptor, TypeKind};

        let mut module = VbcModule::new("test".to_string());

        // Add type with invalid string reference
        let desc = TypeDescriptor {
            name: StringId(999999), // Invalid
            kind: TypeKind::Record,
            ..Default::default()
        };
        module.types.push(desc);

        let result = validate_module(&module);
        assert!(result.is_err());
    }

    #[test]
    fn test_fast_validation() {
        let module = VbcModule::new("test".to_string());
        let options = ValidationOptions::fast();
        assert!(validate_module_with_options(&module, &options).is_ok());
    }

    // =========================================================================
    // Round 1 §3.1 — Hand-crafted bytecode validator (DEFENSE CONFIRMED)
    // =========================================================================
    //

    // Tests pin the load-time bytecode-validation defense. Each test
    // builds a synthetic module whose bytecode encodes a single
    // adversarial instruction and asserts the validator rejects it
    // with the expected typed error variant.

    use crate::FunctionId;
    use crate::bytecode::encode_instruction;
    use crate::instruction::{Instruction, Reg, RegRange};
    use crate::module::FunctionDescriptor;
    use crate::types::StringId;

    /// Build a one-function module whose body is the supplied instruction
    /// followed by a Ret-Unit terminator. `register_count` configures
    /// the function's register file size — used by tests that exercise
    /// register-out-of-bounds.
    fn build_module_with_instr(
        instr: Instruction,
        register_count: u16,
        function_count_hint: usize,
    ) -> VbcModule {
        let mut module = VbcModule::new("rt_3_1".to_string());

        // Pad the function table so callers can reference distinct
        // FunctionId(0)/(N) values.
        for i in 0..function_count_hint.max(1) {
            let mut f = FunctionDescriptor::new(StringId::EMPTY);
            f.id = FunctionId(i as u32);
            f.bytecode_offset = 0;
            f.bytecode_length = 0;
            f.register_count = register_count;
            module.functions.push(f);
        }

        let mut bc = Vec::new();
        encode_instruction(&instr, &mut bc);
        encode_instruction(&Instruction::Ret { value: Reg(0) }, &mut bc);

        // Wire function 0 to point at our crafted bytecode.
        module.functions[0].bytecode_offset = 0;
        module.functions[0].bytecode_length = bc.len() as u32;
        module.bytecode = bc;

        // Sync header counts so the section-count cross-checks pass —
        // the validator catches header/section divergence in
        // `validate_header`, which would mask the per-instruction
        // checks we're trying to exercise.
        module.header.function_table_count = module.functions.len() as u32;
        module.header.type_table_count = module.types.len() as u32;
        module.header.constant_pool_count = module.constants.len() as u32;

        module
    }

    #[test]
    fn call_arguments_can_only_reference_binders_in_the_caller() {
        use crate::types::{TypeParamDescriptor, TypeParamId};
        let parameter = |id| TypeRef::Generic(TypeParamId(id));
        let ranked = |outer| TypeRef::Rank2Function {
            is_async: false,
            type_param_count: 1,
            params: vec![parameter(0)],
            return_type: Box::new(parameter(outer)),
            contexts: Default::default(),
        };
        for dynamic in [true, false] {
            for (argument, allowed) in [
                (parameter(3), true),
                (parameter(0), false),
                (ranked(0), true),
                (ranked(4), true),
                (ranked(3), false),
                (TypeRef::Tuple(vec![parameter(5)]), false),
            ] {
                let instruction = if dynamic {
                    Instruction::SetCallWitness {
                        type_args: vec![argument],
                    }
                } else {
                    Instruction::CallG {
                        dst: Reg(0),
                        func_id: 1,
                        type_args: vec![argument],
                        args: RegRange {
                            start: Reg(0),
                            count: 0,
                        },
                    }
                };
                let mut module = build_module_with_instr(instruction, 2, 2);
                module.functions[0].type_params.push(TypeParamDescriptor {
                    id: TypeParamId(3),
                    ..Default::default()
                });
                let result = validate_module(&module);
                if allowed {
                    result.expect("declared witness");
                } else {
                    assert!(
                        matches!(result, Err(VbcError::InvalidTypeParamId(_))),
                        "{result:?}"
                    );
                }
            }
        }
        let closed = build_module_with_instr(
            Instruction::SetCallWitness {
                type_args: vec![parameter(0)],
            },
            2,
            1,
        );
        assert!(matches!(
            validate_module(&closed),
            Err(VbcError::InvalidTypeParamId(0))
        ));
    }

    #[test]
    fn validator_rejects_call_with_oor_function_id() {
        // Function table has only function id 0; a Call to function 99
        // is hand-crafted bytecode that the codegen pipeline never
        // emits. Validator must reject at load time.
        let oor_call = Instruction::Call {
            dst: Reg(0),
            func_id: 99,
            args: RegRange {
                start: Reg(0),
                count: 0,
            },
        };
        let module = build_module_with_instr(oor_call, 4, 1);
        let err = validate_module(&module).expect_err("must reject");
        match err {
            VbcError::InvalidFunctionId(99) => {}
            VbcError::MultipleErrors(errs)
                if errs
                    .iter()
                    .any(|e| matches!(e, VbcError::InvalidFunctionId(99))) => {}
            other => panic!("expected InvalidFunctionId(99), got: {:?}", other),
        }
    }

    #[test]
    fn validator_rejects_call_with_oob_register() {
        // Function declares register_count = 4; instruction writes to r10.
        let bad_call = Instruction::Call {
            dst: Reg(10),
            func_id: 0,
            args: RegRange {
                start: Reg(0),
                count: 0,
            },
        };
        let module = build_module_with_instr(bad_call, 4, 1);
        let err = validate_module(&module).expect_err("must reject");
        let has_oob = match &err {
            VbcError::RegisterOutOfBounds {
                reg: 10, max: 4, ..
            } => true,
            VbcError::MultipleErrors(errs) => errs.iter().any(|e| {
                matches!(
                    e,
                    VbcError::RegisterOutOfBounds {
                        reg: 10,
                        max: 4,
                        ..
                    }
                )
            }),
            _ => false,
        };
        assert!(
            has_oob,
            "expected RegisterOutOfBounds {{reg:10, max:4}}, got: {:?}",
            err
        );
    }

    #[test]
    fn validator_rejects_jmp_target_past_function_end() {
        // The `Jmp` opcode's `offset` is signed and is in BYTES
        // relative to the PC after reading the opcode + operand.
        // A target of u32::MAX bytes past EOF is comfortably out of
        // range for any reasonable module.
        let bad_jmp = Instruction::Jmp {
            offset: 0x7FFF_FFFF,
        };
        let module = build_module_with_instr(bad_jmp, 4, 1);
        let err = validate_module(&module).expect_err("must reject");
        let has_oob = match &err {
            VbcError::JumpOutOfBounds { .. } => true,
            VbcError::MultipleErrors(errs) => errs
                .iter()
                .any(|e| matches!(e, VbcError::JumpOutOfBounds { .. })),
            _ => false,
        };
        assert!(has_oob, "expected JumpOutOfBounds, got: {:?}", err);
    }

    #[test]
    fn validator_rejects_loadk_with_oor_const_id() {
        // Constant pool is empty; LoadK referencing const id 5 is
        // out-of-range.
        let bad_loadk = Instruction::LoadK {
            dst: Reg(0),
            const_id: 5,
        };
        let module = build_module_with_instr(bad_loadk, 4, 1);
        let err = validate_module(&module).expect_err("must reject");
        let has_const = match &err {
            VbcError::InvalidConstId(5) => true,
            VbcError::MultipleErrors(errs) => errs
                .iter()
                .any(|e| matches!(e, VbcError::InvalidConstId(5))),
            _ => false,
        };
        assert!(has_const, "expected InvalidConstId(5), got: {:?}", err);
    }

    #[test]
    fn validator_accepts_well_formed_module() {
        // Sanity check: a module whose only instruction is `Mov r0, r1`
        // (both regs in-bounds, no func/const references) must pass.
        let good_mov = Instruction::Mov {
            dst: Reg(0),
            src: Reg(1),
        };
        let module = build_module_with_instr(good_mov, 4, 1);
        validate_module(&module).expect("well-formed module must validate");
    }

    #[test]
    fn validator_skip_bytecode_validation_skips_per_instruction_check() {
        // With skip_bytecode_validation=true, an OOR call must NOT be
        // flagged (the option is the trusted-source escape hatch).
        let oor_call = Instruction::Call {
            dst: Reg(0),
            func_id: 99,
            args: RegRange {
                start: Reg(0),
                count: 0,
            },
        };
        let module = build_module_with_instr(oor_call, 4, 1);
        let opts = ValidationOptions {
            skip_hash_check: false,
            skip_bytecode_validation: true,
            max_type_depth: 100,
        };
        validate_module_with_options(&module, &opts)
            .expect("skip flag must bypass bytecode validation");
    }

    #[test]
    fn validator_rejects_new_closure_with_oor_function_id() {
        // Closure body referencing FunctionId(42) in a 1-function
        // module must be rejected at load time.
        let bad_closure = Instruction::NewClosure {
            owns_captures: false,
            lexical_types: Vec::new(),
            dst: Reg(0),
            func_id: 42,
            captures: vec![],
            capture_types: None,
        };
        let module = build_module_with_instr(bad_closure, 4, 1);
        let err = validate_module(&module).expect_err("must reject");
        let has_err = matches!(&err, VbcError::InvalidFunctionId(42))
            || matches!(&err, VbcError::MultipleErrors(errs)
                if errs.iter().any(|e| matches!(e, VbcError::InvalidFunctionId(42))));
        assert!(has_err, "expected InvalidFunctionId(42), got: {:?}", err);
    }

    #[test]
    fn validator_rejects_panic_with_oor_message_id() {
        // Panic referencing string id 999 in a module whose string
        // table only has the module name (id 0) must be rejected.
        let bad_panic = Instruction::Panic { message_id: 999 };
        let module = build_module_with_instr(bad_panic, 4, 1);
        let err = validate_module(&module).expect_err("must reject");
        let has_err = matches!(&err, VbcError::InvalidStringId(999))
            || matches!(&err, VbcError::MultipleErrors(errs)
                if errs.iter().any(|e| matches!(e, VbcError::InvalidStringId(999))));
        assert!(has_err, "expected InvalidStringId(999), got: {:?}", err);
    }

    #[test]
    fn validator_rejects_try_begin_with_handler_past_function_end() {
        // TryBegin's handler_offset is a branch target; landing it
        // far past the function's bytecode region is rejected. The
        // offset of 0x7FFF_FFFF can surface as either:
        //  * `JumpOutOfBounds` — our post-walk boundary check fires
        //  after the byte walk completes, OR
        //  * `InvalidInstructionEncoding` — the trailing Ret can't
        //  decode because the giant signed-varint offset consumed
        //  more bytes than the descriptor's `bytecode_length`
        //  budgeted for.
        // Both rejections satisfy the load-time-defense invariant.
        let bad_try = Instruction::TryBegin {
            handler_offset: 0x7FFF_FFFF,
        };
        let module = build_module_with_instr(bad_try, 4, 1);
        let err = validate_module(&module).expect_err("must reject");
        let any_acceptable = |e: &VbcError| {
            matches!(
                e,
                VbcError::JumpOutOfBounds { .. } | VbcError::InvalidInstructionEncoding { .. }
            )
        };
        let has_err = any_acceptable(&err)
            || matches!(&err, VbcError::MultipleErrors(errs)
                if errs.iter().any(any_acceptable));
        assert!(
            has_err,
            "expected JumpOutOfBounds or InvalidInstructionEncoding for TryBegin, got: {:?}",
            err
        );
    }

    #[test]
    fn validator_rejects_switch_with_case_target_past_function_end() {
        // Switch with one case-offset jumping far past EOF must be
        // rejected — every case offset is validated identically to
        // Jmp's.
        let bad_switch = Instruction::Switch {
            value: Reg(0),
            default_offset: 0,
            cases: vec![(7_u32, 0x7FFF_FFFF_i32)],
        };
        let module = build_module_with_instr(bad_switch, 4, 1);
        let err = validate_module(&module).expect_err("must reject");
        let has_err = matches!(&err, VbcError::JumpOutOfBounds { .. })
            || matches!(&err, VbcError::MultipleErrors(errs)
                if errs.iter().any(|e| matches!(e, VbcError::JumpOutOfBounds { .. })));
        assert!(
            has_err,
            "expected JumpOutOfBounds for Switch case, got: {:?}",
            err
        );
    }

    #[test]
    fn validator_rejects_new_with_oor_user_type_id() {
        // `New { type_id: 9999 }` references a user-type past the
        // type-table end (the test module declares zero user types,
        // so any user-range TypeId is out of range). Built-in
        // TypeIds (< FIRST_USER) are accepted unconditionally.
        let bad_new = Instruction::New {
            dst: Reg(0),
            type_id: 9999,
            field_count: 0,
        };
        let module = build_module_with_instr(bad_new, 4, 1);
        let err = validate_module(&module).expect_err("must reject");
        let has_err = matches!(&err, VbcError::InvalidTypeId(9999))
            || matches!(&err, VbcError::MultipleErrors(errs)
                if errs.iter().any(|e| matches!(e, VbcError::InvalidTypeId(9999))));
        assert!(has_err, "expected InvalidTypeId(9999), got: {:?}", err);
    }

    #[test]
    fn validator_accepts_new_with_builtin_type_id() {
        // Built-in types (TypeId::LIST, MAP, SET, etc. — id < 16)
        // are always valid. Pin this — a regression that lost the
        // is_builtin() short-circuit would flag every `New` against
        // a builtin type. TypeId::INT = 2 is a representative
        // builtin.
        let good_new = Instruction::New {
            dst: Reg(0),
            type_id: 2, // TypeId::INT
            field_count: 0,
        };
        let module = build_module_with_instr(good_new, 4, 1);
        validate_module(&module).expect("New with builtin TypeId must validate cleanly");
    }

    #[test]
    fn validator_rejects_call_with_arity_mismatch() {
        // Hand-crafted bytecode: the target FunctionId(0) declares
        // ZERO parameters (default `FunctionDescriptor`), but the
        // call site passes 3 args. Pre-fix the interpreter would
        // copy 3 values into the callee's frame, corrupting locals
        // beyond the formal parameter region. The validator
        // catches it at load time.
        let mismatch_call = Instruction::Call {
            dst: Reg(0),
            func_id: 0,
            args: RegRange {
                start: Reg(0),
                count: 3,
            },
        };
        let module = build_module_with_instr(mismatch_call, 4, 1);
        let err = validate_module(&module).expect_err("must reject arity mismatch");
        let any_err = |e: &VbcError| {
            matches!(
                e,
                VbcError::InvalidInstructionEncoding { reason, .. }
                    if reason.contains("call-arity mismatch")
            )
        };
        let has_err = any_err(&err)
            || matches!(&err, VbcError::MultipleErrors(errs)
                if errs.iter().any(any_err));
        assert!(
            has_err,
            "expected arity-mismatch InvalidInstructionEncoding, got: {:?}",
            err
        );
    }
}

// =============================================================================
// MakeVariantTyped layout validation (#272 — public surface).
// =============================================================================
//

// Tier 1 (AOT) codegen path uses this from
// `verum_codegen::llvm::instruction::Instruction::MakeVariantTyped`
// arm to validate the (type_id, tag, field_count) tuple at codegen
// time, BEFORE emitting any IR. Pre-#272 the AOT path skipped the
// check entirely while Tier 0 (interpreter) validated via
// `validate_make_variant_typed` at dispatch time — silent
// divergence between the two tiers on layout-mismatched bytecode.
//

// Validating at codegen time (rather than runtime) is correct
// architecturally: every operand of MakeVariantTyped is a compile-
// time constant, so the check is doable without any runtime
// reflection / type-table marshalling. Failure produces a hard
// codegen error matching the Tier 0 panic, ensuring both tiers
// reject the same bytecode for the same reason.

/// Layout validation error for `MakeVariantTyped` (#272).
#[derive(Debug, Clone)]
pub enum VariantLayoutError {
    /// type_id has no descriptor in the module's type table.
    UnknownTypeId {
        /// Type id that has no descriptor in the module's type table.
        type_id: TypeId,
        /// Variant tag the instruction referenced.
        tag: u32,
        /// Field count the instruction tried to emit.
        got_field_count: u32,
    },
    /// type_id is registered but its descriptor has no variant
    /// matching `tag`.
    UnknownTag {
        /// Type id whose descriptor was found.
        type_id: TypeId,
        /// Variant tag that the descriptor does not define.
        tag: u32,
        /// Field count the instruction tried to emit.
        got_field_count: u32,
    },
    /// `(type_id, tag)` resolves to a variant descriptor whose
    /// arity disagrees with the bytecode-encoded `field_count`.
    /// `expected` is the variant's declared arity; `got` is what
    /// the instruction tried to emit.
    FieldCountMismatch {
        /// Type id whose variant arity disagrees with the bytecode.
        type_id: TypeId,
        /// Resolved type name (for diagnostics) — identifies which type's
        /// descriptor disagrees with codegen, so the MakeVariantTyped drift
        /// can be localized to a concrete ADT instead of an opaque type id.
        type_name: String,
        /// Resolved variant name at `tag`.
        variant_name: String,
        /// Variant tag being constructed.
        tag: u32,
        /// Arity declared by the variant descriptor.
        expected: u32,
        /// Field count the instruction tried to emit.
        got: u32,
    },
}

impl std::fmt::Display for VariantLayoutError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            VariantLayoutError::UnknownTypeId {
                type_id,
                tag,
                got_field_count,
            } => write!(
                f,
                "MakeVariantTyped: type_id={:?} has no descriptor in the type \
                 table (tag={}, field_count={}). Codegen emitted a typed-variant \
                 instruction for a type the module doesn't declare.",
                type_id, tag, got_field_count,
            ),
            VariantLayoutError::UnknownTag {
                type_id,
                tag,
                got_field_count,
            } => write!(
                f,
                "MakeVariantTyped: tag={} is not a declared variant of type_id={:?} \
                 (field_count={}). Codegen emitted a tag the type's variant list \
                 doesn't include.",
                tag, type_id, got_field_count,
            ),
            VariantLayoutError::FieldCountMismatch {
                type_id,
                type_name,
                variant_name,
                tag,
                expected,
                got,
            } => write!(
                f,
                "MakeVariantTyped: variant `{}` (tag={}) of `{}` (type_id={:?}) expects \
                 field_count={}, codegen tried to emit field_count={}.",
                variant_name, tag, type_name, type_id, expected, got,
            ),
        }
    }
}

impl std::error::Error for VariantLayoutError {}

/// Compute the expected field count for a variant descriptor.
///
/// Mirrors `verum_vbc::interpreter::dispatch_table::handlers::extended::
/// expected_field_count` (which is private to the interpreter).
/// Kept in sync with that function — they MUST agree on every
/// VariantKind so Tier 0 dispatch validation and Tier 1 codegen
/// validation reject the same tuples.
fn variant_expected_field_count(variant: &crate::types::VariantDescriptor) -> u32 {
    use crate::types::VariantKind;
    match variant.kind {
        VariantKind::Unit => 0,
        VariantKind::Tuple => variant.arity as u32,
        VariantKind::Record => variant.fields.len() as u32,
    }
}

/// Validate a `(type_id, tag, field_count)` tuple at codegen time.
///
/// Returns `Ok(())` when the tuple is consistent with the module's
/// type table. Returns `Err(VariantLayoutError)` on mismatch — the
/// codegen path converts this to a hard `LlvmLoweringError` so the
/// build fails loud rather than emitting IR with a layout bug.
///
/// Builtin-range type ids (`is_builtin()`) bypass the check because
/// they don't carry a `variants` list. This matches the Tier 0
/// validator's behaviour at extended.rs:62.
pub fn validate_variant_layout(
    module: &VbcModule,
    type_id: TypeId,
    tag: u32,
    field_count: u32,
) -> Result<(), VariantLayoutError> {
    if type_id.is_builtin() {
        return Ok(());
    }
    let desc = match module.get_type(type_id) {
        Some(d) => d,
        None => {
            return Err(VariantLayoutError::UnknownTypeId {
                type_id,
                tag,
                got_field_count: field_count,
            });
        }
    };
    let variant = match desc.variants.iter().find(|v| v.tag == tag) {
        Some(v) => v,
        None => {
            return Err(VariantLayoutError::UnknownTag {
                type_id,
                tag,
                got_field_count: field_count,
            });
        }
    };
    let expected = variant_expected_field_count(variant);
    if expected != field_count {
        return Err(VariantLayoutError::FieldCountMismatch {
            type_id,
            type_name: module.get_string(desc.name).unwrap_or("?").to_string(),
            variant_name: module.get_string(variant.name).unwrap_or("?").to_string(),
            tag,
            expected,
            got: field_count,
        });
    }
    Ok(())
}

#[cfg(test)]
mod variant_layout_tests {
    use super::*;
    use crate::types::{StringId, TypeDescriptor, TypeKind, VariantDescriptor, VariantKind};
    use smallvec::SmallVec;

    fn mk_module_with_user_type() -> VbcModule {
        let mut module = VbcModule::default();
        // Register a Maybe-like type at id 0x100 (first non-builtin):
        // None (Unit, arity=0), Some (Tuple, arity=1).
        let mut variants = SmallVec::new();
        variants.push(VariantDescriptor {
            method_dispatch: None,
            name: StringId::EMPTY,
            tag: 0,
            kind: VariantKind::Unit,
            payload: None,
            arity: 0,
            fields: SmallVec::new(),
        });
        variants.push(VariantDescriptor {
            method_dispatch: None,
            name: StringId::EMPTY,
            tag: 1,
            kind: VariantKind::Tuple,
            payload: None,
            arity: 1,
            fields: SmallVec::new(),
        });
        let type_id = TypeId(0x100);
        let desc = TypeDescriptor {
            id: type_id,
            kind: TypeKind::Sum,
            variants,
            ..Default::default()
        };
        module.add_type(desc);
        module
    }

    #[test]
    fn builtin_type_id_bypasses_check() {
        // Pin: builtin ids (< 0x100) skip the lookup — matches the
        // Tier 0 validator's behaviour at extended.rs:62.
        let module = VbcModule::default();
        assert!(validate_variant_layout(&module, TypeId::INT, 0, 0).is_ok());
        assert!(validate_variant_layout(&module, TypeId::BOOL, 0, 0).is_ok());
    }

    #[test]
    fn unknown_type_id_rejected() {
        let module = mk_module_with_user_type();
        let result = validate_variant_layout(&module, TypeId(0x999), 0, 0);
        assert!(matches!(
            result,
            Err(VariantLayoutError::UnknownTypeId { .. })
        ));
    }

    #[test]
    fn unknown_tag_rejected() {
        let module = mk_module_with_user_type();
        // The Maybe-type has tags 0 and 1; tag 99 is invalid.
        let result = validate_variant_layout(&module, TypeId(0x100), 99, 0);
        assert!(matches!(result, Err(VariantLayoutError::UnknownTag { .. })));
    }

    #[test]
    fn field_count_mismatch_rejected() {
        let module = mk_module_with_user_type();
        // Some(arg) is a Tuple with arity=1; emitting field_count=2
        // is a layout bug.
        let result = validate_variant_layout(&module, TypeId(0x100), 1, 2);
        match result {
            Err(VariantLayoutError::FieldCountMismatch { expected, got, .. }) => {
                assert_eq!(expected, 1);
                assert_eq!(got, 2);
            }
            other => panic!("expected FieldCountMismatch, got {:?}", other),
        }
    }

    #[test]
    fn valid_tuple_variant_accepted() {
        let module = mk_module_with_user_type();
        // Some(arg) tuple with arity=1.
        assert!(validate_variant_layout(&module, TypeId(0x100), 1, 1).is_ok());
    }

    #[test]
    fn valid_unit_variant_accepted() {
        let module = mk_module_with_user_type();
        // None unit with arity=0.
        assert!(validate_variant_layout(&module, TypeId(0x100), 0, 0).is_ok());
    }

    #[test]
    fn variant_layout_error_displays_helpfully() {
        // Pin: error message contains the type_id, tag, and
        // field_count so codegen-time failures route through the
        // existing diagnostic machinery with full context.
        let err = VariantLayoutError::FieldCountMismatch {
            type_id: TypeId(0x100),
            type_name: "TestSum".to_string(),
            variant_name: "Some".to_string(),
            tag: 1,
            expected: 1,
            got: 2,
        };
        let msg = err.to_string();
        assert!(msg.contains("MakeVariantTyped"), "got: {}", msg);
        assert!(msg.contains("field_count=1"), "got: {}", msg);
        assert!(msg.contains("field_count=2"), "got: {}", msg);
    }
}
