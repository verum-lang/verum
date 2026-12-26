//! Evidence for an owned destructive read, derived from selected VBC.
//! Both direct and forwarded calls are closed over the archive. A forwarded
//! read needs its exact direct callee, even after a sidecar round trip.
use super::{CoreMetadata, TypeDescriptorKind, nominal_declaring_key};
use verum_ast::{FunctionDecl, FunctionParamKind};
use verum_common::{List, Map, OrderedMap, Set, Text};
use verum_vbc::{
    CbgrTier, FunctionDescriptor, FunctionId, Instruction, Mutability, Reg, StringId,
    TypeDescriptor, TypeId, TypeKind, TypeParamId, TypeRef, VariantKind, VbcModule,
    bytecode::{decode_instruction, decode_instructions},
    encoding::{decode_record_field_projection, decode_reg},
    instruction::{CbgrSubOpcode, MemSubOpcode},
};

#[path = "core_metadata_constructor.rs"]
mod constructor;
#[path = "core_metadata_lending.rs"]
mod lending;
#[path = "core_metadata_projection.rs"]
mod projection;
pub(crate) use projection::FieldAccess;
pub use projection::{ProjectionArchive, ReceiverProjection};

type Site = (Text, u32, u32, u32);

fn site(owner: &Text, signature: &FunctionDecl) -> Site {
    let s = signature.span;
    (owner.clone(), s.file_id.raw(), s.start, s.end)
}

fn ordinary(signature: &FunctionDecl) -> bool {
    signature.body.is_none()
        && !signature.is_async
        && !signature.is_unsafe
        && !signature.is_meta
        && !signature.is_generator
        && !signature.is_variadic
        && signature.extern_abi.is_none()
        && signature.std_attr.is_none()
        && signature.contexts.is_empty()
        && signature.ensures.is_empty()
        && signature.requires.is_empty()
        && !signature.span.is_empty()
        && !signature.span.file_id.is_dummy()
}

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize, PartialEq)]
struct Definition {
    name: Text,
    owner: Text,
    #[serde(with = "super::source_signature_wire")]
    signature: Option<std::sync::Arc<FunctionDecl>>,
}

impl Definition {
    fn selected(module: &VbcModule, f: &FunctionDescriptor) -> Option<Self> {
        let owner = verum_vbc::module::declaration_origin(&module.name, f.origin_module, |i| {
            module.get_string(i)
        })
        .ok()?;
        Some(Self {
            name: module.get_string(f.name)?.into(),
            owner: owner.into(),
            signature: Some(f.source_signature.as_ref()?.clone()),
        })
    }

    fn key(&self) -> Option<Site> {
        Some(site(&self.owner, self.signature.as_ref()?))
    }

    fn matches_header<M: crate::core_metadata_index::MetadataLookup>(
        &self,
        meta: &M,
        parent: Option<&Text>,
    ) -> bool {
        let Some(decl) = meta.md_function(self.name.as_str()) else {
            return false;
        };
        let Some(signature) = &self.signature else {
            return false;
        };
        decl.name == self.name
            && decl.source_signature == self.signature
            && decl.parent_type.as_ref() == parent
            && decl
                .origin_module_path
                .as_ref()
                .unwrap_or(&decl.module_path)
                == &self.owner
            && !decl.is_async
            && !decl.is_const
            && !decl.is_unsafe
            && decl.contexts.is_empty()
            && ordinary(signature)
            && decl.params.len() == signature.params.len()
    }

    fn matches<M: crate::core_metadata_index::MetadataLookup>(
        &self,
        meta: &M,
        parent: Option<&Text>,
    ) -> bool {
        let Some(signature) = &self.signature else {
            return false;
        };
        self.matches_header(meta, parent)
            && if parent.is_some() {
                matches!(signature.params.as_slice(),[p] if matches!(p.kind,FunctionParamKind::SelfRefMut))
            } else {
                signature.params.len() == 2 && !signature.is_method()
            }
    }
}

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct ReceiverExchange {
    method: Definition,
    receiver: Text,
    slot: Text,
    transfer: Transfer,
}
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
enum Transfer {
    Direct {
        empty_case: Text,
        replacement: Definition,
    },
    Field {
        field: Text,
        callee: Definition,
    },
}

impl ReceiverExchange {
    fn dependency(&self) -> &Definition {
        match &self.transfer {
            Transfer::Direct { replacement, .. } => replacement,
            Transfer::Field { callee, .. } => callee,
        }
    }

    fn declared<M: crate::core_metadata_index::MetadataLookup>(&self, meta: &M) -> bool {
        let Some(parent) = meta.md_type(self.receiver.as_str()) else {
            return false;
        };
        let Some(slot) = meta.md_type(self.slot.as_str()) else {
            return false;
        };
        self.method.matches(meta, Some(&self.receiver))
            && nominal_declaring_key(parent) == self.receiver
            && nominal_declaring_key(slot) == self.slot
    }

    fn matches_direct<M: crate::core_metadata_index::MetadataLookup>(&self, meta: &M) -> bool {
        let Transfer::Direct {
            empty_case,
            replacement,
        } = &self.transfer
        else {
            return false;
        };
        let Some(slot) = meta.md_type(self.slot.as_str()) else {
            return false;
        };
        let TypeDescriptorKind::Variant { cases } = &slot.kind else {
            return false;
        };
        let mut selected = cases.iter().filter(|case| &case.name == empty_case);
        self.receiver == self.slot
            && self.declared(meta)
            && replacement.matches(meta, None)
            && selected.next().is_some_and(|case| case.payload.is_none())
            && selected.next().is_none()
    }

    fn matches<M: crate::core_metadata_index::MetadataLookup>(&self, meta: &M) -> bool {
        let Transfer::Field { field, callee } = &self.transfer else {
            return self.matches_direct(meta);
        };
        let Some(key) = callee.key() else {
            return false;
        };
        let Some(direct) = meta.md_receiver_exchange(&key) else {
            return false;
        };
        let Some(parent) = meta.md_type(self.receiver.as_str()) else {
            return false;
        };
        let TypeDescriptorKind::Record { fields } = &parent.kind else {
            return false;
        };
        self.declared(meta)
            && matches!(fields.as_slice(),[declared] if &declared.name==field)
            && direct.method == *callee
            && direct.slot == self.slot
            && direct.matches_direct(meta)
    }
}

fn checked_receiver_exchange_impl<'a, M: crate::core_metadata_index::MetadataLookup>(
    meta: &'a M,
    owner: &Text,
    method: &FunctionDecl,
    parent: &Text,
    slot: &Text,
) -> Option<Option<&'a Text>> {
    let row = meta.md_receiver_exchange(&site(owner, method))?;
    if &row.receiver != parent
        || &row.slot != slot
        || &row.method.owner != owner
        || row.method.signature.as_deref() != Some(method)
        || !row.matches(meta)
    {
        return None;
    }
    Some(match &row.transfer {
        Transfer::Direct { .. } => None,
        Transfer::Field { field, .. } => Some(field),
    })
}

impl CoreMetadata {
    pub(crate) fn checked_receiver_exchange(
        &self,
        owner: &Text,
        method: &FunctionDecl,
        parent: &Text,
        slot: &Text,
    ) -> Option<Option<&Text>> {
        checked_receiver_exchange_impl(self, owner, method, parent, slot)
    }

    pub(super) fn validate_receiver_exchanges(&self) -> Result<(), Text> {
        if self.receiver_exchanges.is_empty() && self.receiver_projections.is_empty() {
            return Ok(());
        }
        let mut sites = Map::new();
        for (key, row) in &self.receiver_exchanges {
            if row.method.key().as_ref() != Some(key) || !row.matches(self) {
                return Err(format!(
                    "invalid receiver exchange declaration for {}",
                    row.method.name
                )
                .into());
            }
            for decl in [&row.method, row.dependency()] {
                if let Some(key) = decl.key() {
                    sites.insert(key, &decl.name);
                }
            }
        }
        for (key, row) in &self.receiver_projections {
            if row.method.key().as_ref() != Some(key) || !row.matches(self) {
                return Err(format!("invalid receiver projection for {}", row.method.name).into());
            }
            for decl in row.definitions() {
                let key = decl
                    .key()
                    .ok_or_else(|| Text::from("missing projection source signature"))?;
                if sites
                    .insert(key, &decl.name)
                    .is_some_and(|old| old != &decl.name)
                {
                    return Err("ambiguous receiver projection declaration".into());
                }
            }
        }
        // The canonical entry owns its source span. A second entry under
        // another linkage cannot inherit the same declaration's proof.
        for (name, decl) in &self.functions {
            if name == &decl.name
                && let Some(sig) = &decl.source_signature
            {
                let owner = decl
                    .origin_module_path
                    .as_ref()
                    .unwrap_or(&decl.module_path);
                if sites
                    .get(&site(owner, sig))
                    .is_some_and(|selected| *selected != name)
                {
                    return Err(
                        format!("ambiguous receiver exchange declaration for {name}").into(),
                    );
                }
            }
        }
        Ok(())
    }
}

/// Values used while proving the selected two-argument exchange. An empty
/// structural sum can be copied or dropped without running user code.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Value {
    Field,
    Slot,
    Empty,
    Unit,
    Old,
    Scalar,
}

fn code<'a>(module: &'a VbcModule, f: &FunctionDescriptor) -> Option<&'a [u8]> {
    if f.semantic_return.as_ref() != Some(&f.return_type) {
        return None;
    }
    body_bytes(module, f)
}

// A lending method has a semantic reference result and an erased ABI result.
// Callers must validate both result descriptors before interpreting these bytes.
fn body_bytes<'a>(module: &'a VbcModule, f: &FunctionDescriptor) -> Option<&'a [u8]> {
    let signature = f.source_signature.as_ref()?;
    let identity = f.declaration_identity.as_ref()?;
    if !f.has_source_body
        || !f.has_definition()
        || f.bytecode_length > 512
        || f.register_count > 64
        || f.register_count < u16::try_from(f.params.len()).ok()?
        || f.suspend_point_count != 0
        || f.closure_capture_count.is_some()
        || f.is_const
        || f.is_generator
        || !f.contexts.is_empty()
        || f.properties
            .intersects(verum_vbc::PropertySet::ASYNC | verum_vbc::PropertySet::GENERATOR)
        || identity.lexical_parent.is_some()
        || module.get_string(identity.source_name)? != signature.name.name.as_str()
        || !ordinary(signature)
        || f.semantic_params.as_ref()?.len() != f.params.len()
        || signature.params.len() != f.params.len()
    {
        return None;
    }
    let start = f.bytecode_offset as usize;
    module
        .bytecode
        .get(start..start.checked_add(f.bytecode_length as usize)?)
}
fn exclusive(inner: &TypeRef, ty: &TypeRef) -> bool {
    matches!(ty,TypeRef::Reference{inner:t,mutability:Mutability::Mutable,tier:CbgrTier::Tier0} if t.as_ref()==inner)
}

fn local_slot_exchange(module: &VbcModule, f: &FunctionDescriptor) -> Option<()> {
    use Instruction::*;
    let g = TypeRef::Generic(TypeParamId(0));
    let [Some(slot), Some(incoming)] = f.semantic_params.as_ref()?.as_slice() else {
        return None;
    };
    if !matches!(f.type_params.as_slice(),[p] if p.id==TypeParamId(0))
        || f.parent_type.is_some()
        || f.source_receiver.is_some()
        || f.return_type != g
        || *incoming != g
        || !exclusive(&g, slot)
    {
        return None;
    }
    let bytes = code(module, f)?;
    let mut boundaries = Set::new();
    let mut pos = 0;
    while pos < bytes.len() {
        if !boundaries.insert(pos) {
            return None;
        }
        decode_instruction(bytes, &mut pos).ok()?;
    }
    let mut regs = List::from_iter((0..f.register_count).map(|_| None));
    *regs.get_mut(0)? = Some(Value::Slot);
    *regs.get_mut(1)? = Some(Value::Empty);
    let mut pending = List::from_single((0, regs, false, false));
    let mut fuel = 128usize;
    let mut returned = false;
    while let Some((mut pc, mut regs, mut written, mut protected)) = pending.pop() {
        loop {
            fuel = fuel.checked_sub(1)?;
            let op = decode_instruction(bytes, &mut pc).ok()?;
            let target = |delta: i32| {
                let next = pc.checked_add_signed(delta as isize)?;
                (next >= pc && boundaries.contains(&next)).then_some(next)
            };
            let read = |reg: Reg| regs.get(usize::from(reg.0)).copied().flatten();
            let (dst, value) = match op {
                TypeResource { dst, type_ref } if type_ref == g => (dst, Value::Scalar),
                LoadI { dst, .. } => (dst, Value::Scalar),
                CmpI { dst, a, b, .. }
                    if read(a)? == Value::Scalar && read(b)? == Value::Scalar =>
                {
                    (dst, Value::Scalar)
                }
                Assert { cond, .. } if read(cond)? == Value::Scalar => continue,
                Jmp { offset } => {
                    pc = target(offset)?;
                    continue;
                }
                JmpIf { cond, offset } if read(cond)? == Value::Scalar => {
                    pending.push((target(offset)?, regs.clone(), written, protected));
                    continue;
                }
                TryBegin { handler_offset }
                    if !protected
                        && !written
                        && matches!(read(Reg(1))?, Value::Empty | Value::Unit) =>
                {
                    // An unwind path must rethrow without performing a call or
                    // writing through an alias, even if the old slot was moved.
                    let handler = decode_instructions(&bytes[target(handler_offset)?..]).ok()?;
                    if !matches!(handler.as_slice(), [DropTyped{src:Reg(1),type_ref},RethrowException] if type_ref==&g)
                    {
                        return None;
                    }
                    protected = true;
                    continue;
                }
                TryEnd if protected => {
                    protected = false;
                    continue;
                }
                Mov { dst, src } => (dst, read(src)?),
                LoadUnit { dst } => (dst, Value::Unit),
                CloneTyped { dst, src, type_ref }
                    if type_ref == g && read(src)? == Value::Empty =>
                {
                    (dst, Value::Empty)
                }
                DropTyped { src, type_ref }
                    if type_ref == g && matches!(read(src)?, Value::Empty | Value::Unit) =>
                {
                    *regs.get_mut(usize::from(src.0))? = Some(Value::Unit);
                    continue;
                }
                MemExtended { sub_op, operands }
                    if !written && sub_op == MemSubOpcode::Replace as u8 =>
                {
                    let mut p = 0;
                    let dst = decode_reg(&operands, &mut p).ok()?;
                    let dest = decode_reg(&operands, &mut p).ok()?;
                    let input = decode_reg(&operands, &mut p).ok()?;
                    if p != operands.len()
                        || p != 3
                        || read(dest)? != Value::Slot
                        || read(input)? != Value::Empty
                    {
                        return None;
                    }
                    written = true;
                    (dst, Value::Old)
                }
                Ret { value } if !protected && written && read(value)? == Value::Old => {
                    returned = true;
                    break;
                }
                _ => return None,
            };
            if protected && dst == Reg(1) && !matches!(value, Value::Empty | Value::Unit) {
                return None;
            }
            *regs.get_mut(usize::from(dst.0))? = Some(value);
        }
    }
    returned.then_some(())
}

/// Arbitrary incoming values need stronger evidence than an empty sum. The
/// existing slot proof checks both paths, all register reads, the single write
/// and return of the old payload. Additionally require the checked generic
/// handoff emitted by emit_generic_value_handoff and its owned-parameter exits.
/// No other cleanup, call, branch, or duplicated move is admitted.
fn owned_slot_exchange(module: &VbcModule, f: &FunctionDescriptor) -> Option<()> {
    use Instruction::*;
    use verum_common::{
        ResourceDiscipline,
        value_use::{ValueUseOperation, ValueUseSite},
    };
    use verum_vbc::instruction::CompareOp;

    local_slot_exchange(module, f)?;
    let identity = f.source_definition.as_ref()?;
    if !f.owned_value_parameters
        || !f.is_generic
        || f.invocation_type_params != 0
        || f.instructions.is_some()
        || f.intrinsic_name.is_some()
        || identity.version != verum_ast::source_definition::VERSION
        || identity.implementation_scope.is_some()
    {
        return None;
    }
    let mut ops = decode_instructions(code(module, f)?).ok()?;
    // The slot proof validated wire destinations. Compare the canonical body
    // and signature with the producer's seals before reading its use site.
    verum_vbc::bytecode::jump_offsets_to_instr_indices(&mut ops);
    let plan = f.value_uses.as_ref()?;
    let [usage] = plan.uses.as_slice() else {
        return None;
    };
    let generic = TypeRef::Generic(TypeParamId(0));
    if !plan.matches_body(&ops)
        || !plan.matches_signature(f)
        || usage.operand != Reg(1)
        || usage.instruction != 11
        || usage.declaration_type.as_ref() != Some(&generic)
        || usage.event.site != ValueUseSite::Local
        || usage.event.operation != ValueUseOperation::Unknown
        || usage.event.destination.is_some()
    {
        return None;
    }
    // Offsets are now relative instruction indices. The unknown case must
    // trap, the unrestricted arm alone may clone, and both exits must drop
    // only the input register (cleared on the transfer arm).
    let [
        TryBegin { handler_offset: 17 },
        TypeResource { dst: mode, .. },
        LoadI {
            dst: zero,
            value: unknown,
        },
        CmpI {
            op: CompareOp::Ne,
            dst: known,
            a: tag,
            b: threshold,
        },
        Assert { cond: check, .. },
        LoadI {
            dst: one,
            value: unrestricted,
        },
        CmpI {
            op: CompareOp::Eq,
            dst: copy,
            a: resource,
            b: expected,
        },
        JmpIf {
            cond: branch,
            offset: 4,
        },
        Mov {
            dst: moved,
            src: Reg(1),
        },
        LoadUnit { dst: Reg(1) },
        Jmp { offset: 2 },
        CloneTyped {
            dst: cloned,
            src: Reg(1),
            ..
        },
        MemExtended { operands, .. },
        Mov {
            dst: result,
            src: old,
        },
        DropTyped { src: Reg(1), .. },
        TryEnd,
        Ret { value },
        DropTyped { src: Reg(1), .. },
        RethrowException,
    ] = ops.as_slice()
    else {
        return None;
    };
    let [output, 0, input] = operands.as_slice() else {
        return None;
    };
    (*unknown == ResourceDiscipline::Unknown as i64
        && *unrestricted == ResourceDiscipline::Unrestricted as i64
        && tag == mode
        && threshold == zero
        && check == known
        && resource == mode
        && expected == one
        && copy == branch
        && mode != zero
        && mode != known
        && mode != one
        && moved == cloned
        && moved.0 == u16::from(*input)
        && old.0 == u16::from(*output)
        && result == value
        && old != moved)
        .then_some(())
}

fn replay_owned_slot_exchange_impl<M: crate::core_metadata_index::MetadataLookup>(
    meta: &M,
    name: &Text,
) -> Option<()> {
    let decl = meta.md_function(name.as_str())?;
    let signature = decl.source_signature.as_ref()?;
    let [binder] = signature.generics.as_slice() else {
        return None;
    };
    let verum_ast::ty::GenericParamKind::Type {
        name: formal,
        bounds,
        default: None,
    } = &binder.kind
    else {
        return None;
    };
    let [generic] = decl.generic_params.as_slice() else {
        return None;
    };
    let [slot, value] = decl.params.as_slice() else {
        return None;
    };
    if meta.md_version() != super::CORE_METADATA_VERSION
        || binder.is_implicit
        || !bounds.is_empty()
        || generic.name != formal.name
        || generic.pid != Some(0)
        || !generic.bounds.is_empty()
        || !generic.type_bounds.is_empty()
        || generic.default.is_some()
        || !decl.impl_generic_names.is_empty()
        || decl.intrinsic_id.is_some()
        || decl.explicit_type_param_ids.as_deref() != Some(&[Some(0)][..])
        || slot.ty != "&mut __generic_0"
        || value.ty != "__generic_0"
        || decl.return_type != value.ty
        || slot.declared_ty.as_str().strip_prefix("&mut ") != Some(formal.as_str())
        || value.declared_ty != formal.name
        || slot.name == value.name
    {
        return None;
    }
    // A second canonical symbol may not claim the same source site.
    let owner = decl
        .origin_module_path
        .as_ref()
        .unwrap_or(&decl.module_path);
    if meta.md_has_other_function_matching(owner.as_str(), |key, other| {
        key != name
            && key == &other.name
            && other
                .origin_module_path
                .as_ref()
                .unwrap_or(&other.module_path)
                == owner
            && other
                .source_signature
                .as_ref()
                .is_some_and(|sig| sig.span == signature.span)
    }) {
        return None;
    }
    let module = meta.md_paired_member(meta.md_runtime_archive()?, &decl.module_path)?;
    let mut targets = module
        .functions
        .iter()
        .enumerate()
        .filter(|(_, f)| module.get_string(f.name) == Some(name.as_str()));
    let (index, f) = targets.next()?;
    let [param] = f.type_params.as_slice() else {
        return None;
    };
    let [dest, src] = f.params.as_slice() else {
        return None;
    };
    let generic = TypeRef::Generic(TypeParamId(0));
    // ABI slots erase exclusivity. local_slot_exchange requires the
    // actual semantic parameter to be a mutable tier-zero reference.
    let abi_reference = matches!(&dest.type_ref, TypeRef::Reference {inner, tier: CbgrTier::Tier0,..} if inner.as_ref()==&generic);
    if targets.next().is_some()
        || f.id.0 as usize != index
        || !Definition::selected(&module, f)?.matches(meta, None)
            || module
                .function_variants
                .iter()
                .any(|v| v.function_id == f.id)
            || module.get_string(param.name)? != formal.as_str()
            || !param.bounds.is_empty()
            || !param.type_bounds.is_empty()
            || param.default.is_some()
            || src.type_ref != generic
            || !abi_reference
        {
            return None;
        }
        for ((source, row), abi) in signature
            .params
            .iter()
            .zip(decl.params.iter())
            .zip(f.params.iter())
        {
            let FunctionParamKind::Regular {
                pattern,
                default_value: None,
                ..
            } = &source.kind
            else {
                return None;
            };
            let verum_ast::PatternKind::Ident {
                by_ref: false,
                mutable: false,
                name,
                subpattern: None,
            } = &pattern.kind
            else {
                return None;
            };
            if !source.attributes.is_empty()
                || row.name != name.name
                || row.has_default
                || row.default_literal.is_some()
                || module.get_string(abi.name)? != name.as_str()
                || abi.is_mut
                || abi.default.is_some()
            {
                return None;
            }
        }
        owned_slot_exchange(&module, f)
}

impl CoreMetadata {
    /// Replay only the definition selected by the mounted declaration. A
    /// sidecar, including one with a matching signature, grants no authority
    /// without the paired, validated executable member.
    pub(crate) fn replay_owned_slot_exchange(&self, name: &Text) -> Option<()> {
        replay_owned_slot_exchange_impl(self, name)
    }
}

impl crate::core_metadata_index::CoreMetadataIndex {
    pub(crate) fn checked_receiver_exchange(
        &self,
        owner: &Text,
        method: &FunctionDecl,
        parent: &Text,
        slot: &Text,
    ) -> Option<Option<&Text>> {
        checked_receiver_exchange_impl(self, owner, method, parent, slot)
    }

    pub(crate) fn replay_owned_slot_exchange(&self, name: &Text) -> Option<()> {
        replay_owned_slot_exchange_impl(self, name)
    }
}

fn nominal(module: &VbcModule, ty: &TypeDescriptor) -> Option<Text> {
    let owner = verum_vbc::module::declaration_origin(&module.name, ty.origin_module, |i| {
        module.get_string(i)
    })
    .ok()?;
    Some(verum_vbc::module::qualify_module_name(owner, module.get_string(ty.name)?).into())
}
fn formals(ty: &TypeRef) -> Option<(TypeId, &[TypeRef])> {
    let TypeRef::Instantiated { base, args } = ty else {
        return None;
    };
    matches!(args.as_slice(), [TypeRef::Generic(TypeParamId(0))]).then_some((*base, args))
}
fn method<'a>(
    module: &'a VbcModule,
    f: &'a FunctionDescriptor,
) -> Option<(&'a TypeDescriptor, &'a TypeDescriptor, &'a [TypeRef])> {
    let [Some(reference)] = f.semantic_params.as_ref()?.as_slice() else {
        return None;
    };
    let receiver = f.source_receiver.as_ref()?;
    let (parent, parameters) = formals(receiver)?;
    let (result, _) = formals(&f.return_type)?;
    if !matches!(f.type_params.as_slice(),[p] if p.id==TypeParamId(0))
        || Some(parent) != f.parent_type
        || !exclusive(receiver, reference)
        || !matches!(f.source_signature.as_ref()?.params.as_slice(),[p] if matches!(p.kind,verum_ast::FunctionParamKind::SelfRefMut))
    {
        return None;
    }
    let owner = module.get_type(parent)?;
    let sum = module.get_type(result)?;
    if owner.id != parent
        || sum.id != result
        || !matches!(owner.type_params.as_slice(),[p] if p.id==TypeParamId(0))
        || !matches!(sum.type_params.as_slice(),[p] if p.id==TypeParamId(0))
        || sum.kind != TypeKind::Sum
        || sum.drop_fn.is_some()
        || sum.resource_discipline != verum_common::ResourceDiscipline::Unrestricted
    {
        return None;
    }
    Some((owner, sum, parameters))
}

/// Prove one of the two source rules. Moves may rename a temporary; the
/// receiver, field, exchange inputs and returned register must still agree.
fn transfer(
    module: &VbcModule,
    f: &FunctionDescriptor,
    parent: &TypeDescriptor,
    sum: &TypeDescriptor,
    parameters: &[TypeRef],
) -> Option<Transfer> {
    use Instruction::*;
    let code = decode_instructions(code(module, f)?).ok()?;
    let mut registers = List::from_iter((0..f.register_count).map(|_| None));
    *registers.get_mut(0)? = Some(Value::Slot);
    let mut witness = false;
    let mut transfer = None;
    let mut field = None;
    let mut empty = None;
    for (i, op) in code.iter().enumerate() {
        let get = |reg: Reg| registers.get(usize::from(reg.0)).copied().flatten();
        let (dst, value) = match op {
            Mov { dst, src } if !witness => (*dst, get(*src)?),
            CbgrExtended { sub_op, operands }
                if field.is_none()
                    && !witness
                    && transfer.is_none()
                    && empty.is_none()
                    && *sub_op == CbgrSubOpcode::RefField as u8 =>
            {
                let mut cursor = 0;
                let ([dst, receiver], index) =
                    decode_record_field_projection(operands, &mut cursor).ok()?;
                let declared = parent.fields.get(index as usize)?;
                if cursor != operands.len()
                    || cursor != 3
                    || get(receiver)? != Value::Slot
                    || parent.kind != TypeKind::Record
                    || parent.fields.len() != 1
                    || declared.declaration_type.as_ref() != Some(&f.return_type)
                    || declared.type_ref != f.return_type
                {
                    return None;
                }
                field = Some(Text::from(module.get_string(declared.name)?));
                (dst, Value::Field)
            }
            SetCallWitness { type_args }
                if field.is_some()
                    && !witness
                    && transfer.is_none()
                    && type_args.as_slice() == parameters =>
            {
                witness = true;
                continue;
            }
            CallM {
                receiver,
                args,
                method_id,
                dst,
            } if witness && args.count == 0 && get(*receiver)? == Value::Field => {
                let selector = module.get_string(StringId(*method_id))?;
                let id = module.find_function_by_name(selector)?;
                let target = module.get_function(id)?;
                if target.id != id {
                    return None;
                }
                if !target.has_source_body
                    || !target.has_definition()
                    || module.get_string(target.name)? != selector
                    || target.source_receiver.as_ref() != Some(&f.return_type)
                    || target.return_type != f.return_type
                {
                    return None;
                }
                transfer = Some(Transfer::Field {
                    field: field.take()?,
                    callee: Definition::selected(module, target)?,
                });
                witness = false;
                (*dst, Value::Old)
            }
            MakeVariantTyped {
                dst,
                type_id,
                tag,
                field_count: 0,
            } if !witness
                && field.is_none()
                && empty.is_none()
                && transfer.is_none()
                && parent.id == sum.id
                && *type_id == sum.id.0 =>
            {
                let mut variants = sum.variants.iter().filter(|case| case.tag == *tag);
                let variant = variants.next()?;
                if variants.next().is_some()
                    || variant.kind != VariantKind::Unit
                    || variant.payload.is_some()
                    || !variant.fields.is_empty()
                    || variant.arity != 0
                {
                    return None;
                }
                empty = Some(Text::from(module.get_string(variant.name)?));
                (*dst, Value::Empty)
            }
            CallG {
                func_id,
                type_args,
                args,
                dst,
            } if empty.is_some()
                && transfer.is_none()
                && args.count == 2
                && get(args.start)? == Value::Slot
                && get(Reg(args.start.0.checked_add(1)?))? == Value::Empty
                && type_args.as_slice() == std::slice::from_ref(&f.return_type) =>
            {
                let id = module.resolved_function_id(*func_id);
                let target = module.get_function(id)?;
                if id != FunctionId(*func_id) || target.id != id {
                    return None;
                }
                local_slot_exchange(module, target)?;
                transfer = Some(Transfer::Direct {
                    empty_case: empty.take()?,
                    replacement: Definition::selected(module, target)?,
                });
                (*dst, Value::Old)
            }
            Ret { value } if i + 1 == code.len() && get(*value)? == Value::Old => return transfer,
            _ => return None,
        };
        *registers.get_mut(usize::from(dst.0))? = Some(value);
    }
    None
}

#[derive(Default)]
pub struct ArchiveExchanges {
    seen: Set<Text>,
    repeated: Set<Text>,
    candidates: List<ReceiverExchange>,
    projections: List<ReceiverProjection>,
}

impl ArchiveExchanges {
    /// A definition can invalidate an earlier candidate even when the
    /// additional body does not itself implement an exchange.
    pub fn observe(&mut self, module: &VbcModule) {
        for (index, f) in module.functions.iter().enumerate() {
            if !f.has_source_body || !f.has_definition() {
                continue;
            }
            let Some(name) = module.get_string(f.name).map(Text::from) else {
                continue;
            };
            if !self.seen.insert(name.clone()) {
                self.repeated.insert(name);
                continue;
            }
            if f.id.0 as usize != index {
                continue;
            }
            if let Some(row) = projection::analyze(module, f) {
                self.projections.push(row);
            }
            let Some((parent, sum, parameters)) = method(module, f) else {
                continue;
            };
            let Some(transfer) = transfer(module, f, parent, sum, parameters) else {
                continue;
            };
            let (Some(receiver), Some(slot), Some(method)) = (
                nominal(module, parent),
                nominal(module, sum),
                Definition::selected(module, f),
            ) else {
                continue;
            };
            self.candidates.push(ReceiverExchange {
                method,
                receiver,
                slot,
                transfer,
            });
        }
    }

    /// Merge a per-module `ArchiveExchanges` produced in parallel, preserving
    /// exact cross-module repetition invalidation (T5591).
    pub fn merge(&mut self, other: Self) {
        for name in other.repeated {
            self.repeated.insert(name);
        }
        for name in other.seen {
            if !self.seen.insert(name.clone()) {
                self.repeated.insert(name);
            }
        }
        self.candidates.extend(other.candidates);
        self.projections.extend(other.projections);
    }

    /// Visit the whole archive first. A field transfer can only use a
    /// direct proof admitted in the first pass. No recursive edges.
    pub fn publish(self, meta: &mut CoreMetadata) {
        meta.receiver_exchanges.clear();
        meta.receiver_projections.clear();
        meta.receiver_projection_members.clear();
        if self.candidates.is_empty() && self.projections.is_empty() {
            return;
        }
        let mut pending = Map::new();
        for row in &self.candidates {
            for decl in [&row.method, row.dependency()] {
                if let Some(key) = decl.key() {
                    pending.insert(key, 0u8);
                }
            }
        }
        for row in &self.projections {
            for decl in row.definitions() {
                if let Some(key) = decl.key() {
                    pending.insert(key, 0u8);
                }
            }
        }
        for (name, f) in &meta.functions {
            if name != &f.name {
                continue;
            }
            let Some(sig) = &f.source_signature else {
                continue;
            };
            let key = site(f.origin_module_path.as_ref().unwrap_or(&f.module_path), sig);
            if let Some(count) = pending.get_mut(&key) {
                *count = count.saturating_add(1);
            }
        }
        let unique = |decl: &Definition| {
            !self.repeated.contains(&decl.name)
                && decl.key().is_some_and(|key| pending.get(&key) == Some(&1))
        };
        for row in self.projections {
            if row.definitions().all(unique)
                && row.matches(meta)
                && let Some(key) = row.method.key()
            {
                meta.receiver_projections.insert(key, row);
            }
        }
        for direct in [true, false] {
            for row in &self.candidates {
                if matches!(row.transfer, Transfer::Direct { .. }) != direct
                    || !unique(&row.method)
                    || !unique(row.dependency())
                    || !row.matches(meta)
                {
                    continue;
                }
                if let Some(key) = row.method.key() {
                    meta.receiver_exchanges.insert(key, row.clone());
                }
            }
        }
    }
}
