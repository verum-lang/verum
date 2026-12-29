//! Synchrony of body-free import signatures must be justified by the selected
//! executable. This analysis only proves absence of Async. It never grants
//! purity, permits a dynamic call, or establishes a callable's storage bounds.
use super::{CoreMetadata, FunctionDescriptor};
use verum_ast::{FunctionDecl, FunctionParamKind, Span};
use verum_common::{List, Map, Set, Text};
use verum_vbc::{
    FunctionId, Instruction, TypeRef, VbcModule,
    bytecode::decode_instructions,
    drop_plan::{self, DropPlan},
    instruction::{AtomicRmwOp, CbgrSubOpcode, MemSubOpcode, SyncSubOpcode, SysSubOpcode, SystemSubOpcode},
    types::PropertySet,
};

#[path = "core_metadata_scalar_sum.rs"]
mod scalar_sum;
#[path = "core_metadata_never.rs"]
mod never;
#[path = "core_metadata_slice.rs"]
mod slice;
#[path = "core_metadata_record.rs"]
mod record;
#[path = "core_metadata_storage.rs"]
mod storage;

// The archive's exact-name resolution also handles pre-registered
// imports. Never apply its suffix fallback to synchrony. A missing,
// conflicting or unproved definition must keep the edge open.
fn by_name_edge(id: u32) -> bool {
    use verum_vbc::stub_ranges;
    id != stub_ranges::REMAP_POISON_ID
        && (stub_ranges::is_xmod_name_reference(id)
            || stub_ranges::is_name_resolved_stub_id(id))
}

type Site = (Text, u32, u32, u32);

/// Snapshot of the verified declaration. A fresh signature at a recycled
/// source location cannot silently inherit a proof from a prior definition.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct SynchronousBody {
    name: Text,
    #[serde(with = "super::source_signature_wire")]
    signature: Option<std::sync::Arc<FunctionDecl>>,
}

fn site(owner: &Text, span: Span) -> Site {
    (owner.clone(), span.file_id.raw(), span.start, span.end)
}

fn eligible(source: &FunctionDecl) -> bool {
    source.body.is_none()
        && !source.span.is_empty()
        && !source.span.file_id.is_dummy()
        && !source.is_async
        && !source.is_generator
        && !source.is_meta
        && source.extern_abi.is_none()
        && source.contexts.is_empty()
        && source.std_attr.is_none()
        && source.requires.is_empty()
        && source.ensures.is_empty()
        && !source.params.iter().any(|p| {
            matches!(
                p.kind,
                FunctionParamKind::Regular {
                    default_value: Some(_),
                    ..
                }
            )
        })
}

fn descriptor_site(function: &FunctionDescriptor) -> Option<Site> {
    let source = function.source_signature.as_ref()?;
    if function.is_const || function.is_async || !eligible(source) {
        return None;
    }
    Some(site(
        function
            .origin_module_path
            .as_ref()
            .unwrap_or(&function.module_path),
        source.span,
    ))
}

fn synchronous_definition_lookup<'a, M: crate::core_metadata_index::MetadataLookup>(
    meta: &'a M,
    name: &Text,
) -> Option<&'a FunctionDescriptor> {
    if let Some(direct) = meta.md_function(name.as_str()) {
        return (direct.name == *name).then_some(direct);
    }
    let (prefix, member) = name.rsplit_once('.')?;
    let (owner, receiver) = prefix.rsplit_once('.')?;
    verum_vbc::types::TypeId::from_well_known_scalar_name(receiver)?;
    let key: Text = format!("{receiver}.{member}").into();
    let selected = meta.md_function(key.as_str())?;
    (selected.name == *name
        && selected.parent_type.as_deref() == Some(receiver)
        && selected
            .origin_module_path
            .as_ref()
            .unwrap_or(&selected.module_path)
            .as_str()
            == owner
        && selected.source_signature.as_ref()?.name.name == member)
        .then_some(selected)
}

pub(super) fn checked_synchronous_lookup<M: crate::core_metadata_index::MetadataLookup>(
    meta: &M,
    owner: &Text,
    source: &FunctionDecl,
) -> bool {
    if !eligible(source) {
        return false;
    }
    let key = site(owner, source.span);
    let Some(body) = meta.md_synchronous_body(&key) else {
        return false;
    };
    body.signature.as_deref() == Some(source)
        && synchronous_definition_lookup(meta, &body.name).is_some_and(|f| {
            f.name == body.name
                && f.source_signature == body.signature
                && descriptor_site(f).as_ref() == Some(&key)
        })
}

impl CoreMetadata {
    fn synchronous_definition(&self, name: &Text) -> Option<&FunctionDescriptor> {
        synchronous_definition_lookup(self, name)
    }

    pub(crate) fn checked_synchronous(&self, owner: &Text, source: &FunctionDecl) -> bool {
        checked_synchronous_lookup(self, owner, source)
    }

    pub(super) fn validate_synchronous_bodies(&self) -> Result<(), Text> {
        for (key, body) in &self.synchronous_bodies {
            if !self.synchronous_definition(&body.name).is_some_and(|f| {
                f.name == body.name
                    && f.source_signature == body.signature
                    && descriptor_site(f).as_ref() == Some(key)
            }) {
                return Err(format!("invalid synchronous declaration for {}", body.name).into());
            }
        }
        Ok(())
    }
}

fn import_targets(module: &VbcModule) -> Map<FunctionId, Option<&str>> {
    let mut externals = Map::new();
    for (id, name) in &module.external_function_names {
        let selected = module.get_string(*name);
        if externals.insert(*id, selected).is_some() {
            externals.insert(*id, None);
        }
    }
    externals
}

fn direct_target<'a>(
    module: &'a VbcModule,
    externals: &Map<FunctionId, Option<&'a str>>,
    func_id: u32,
    arity: usize,
) -> Option<&'a str> {
    let id = FunctionId(func_id);
    if by_name_edge(func_id) {
        if module.get_function(id).is_some() {
            return None;
        }
        return externals.get(&id).copied().flatten();
    }
    let selected = module.get_function(id)?;
    if externals.contains_key(&id)
        || selected.id != id
        || !selected.has_source_body
        || !selected.has_definition()
        || selected.params.len() != arity
    {
        return None;
    }
    module.get_string(selected.name)
}

// Proof and diagnostics read exactly the same validated declaration and
// instruction stream. A cached instruction vector is not archive evidence.
fn executable_body<'a>(
    module: &VbcModule,
    f: &'a verum_vbc::FunctionDescriptor,
) -> Option<(&'a std::sync::Arc<FunctionDecl>, List<Instruction>)> {
    if !f.has_source_body || !f.has_definition() {
        return None;
    }
    let signature = f.source_signature.as_ref()?;
    if !eligible(signature)
        || f.properties
            .intersects(PropertySet::ASYNC | PropertySet::GENERATOR)
        || f.is_const
        || f.is_generator
        || !f.contexts.is_empty()
        || f.closure_capture_count.is_some()
        || f.suspend_point_count != 0
        || f.bytecode_length > 4096
    {
        return None;
    }
    let identity = f.declaration_identity.as_ref()?;
    if identity.lexical_parent.is_some()
        || module.get_string(identity.source_name)? != signature.name.name.as_str()
    {
        return None;
    }
    let start = f.bytecode_offset as usize;
    let end = start.checked_add(f.bytecode_length as usize)?;
    let bytes = module.bytecode.get(start..end)?;
    let body = decode_instructions(bytes).ok()?;
    if !matches!(
        body.last(),
        Some(
            Instruction::Ret { .. }
                | Instruction::RetV
                | Instruction::RethrowException
                | Instruction::Panic { .. }
        )
    ) || !body.iter().enumerate().all(|(index, op)| {
        text::valid_operand_shape(f, signature, op)
            || matches!(op, Instruction::RetV)
                && never::dead_unit_return(f, signature, bytes, &body) == Some(index)
    })
    {
        return None;
    }

    Some((signature, body.into()))
}

fn unproved_callback_path_impl<M: crate::core_metadata_index::MetadataLookup>(
    meta: &M,
    owner: &Text,
    signature: &FunctionDecl,
) -> Option<Text> {
    let loader = meta.md_runtime_archive()?;
    let name = verum_common::qualified_name::qualify_module_name(owner, &signature.name.name);
    let selected = synchronous_definition_lookup(meta, &name)?;
    if selected.source_signature.as_deref() != Some(signature)
        || selected
            .origin_module_path
            .as_ref()
            .unwrap_or(&selected.module_path)
            != owner
        || selected.parent_type.is_some()
        || !eligible(signature)
    {
        return None;
    }

    // Inspect only the exact, direct dependencies of a rejected call.
    // Bound the queue, distinct physical members and bytecode per body.
    let mut members = Map::new();
    let mut visited = Set::new();
    let mut queue = List::from_single((name.clone(), name));
    let mut index = 0;
    while index < queue.len() {
        let (key, chain) = queue[index].clone();
        index += 1;
        if !visited.insert(key.clone()) {
            continue;
        }
        let Some(d) = synchronous_definition_lookup(meta, &key) else {
            continue;
        };
        let Some(source) = d.source_signature.as_ref() else {
            continue;
        };
        if !eligible(source)
            || d.is_async
            || d.is_const
            || checked_synchronous_lookup(
                meta,
                d.origin_module_path.as_ref().unwrap_or(&d.module_path),
                source,
            )
        {
            continue;
        }
        if !members.contains_key(&d.module_path) {
            if members.len() >= 4 {
                continue;
            }
            let member = meta.md_paired_member(loader, &d.module_path)?;
            members.insert(d.module_path.clone(), member);
        }
            let module = members.get(&d.module_path)?;
            let mut matching = module
                .functions
                .iter()
                .enumerate()
                .filter(|(_, f)| module.get_string(f.name) == Some(key.as_str()));
            let Some((slot, f)) = matching.next() else {
                continue;
            };
            if matching.next().is_some()
                || f.id.0 as usize != slot
                || f.params.len() != d.params.len()
                || module
                    .function_variants
                    .iter()
                    .any(|v| v.function_id == f.id)
            {
                continue;
            }
            let Some((signature, body)) = executable_body(module, f) else {
                continue;
            };
            if signature != source {
                continue;
            }
            if body.iter().any(|op| {
                matches!(
                    op,
                    Instruction::CallClosure { .. } | Instruction::CallClosureTyped { .. }
                )
            }) {
                return Some(chain);
            }
            let imports = import_targets(module);
            for op in body {
                if queue.len() >= 24 {
                    break;
                }
                let Instruction::Call { func_id, args, .. } = op else {
                    continue;
                };
                let arity = usize::from(args.count);
                let Some(name) = direct_target(module, &imports, func_id, arity) else {
                    continue;
                };
                let next = Text::from(name);
                if !visited.contains(&next)
                    && synchronous_definition_lookup(meta, &next)
                        .is_some_and(|d| d.params.len() == arity)
                {
                    queue.push((next, format!("{chain} -> {name}").into()));
                }
            }
        }
        None
}

impl CoreMetadata {
    /// Explain a failed check only. Do not turn an absent witness or an
    /// incomplete traversal into a positive fact about any callable.
    pub(crate) fn unproved_callback_path(
        &self,
        owner: &Text,
        signature: &FunctionDecl,
    ) -> Option<Text> {
        unproved_callback_path_impl(self, owner, signature)
    }
}

impl crate::core_metadata_index::CoreMetadataIndex {
    pub(crate) fn checked_synchronous(&self, owner: &Text, source: &FunctionDecl) -> bool {
        checked_synchronous_lookup(self, owner, source)
    }

    pub(crate) fn unproved_callback_path(
        &self,
        owner: &Text,
        signature: &FunctionDecl,
    ) -> Option<Text> {
        unproved_callback_path_impl(self, owner, signature)
    }
}

/// One graph per complete archive. No partial result is safe to publish before
/// the last member, as a second definition can make a previously unique edge
/// ambiguous. Cycles without independent evidence remain unproved.
#[derive(Default)]
pub struct ArchiveSynchrony {
    definitions: Map<Text, Option<Observed>>,
}

struct Observed {
    source: std::sync::Arc<FunctionDecl>,
    calls: List<(Text, usize)>,
    storage: List<storage::Owner>,
    projection: Option<verum_common::Heap<slice::Projection>>,
}

impl ArchiveSynchrony {
    pub fn observe(&mut self, module: &VbcModule) {
        let externals = import_targets(module);
        for f in &module.functions {
            let Some(name) = module.get_string(f.name) else {
                continue;
            };
            if !f.has_source_body || !f.has_definition() {
                continue;
            }
            let name = Text::from(name);
            let edges = || {
                let (signature, body) = executable_body(module, f)?;
                let projection = slice::selected(module, f, &body).map(verum_common::Heap::new);
                let mut calls = List::new();
                let mut storage = List::new();
                let prefix = record::checked_prefix(module, f, &body)?;
                for (index, instruction) in body.iter().enumerate().skip(prefix) {
                    if let Instruction::Call { func_id, args, .. } = instruction {
                        let target =
                            direct_target(module, &externals, *func_id, usize::from(args.count))?;
                        calls.push((Text::from(target), usize::from(args.count)));
                    } else if let Instruction::CallG { func_id, .. } = instruction {
                        if !projection.as_ref()?.method() {
                            return None;
                        }
                        let target = direct_target(module, &externals, *func_id, 1)?;
                        calls.push((Text::from(target), 1));
                    } else if let Instruction::Len { dst, arr, type_hint } = instruction {
                        use verum_common::well_known_types::WellKnownType;
                        if *type_hint != WellKnownType::List.len_type_hint()
                            || dst.0 >= f.register_count || arr.0 >= f.register_count
                            || !body.as_slice()[index + 1..].iter().all(|next| {
                                matches!(next, Instruction::Mov { .. } | Instruction::Ret { .. })
                            })
                        {
                            return None;
                        }
                        checked_list_input(module, f, &body.as_slice()[..index], *arr)?;
                    } else if let Instruction::TensorExtended { sub_op, operands } = instruction {
                        verum_vbc::intrinsics::registry::synchronous_tensor_storage(
                            *sub_op, operands, f.register_count,
                        ).then_some(())?;
                    } else if !local_instruction(module, instruction)
                        && !local_register_query(f.register_count, instruction)
                    {
                        storage::collect(module, f.register_count, instruction, &mut storage)?;
                    }
                }
                Some(Observed {
                    source: signature.clone(),
                    calls,
                    storage,
                    projection,
                })
            };
            if self.definitions.insert(name.clone(), edges()).is_some() {
                self.definitions.insert(name, None);
            }
        }
    }

    /// Merge a per-module `ArchiveSynchrony` produced in parallel, preserving
    /// exact duplicate-invalidation semantics (T5591).
    pub fn merge(&mut self, other: Self) {
        for (name, value) in other.definitions {
            if self.definitions.insert(name.clone(), value).is_some() {
                self.definitions.insert(name, None);
            }
        }
    }

    /// Propagate from closed leaves along direct edges in linear worklist
    /// order. No Rust recursion, including on malformed cycles.
    pub fn publish(self, metadata: &mut CoreMetadata) {
        let mut ready = List::new();
        let mut reverse: Map<Text, List<Text>> = Map::new();
        let mut counts = Map::new();
        let mut sites = Map::new();
        let mut conflicts = Set::new();
        for (name, descriptor) in &metadata.functions {
            if (*name == descriptor.name
                || self.definitions.contains_key(&descriptor.name)
                    && metadata
                        .synchronous_definition(&descriptor.name)
                        .is_some_and(|selected| std::ptr::eq(selected, descriptor)))
                && let Some(key) = descriptor_site(descriptor)
                && sites.insert(key.clone(), name).is_some()
            {
                conflicts.insert(key);
            }
        }
        for (name, entry) in &self.definitions {
            let Some(Observed {
                source,
                calls,
                storage,
                projection,
            }) = entry else {
                continue;
            };
            let Some(declaration) = metadata.synchronous_definition(name) else {
                continue;
            };
            if *name != declaration.name
                || declaration.source_signature.as_ref() != Some(source)
                || descriptor_site(declaration).is_none_or(|key| conflicts.contains(&key))
                || projection.as_ref().is_some_and(|proof| proof.method()
                    && !proof.valid_edge(declaration, calls, &self, metadata))
                || !storage.iter().all(|owner| owner.verified(metadata))
                || calls.iter().any(|(target, arity)| {
                    metadata
                        .synchronous_definition(target)
                        .is_none_or(|f| f.params.len() != *arity)
                })
            {
                continue;
            }
            for (target, _) in calls {
                reverse
                    .entry(target.clone())
                    .or_default()
                    .push(name.clone());
            }
            counts.insert(name.clone(), calls.len());
            if calls.is_empty() {
                ready.push(name.clone());
            }
        }
        metadata.synchronous_bodies = Default::default();
        while let Some(name) = ready.pop() {
            let Some(descriptor) = metadata.synchronous_definition(&name) else {
                continue;
            };
            let Some(key) = descriptor_site(descriptor) else {
                continue;
            };
            metadata.synchronous_bodies.insert(
                key,
                SynchronousBody {
                    name: name.clone(),
                    signature: descriptor.source_signature.clone(),
                },
            );
            if let Some(callers) = reverse.remove(&name) {
                for caller in callers {
                    if let Some(count) = counts.get_mut(&caller) {
                        *count -= 1;
                        if *count == 0 {
                            ready.push(caller);
                        }
                    }
                }
            }
        }
    }
}

/// A length hint alone is not storage evidence. Retrace a straight-line
/// projection to an input, then check each field in declaration order.
/// Never infer a list from the method name or reinterpret an erased pointer.
fn checked_list_input(
    module: &VbcModule,
    function: &verum_vbc::FunctionDescriptor,
    prefix: &[Instruction],
    mut source: verum_vbc::Reg,
) -> Option<()> {
    use verum_vbc::source_declaration_integrity::validate_type_descriptor;
    let mut fields = List::new();
    for instruction in prefix.iter().rev() {
        match instruction {
            Instruction::GetF { dst, obj, field_idx } if *dst == source => {
                fields.push(*field_idx);
                source = *obj;
            }
            Instruction::Mov { dst, src } if *dst == source => source = *src,
            _ => return None,
        }
        if source.0 >= function.register_count {
            return None;
        }
    }
    let mut ty = &function.params.get(usize::from(source.0))?.type_ref;
    loop {
        if let TypeRef::Reference { inner, .. } = ty {
            ty = inner;
        }
        let Some(index) = fields.pop() else {
            return matches!(ty, TypeRef::Instantiated { base, args }
                if args.len() == 1 && module.is_list_declaration(*base)).then_some(());
        };
        let id = match ty {
            TypeRef::Concrete(id) => *id,
            TypeRef::Instantiated { base, .. } => *base,
            _ => return None,
        };
        let record = module.get_type(id)?;
        if record.id != id || record.kind != verum_vbc::types::TypeKind::Record {
            return None;
        }
        validate_type_descriptor(record, &module.strings).ok()?;
        let field = record.fields.get(index as usize)?;
        if field.declaration_type.as_ref()? != &field.type_ref {
            if !fields.is_empty() {
                return None;
            }
            return checked_word_list(module, record, index as usize);
        }
        ty = &field.type_ref;
    }
}

/// Len reads only the List header. A pointer-width integer in a field
/// retains its primitive identity in the signature but shares the pointer
/// carrier in the layout. Replay the producer's normalization from the
/// exact source slot. This is never permission to read or copy an element.
fn checked_word_list(
    module: &VbcModule,
    record: &verum_vbc::TypeDescriptor,
    index: usize,
) -> Option<()> {
    use verum_ast::{TypeDeclBody, TypeKind, ty::GenericArg};
    use verum_common::well_known_types::{WellKnownType, type_names::is_pointer_width_integer_type};
    use verum_vbc::TypeId;

    let field = record.fields.get(index)?;
    let TypeRef::Instantiated { base, args } = &field.type_ref else {
        return None;
    };
    if !module.is_list_declaration(*base)
        || !matches!(args.as_slice(), [TypeRef::Concrete(TypeId::PTR)])
    {
        return None;
    }
    let TypeRef::Instantiated { base: owner, args } = field.declaration_type.as_ref()? else {
        return None;
    };
    let TypeDeclBody::Record(fields) = &record.source_declaration.as_ref()?.body else {
        return None;
    };
    let TypeKind::Generic { base: constructor, args: source } = &fields.get(index)?.ty.kind else {
        return None;
    };
    let TypeKind::Path(constructor) = &constructor.kind else {
        return None;
    };
    if !WellKnownType::List.matches(constructor.as_ident()?.name.as_str()) {
        return None;
    }
    let [GenericArg::Type(element)] = source.as_slice() else {
        return None;
    };
    let TypeKind::Path(path) = &element.kind else {
        return None;
    };
    let name = path.as_ident()?.name.as_str();
    (base == owner
        && is_pointer_width_integer_type(name)
        && args.as_slice() == [TypeRef::Concrete(TypeId::PTR.declared_scalar_identity(name))])
    .then_some(())
}

/// These operations cannot call user code in either tier. This says nothing
/// about subsequent calls, writes, destructor dispatch or purity.
fn local_register_query(register_count: u16, instruction: &Instruction) -> bool {
    let (operands, registers) = match instruction {
        Instruction::CbgrExtended { sub_op, operands }
            if matches!(
                CbgrSubOpcode::from_byte(*sub_op),
                Some(CbgrSubOpcode::Unslice | CbgrSubOpcode::SliceLen)
            ) => (operands, 2),
        Instruction::MemExtended { sub_op, operands }
            if MemSubOpcode::from_byte(*sub_op) == Some(MemSubOpcode::PtrIsNull) => (operands, 2),
        Instruction::MemExtended { sub_op, operands }
            if MemSubOpcode::from_byte(*sub_op) == Some(MemSubOpcode::BytesFindByte) =>
        {
            use verum_vbc::intrinsics::registry::{
                CodegenStrategy, INTRINSIC_REGISTRY, InlineSequenceId, IntrinsicCallBound,
                OpcodeType,
            };
            use verum_vbc::TypeId;
            let Some(op) = INTRINSIC_REGISTRY.lookup("bytes_find_byte") else {
                return false;
            };
            if !matches!(op.strategy, CodegenStrategy::InlineSequence(InlineSequenceId::BytesFindByte))
                || op.call_bound() != IntrinsicCallBound::Synchronous
                || !matches!(
                    op.opcode_signature(),
                    Some((
                        [
                            OpcodeType::ByteSlice,
                            OpcodeType::Scalar(TypeId::INT),
                            OpcodeType::Scalar(TypeId::INT),
                            OpcodeType::Scalar(TypeId::BYTE),
                        ],
                        OpcodeType::Scalar(TypeId::INT),
                    ))
                )
            {
                return false;
            }
            (operands, 5)
        }
        Instruction::MemExtended { sub_op, operands }
            if MemSubOpcode::from_byte(*sub_op) == Some(MemSubOpcode::BytesCmp) =>
        {
            use verum_vbc::intrinsics::registry::{
                CodegenStrategy, INTRINSIC_REGISTRY, InlineSequenceId, IntrinsicCallBound,
                OpcodeType,
            };
            use verum_vbc::TypeId;
            let Some(op) = INTRINSIC_REGISTRY.lookup("bytes_cmp") else {
                return false;
            };
            if !matches!(op.strategy, CodegenStrategy::InlineSequence(InlineSequenceId::BytesCmp))
                || op.call_bound() != IntrinsicCallBound::Synchronous
                || !matches!(
                    op.opcode_signature(),
                    Some((
                        [
                            OpcodeType::ByteSlice,
                            OpcodeType::Scalar(TypeId::INT),
                            OpcodeType::Scalar(TypeId::INT),
                            OpcodeType::ByteSlice,
                            OpcodeType::Scalar(TypeId::INT),
                            OpcodeType::Scalar(TypeId::INT),
                        ],
                        OpcodeType::Scalar(TypeId::INT),
                    ))
                )
            {
                return false;
            }
            (operands, 7)
        }
        Instruction::SysExtended { sub_op, operands }
            if matches!(
                SysSubOpcode::from_byte(*sub_op),
                Some(SysSubOpcode::ContextSlotGetPointer | SysSubOpcode::ContextSlotPresent)
            ) => (operands, 2),
        Instruction::ArithExtended { sub_op, operands }
            if *sub_op == verum_vbc::ArithSubOpcode::FxHashBytes as u8 =>
        {
            use verum_vbc::intrinsics::registry::{
                CodegenStrategy, INTRINSIC_REGISTRY, IntrinsicCallBound, OpcodeType,
            };
            use verum_vbc::{ArithSubOpcode, TypeId};
            let Some(fold) = INTRINSIC_REGISTRY.lookup("fxhash_bytes") else {
                return false;
            };
            // Check the operation signature, not the enclosing method's ABI:
            // a fold may consume a field and assign its result back to it.
            if !matches!(fold.strategy, CodegenStrategy::ArithExtendedOpcode(ArithSubOpcode::FxHashBytes))
                || fold.call_bound() != IntrinsicCallBound::Synchronous
                || !matches!(
                    fold.opcode_signature(),
                    Some(([OpcodeType::Scalar(TypeId::INT), OpcodeType::ByteSlice], OpcodeType::Scalar(TypeId::INT)))
                )
            {
                return false;
            }
            (operands, 3)
        }
        _ => return false,
    };
    let mut cursor = 0;
    for _ in 0..registers {
        let start = cursor;
        let Ok(reg) = verum_vbc::encoding::decode_reg(operands, &mut cursor) else {
            return false;
        };
        if reg.0 > verum_vbc::Reg::MAX || reg.0 >= register_count
            || cursor - start != verum_vbc::encoding::reg_size(reg)
        {
            return false;
        }
    }
    cursor == operands.len()
}

fn local_instruction(module: &VbcModule, instruction: &Instruction) -> bool {
    use Instruction::*;
    match instruction {
        LoadTrue { .. }
        | LoadFalse { .. }
        | LoadI { .. }
        | LoadUnit { .. }
        | ChkRef { .. }
        | Deref { .. }
        // Ref obtains a CBGR ticket or a native address. Dereference,
        // calls through it and retirement are checked separately.
        | Ref { .. }
        | GetF { .. }
        | IsVar { .. }
        | Mov { .. }
        | Jmp { .. }
        | JmpNot { .. }
        | Not { .. }
        | CmpI { .. }
        // CvtToI reads a scalar or projects a VM address, checking the
        // carrier locally. Native lowering uses integer and pointer casts
        // or saturating float conversion. Neither invokes user code.
        | CvtToI { .. }
        | Ret { .. }
        | RetV
        | PanicValue { .. }
        | PanicAt { .. }
        | Panic { .. }
        | TryBegin { .. }
        | TryEnd
        | RethrowException => true,
        // A validated string constant creates local Text. A constant
        // referencing a function, array or unknown entry grants no proof.
        LoadK { const_id, .. } => matches!(
            module.get_constant(verum_vbc::ConstId(*const_id)),
            Some(verum_vbc::module::Constant::String(id)) if module.get_string(*id).is_some()
        ),
        MakeVariantTyped {
            type_id,
            tag,
            field_count: 0,
            ..
        } => {
            use verum_vbc::types::{TypeId, TypeKind, VariantKind};
            let Some(owner) = module.get_type(TypeId(*type_id)) else {
                return false;
            };
            if owner.kind != TypeKind::Sum
                || owner.drop_fn.is_some()
                || owner.resource_discipline != verum_common::ResourceDiscipline::Unrestricted
            {
                return false;
            }
            let mut cases = owner.variants.iter().filter(|case| case.tag == *tag);
            cases.next().is_some_and(|case| {
                case.kind == VariantKind::Unit
                    && case.payload.is_none()
                    && case.arity == 0
                    && case.fields.is_empty()
            }) && cases.next().is_none()
        }
        CbgrExtended { sub_op, operands } => matches!(
            (CbgrSubOpcode::from_byte(*sub_op), operands.len()),
            (Some(CbgrSubOpcode::RefField), 3)
                | (Some(CbgrSubOpcode::CapAttenuate), 4)
                | (Some(CbgrSubOpcode::ToRawPtr), 2)
        ),
        FfiExtended { sub_op, operands } => {
            *sub_op == SystemSubOpcode::StructFieldAddr as u8 && operands.len() == 5
        }
        SyncExtended { sub_op, operands } => {
            *sub_op == SyncSubOpcode::AtomicRmw as u8
                && operands.len() == 5
                && AtomicRmwOp::from_byte(operands[3]).is_some()
                && matches!(operands[4], 1 | 2 | 4 | 8)
        }
        CloneTyped { type_ref, .. } => {
            use verum_vbc::copy_plan::{CopyNode, build};
            build(module, type_ref).is_ok_and(|plan| {
                // A direct Text copy uses local storage in both tiers. Do
                // not generalize this to user Clone or capture retention.
                matches!(plan.nodes.as_slice(), [CopyNode::Text])
                    || plan.nodes.iter().all(|node| {
                        matches!(node, CopyNode::Identity | CopyNode::Sum { .. })
                    })
            })
        }
        DropTyped { type_ref, .. } => immediate_storage(module, type_ref),
        // These instructions operate on local storage in both execution
        // tiers. The enclosing body has checked their operand envelopes.
        Concat { .. } => true,
        TextExtended { sub_op, .. } => text::local_query(*sub_op),
        _ => false,
    }
}

#[path = "core_metadata_text.rs"]
mod text;

fn immediate_storage(module: &VbcModule, ty: &TypeRef) -> bool {
    if drop_plan::has_trivial_cleanup(ty) {
        return true;
    }
    // Canonical Text cleanup releases storage locally. A callable can
    // own captures with arbitrary destructors and still needs separate proof.
    if let TypeRef::Concrete(owner) = ty
        && matches!(drop_plan::builtin_drop_plan(*owner), Some(DropPlan::Text))
    {
        return true;
    }
    let Ok(plan) = drop_plan::build(module, ty) else {
        return false;
    };
    if matches!(plan, DropPlan::Record { .. }) {
        return record::local_cleanup(module, ty, &plan);
    }
    let DropPlan::Sum { owner, variants } = plan else {
        return false;
    };
    module.get_type(owner).is_some_and(|declaration| {
        declaration.drop_fn.is_none()
            && declaration.resource_discipline == verum_common::ResourceDiscipline::Unrestricted
            && !variants.is_empty()
            && variants
                .iter()
                .all(|(_, fields)| fields.iter().all(|field| matches!(field, DropPlan::Ignore)))
            // A repeated or missing binder can hide a nontrivial actual
            // argument behind a superficially empty plan. Require evidence
            // for the complete instantiation before taking this shortcut.
            && match ty {
                TypeRef::Instantiated { args, .. } => args.iter().all(|arg| {
                    drop_plan::has_trivial_cleanup(arg)
                        || matches!(drop_plan::build(module, arg), Ok(DropPlan::Ignore))
                }),
                _ => true,
            }
    })
}
