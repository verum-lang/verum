//! A straight-line wrapper can grant its callees access to specific
//! receiver fields without ever lending the receiver itself. The archive
//! proves that part only. The caller must still rule out storage of every
//! input loan in the concrete types selected for those fields and vice versa.
use super::*;
use crate::core_metadata::NominalSourceReceipt;
use verum_vbc::{RegRange, value::Capabilities};

#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(crate) enum FieldAccess {
    Read,
    Shared,
    Exclusive,
}

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct ReceiverProjection {
    pub(super) method: Definition,
    #[serde(skip)]
    admission: Admission,
    member: Text,
    method_slot: u32,
    receiver: Text,
    input: Text,
    fields: List<(Text, FieldAccess)>,
    calls: List<Definition>,
    call_slots: List<u32>,
}

impl ReceiverProjection {
    #[inline]
    pub(crate) fn member(&self) -> &Text {
        &self.member
    }

    pub(crate) fn bind_paired(
        &mut self,
        loader: ProjectionArchive,
        cell: std::sync::Arc<std::sync::OnceLock<Option<List<ReceiverProjection>>>>,
    ) {
        self.admission = Admission::Paired(loader, cell);
    }
}

/// A sidecar can identify a candidate, but only its paired archive can
/// grant permission to use it. Loading a library alone stays conservative.
/// Keep this work off the startup path and share it by physical member.
pub type ProjectionArchive = fn() -> Option<&'static verum_vbc::archive::VbcArchive>;

#[derive(Clone, Debug, Default)]
enum Admission {
    #[default]
    Detached,
    // Keep the declaration and its lexical type bindings with the VBC
    // evidence only. No sidecar can grant itself this authority.
    FromBody(std::sync::Arc<[NominalSourceReceipt; 2]>),
    Paired(
        ProjectionArchive,
        std::sync::Arc<std::sync::OnceLock<Option<List<ReceiverProjection>>>>,
    ),
}

impl CoreMetadata {
    /// Bind to the immutable runtime selected by the compiler. The bake
    /// receipt covers all members, including those outside a selected
    /// method's module which could otherwise contain a second definition.
    pub fn bind_runtime_archive(&mut self, loader: ProjectionArchive) {
        self.runtime_archive = Some(loader);
        let mut members = Map::new();
        for row in self.receiver_projections.values_mut() {
            let member: &mut std::sync::Arc<std::sync::OnceLock<Option<List<ReceiverProjection>>>> =
                members.entry(row.member.clone()).or_default();
            row.admission = Admission::Paired(loader, member.clone());
        }
    }

    pub(crate) fn paired_member(
        &self,
        loader: ProjectionArchive,
        member: &Text,
    ) -> Option<VbcModule> {
        let archive = loader()?;
        if archive.index.len() != archive.module_data.len()
            || !self
                .receiver_projection_members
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
}

fn replay_projection_member_lookup<M: crate::core_metadata_index::MetadataLookup>(
    meta: &M,
    loader: ProjectionArchive,
    member: &Text,
) -> Option<List<ReceiverProjection>> {
    let module = meta.md_paired_member(loader, member)?;
    let mut graph = ArchiveExchanges::default();
    graph.observe(&module);
    Some(
        graph
            .projections
            .into_iter()
            .filter(|row| row.definitions().all(|d| !graph.repeated.contains(&d.name)))
            .collect(),
    )
}

fn record_receipt(
    module: &VbcModule,
    key: &Text,
    descriptor: &TypeDescriptor,
) -> Option<NominalSourceReceipt> {
    let (scope, name) = key.rsplit_once('.')?;
    let declaration = descriptor.source_declaration.as_ref()?;
    if descriptor.kind != TypeKind::Record
        || declaration.name.name.as_str() != name
        || !matches!(declaration.body, verum_ast::TypeDeclBody::Record(_))
    {
        return None;
    }
    Some(NominalSourceReceipt {
        declaration: declaration.clone(),
        bindings: module
            .declaration_type_bindings
            .get(&Text::from(scope))
            .cloned(),
    })
}

impl ReceiverProjection {
    // The checker substitutes the receiver's actual arguments in the
    // declaration loaded from metadata. A same-named field can select a
    // different generic parameter, even with unchanged access permissions.
    fn storage_matches<M: crate::core_metadata_index::MetadataLookup>(&self, meta: &M) -> bool {
        let Admission::FromBody(records) = &self.admission else {
            return false;
        };
        [&self.receiver, &self.input]
            .into_iter()
            .zip(records.iter())
            .all(|(key, record)| {
                let Some((scope, _)) = key.rsplit_once('.') else {
                    return false;
                };
                meta.md_type(key.as_str())
                    .and_then(|d| d.source_declaration.as_ref())
                    == Some(&record.declaration)
                    && meta.md_declaration_type_bindings(scope)
                        == record.bindings.as_ref()
            })
    }

    fn confirmed<M: crate::core_metadata_index::MetadataLookup>(&self, meta: &M) -> bool {
        match &self.admission {
            Admission::Detached => false,
            Admission::FromBody(_) => true,
            Admission::Paired(loader, slot) => slot
                .get_or_init(|| replay_projection_member_lookup(meta, *loader, &self.member))
                .as_ref()
                .is_some_and(|rows| {
                    rows.iter().any(|other| {
                        self.method == other.method
                            && self.receiver == other.receiver
                            && self.input == other.input
                            && self.fields == other.fields
                            && self.calls == other.calls
                            && self.method_slot == other.method_slot
                            && self.call_slots == other.call_slots
                            && other.storage_matches(meta)
                    })
                }),
        }
    }
}

impl ReceiverProjection {
    pub(super) fn definitions(&self) -> impl Iterator<Item = &Definition> {
        std::iter::once(&self.method).chain(&self.calls)
    }

    pub(super) fn matches<M: crate::core_metadata_index::MetadataLookup>(&self, meta: &M) -> bool {
        let Some(parent) = meta.md_type(self.receiver.as_str()) else {
            return false;
        };
        let Some(input) = meta.md_type(self.input.as_str()) else {
            return false;
        };
        let TypeDescriptorKind::Record { fields } = &parent.kind else {
            return false;
        };
        let Some(signature) = self.method.signature.as_ref() else {
            return false;
        };
        // Detached rows are checked structurally during decoding. Admission
        // rechecks their storage against the selected member on each use.
        (!matches!(self.admission, Admission::FromBody(_)) || self.storage_matches(meta))
            && self.method.matches_header(meta, Some(&self.receiver))
            && nominal_declaring_key(parent) == self.receiver
            && nominal_declaring_key(input) == self.input
            && matches!(input.kind, TypeDescriptorKind::Record { .. })
            && matches!(signature.params.as_slice(), [s,p]
                if matches!(s.kind, FunctionParamKind::SelfRefMut)
                && matches!(&p.kind, FunctionParamKind::Regular{ty,default_value:None,..}
                    if matches!(&ty.kind,verum_ast::TypeKind::Reference{mutable:true,..})))
            && (1..=64).contains(&self.fields.len())
            && self.fields.len() == fields.len()
            && self
                .fields
                .iter()
                .map(|(name, _)| name)
                .eq(fields.iter().map(|f| &f.name))
            && (1..=512).contains(&self.calls.len())
            && !self.member.is_empty()
            && self.call_slots.len() == self.calls.len()
            && self
                .calls
                .iter()
                .any(|d| d.signature.as_ref().is_some_and(|s| !s.is_method()))
            && self.calls.iter().all(|callee| {
                let parent = callee
                    .signature
                    .as_ref()
                    .is_some_and(|s| s.is_method())
                    .then_some(&self.input);
                callee.matches_header(meta, parent)
            })
    }
}

fn checked_receiver_projection_impl<'a, M: crate::core_metadata_index::MetadataLookup>(
    meta: &'a M,
    owner: &Text,
    method: &FunctionDecl,
    parent: &Text,
    input: &Text,
) -> Option<&'a List<(Text, FieldAccess)>> {
    let row = meta.md_receiver_projection(&site(owner, method))?;
    (&row.method.owner == owner
        && row.method.signature.as_deref() == Some(method)
        && &row.receiver == parent
        && &row.input == input
        && row.matches(meta)
        && row.confirmed(meta))
    .then_some(&row.fields)
}

impl CoreMetadata {
    pub(crate) fn checked_receiver_projection(
        &self,
        owner: &Text,
        method: &FunctionDecl,
        parent: &Text,
        input: &Text,
    ) -> Option<&List<(Text, FieldAccess)>> {
        checked_receiver_projection_impl(self, owner, method, parent, input)
    }
}

impl crate::core_metadata_index::CoreMetadataIndex {
    pub(crate) fn checked_receiver_projection(
        &self,
        owner: &Text,
        method: &FunctionDecl,
        parent: &Text,
        input: &Text,
    ) -> Option<&List<(Text, FieldAccess)>> {
        checked_receiver_projection_impl(self, owner, method, parent, input)
    }
}

// Restrict generics to direct positional substitution. In particular,
// projections, unknowns and type arguments from other lexical owners
// cannot establish the type of a field passed to a helper.
fn argument_matches(formal: &TypeRef, actual: &TypeRef, arguments: &[TypeRef]) -> bool {
    fn leaf<'a>(ty: &'a TypeRef, arguments: &'a [TypeRef]) -> Option<&'a TypeRef> {
        match ty {
            TypeRef::Concrete(_) => Some(ty),
            TypeRef::Generic(p) => arguments.get(usize::from(p.0)),
            _ => None,
        }
    }
    if let (
        TypeRef::Instantiated { base: a, args: x },
        TypeRef::Instantiated { base: b, args: y },
    ) = (formal, actual)
    {
        a == b && x.len() == y.len() && x.iter().zip(y).all(|(t, u)| leaf(t, arguments) == Some(u))
    } else {
        leaf(formal, arguments) == Some(actual)
    }
}

// An abstract interpreter for register provenance, not a lookup by
// opcode position. The explicit input may supply an independent shared
// handle. Passing the root receiver, computed raw pointers, branches,
// indirect calls or an unaccounted write always stops the proof.
#[derive(Clone, Copy, PartialEq)]
enum Origin {
    Receiver,
    Input,
    Field(usize, FieldAccess),
    SharedInput(TypeId),
    Unit,
    Result,
}

struct Wrapper<'a> {
    module: &'a VbcModule,
    parent: &'a TypeDescriptor,
    input: TypeId,
    caller: &'a FunctionDescriptor,
    registers: List<Option<Origin>>,
    accesses: List<Option<FieldAccess>>,
    calls: List<Definition>,
    call_slots: List<u32>,
}

impl Wrapper<'_> {
    fn read(&self, r: Reg) -> Option<Origin> {
        self.registers.get(usize::from(r.0)).copied().flatten()
    }

    fn call(&mut self, id: u32, args: RegRange, types: &[TypeRef]) -> Option<Origin> {
        use Origin::*;
        let callee = self.module.get_function(FunctionId(id))?;
        let sig = callee.source_signature.as_ref()?;
        let params = callee.semantic_params.as_ref()?;
        if self.module.resolved_function_id(id)!=FunctionId(id)
           || callee.id!=FunctionId(id) || callee.id==self.caller.id
           || !callee.has_source_body || !callee.has_definition() || !ordinary(sig)
           || !callee.contexts.is_empty() || callee.suspend_point_count!=0
           || callee.closure_capture_count.is_some()
           || callee.declaration_identity.as_ref()?.lexical_parent.is_some()
           || self.module.get_string(callee.declaration_identity.as_ref()?.source_name)?!=sig.name.name.as_str()
           || types.len()!=callee.type_params.len()
           || !callee.type_params.iter().enumerate().all(|(i,p)|usize::from(p.id.0)==i)
           || !types.iter().all(|ty|matches!(ty, TypeRef::Generic(i) if self.caller.type_params.get(usize::from(i.0)).is_some_and(|p|p.id==*i)))
           || params.len()!=usize::from(args.count) || params.len()!=callee.params.len()
           || sig.params.len()!=params.len()
           || usize::from(args.start.0)+params.len()>self.registers.len()
        { return None; }
        self.calls.push(Definition::selected(self.module, callee)?);
        self.call_slots.push(id);
        let output = callee.semantic_return.as_ref()?;
        if let Some(owner) = callee.parent_type {
            let [
                Some(TypeRef::Reference {
                    inner: base,
                    mutability: Mutability::Immutable,
                    tier: CbgrTier::Tier0,
                }),
            ] = params.as_slice()
            else {
                return None;
            };
            let TypeRef::Reference {
                inner: result,
                mutability: Mutability::Immutable,
                tier: CbgrTier::Tier0,
            } = output
            else {
                return None;
            };
            let TypeRef::Concrete(target) = result.as_ref() else {
                return None;
            };
            return (owner==self.input && base.as_ref()==&TypeRef::Concrete(owner)
                && callee.source_receiver.as_ref()==Some(base.as_ref())
                && matches!(sig.params.as_slice(), [p] if matches!(p.kind,FunctionParamKind::SelfRef))
                && self.read(args.start)?==Input).then_some(SharedInput(*target));
        }
        if sig.is_method() || callee.source_receiver.is_some() {
            return None;
        }
        let mut input = false;
        for (slot, parameter) in args.iter().zip(params) {
            let parameter = parameter.as_ref()?;
            match self.read(slot)? {
                Input if !input && exclusive(&TypeRef::Concrete(self.input), parameter) => {
                    input = true
                }
                SharedInput(id)
                    if matches!(parameter,TypeRef::Reference{inner,mutability:Mutability::Immutable,tier:CbgrTier::Tier0}
                    if inner.as_ref()==&TypeRef::Concrete(id)) =>
                {
                    ()
                }
                Field(index, access) => {
                    let field = self.parent.fields.get(index)?;
                    let ty = field.declaration_type.as_ref()?;
                    if ty != &field.type_ref {
                        return None;
                    }
                    let formal = match (access, parameter) {
                        (FieldAccess::Read, ty) => ty,
                        (
                            FieldAccess::Exclusive,
                            TypeRef::Reference {
                                inner,
                                mutability: Mutability::Mutable,
                                tier: CbgrTier::Tier0,
                            },
                        ) => inner.as_ref(),
                        (
                            FieldAccess::Shared,
                            TypeRef::Reference {
                                inner,
                                mutability: Mutability::Immutable,
                                tier: CbgrTier::Tier0,
                            },
                        ) => inner.as_ref(),
                        _ => return None,
                    };
                    if !argument_matches(formal, ty, types) {
                        return None;
                    }
                    if self
                        .accesses
                        .get_mut(index)?
                        .replace(access)
                        .is_some_and(|old| old != access)
                    {
                        return None;
                    }
                }
                _ => return None,
            }
        }
        if output != &callee.return_type {
            return None;
        }
        if input && argument_matches(output, &self.caller.return_type, types) {
            Some(Result)
        } else if !input && output == &TypeRef::Concrete(TypeId::UNIT) {
            Some(Unit)
        } else {
            None
        }
    }

    fn body(&mut self, ops: &[Instruction]) -> Option<()> {
        use Instruction::*;
        use Origin::*;
        for (pc, op) in ops.iter().enumerate() {
            let (dst, origin) = match op {
                Mov { dst, src } => (*dst, self.read(*src)?),
                CbgrExtended { sub_op, operands } if *sub_op == CbgrSubOpcode::RefField as u8 => {
                    let mut cursor = 0;
                    let ([dst, obj], index) =
                        decode_record_field_projection(operands, &mut cursor).ok()?;
                    if cursor != operands.len() || self.read(obj)? != Receiver {
                        return None;
                    }
                    (dst, Field(index as usize, FieldAccess::Exclusive))
                }
                CbgrExtended { sub_op, operands }
                    if *sub_op == CbgrSubOpcode::CapAttenuate as u8 =>
                {
                    let mut cursor = 0;
                    let dst = decode_reg(operands, &mut cursor).ok()?;
                    let src = decode_reg(operands, &mut cursor).ok()?;
                    let Field(i, FieldAccess::Exclusive) = self.read(src)? else {
                        return None;
                    };
                    if operands[cursor..] != Capabilities::READ_ONLY.0.to_le_bytes() {
                        return None;
                    }
                    (dst, Field(i, FieldAccess::Shared))
                }
                GetF {
                    dst,
                    obj,
                    field_idx,
                } if self.read(*obj)? == Receiver => {
                    (*dst, Field(*field_idx as usize, FieldAccess::Read))
                }
                CloneTyped { dst, src, type_ref } => {
                    let field @ Field(i, FieldAccess::Read) = self.read(*src)? else {
                        return None;
                    };
                    if self.parent.fields.get(i)?.declaration_type.as_ref() != Some(type_ref) {
                        return None;
                    }
                    (*dst, field)
                }
                Call { dst, func_id, args } => (*dst, self.call(*func_id, *args, &[])?),
                CallG {
                    dst,
                    func_id,
                    args,
                    type_args,
                } => (*dst, self.call(*func_id, *args, type_args)?),
                Ret { value } if pc + 1 == ops.len() && self.read(*value)? == Result => {
                    return Some(());
                }
                _ => return None,
            };
            *self.registers.get_mut(usize::from(dst.0))? = Some(origin);
        }
        None
    }
}

pub(super) fn analyze(module: &VbcModule, f: &FunctionDescriptor) -> Option<ReceiverProjection> {
    let [
        Some(receiver),
        Some(TypeRef::Reference {
            inner,
            mutability: Mutability::Mutable,
            tier: CbgrTier::Tier0,
        }),
    ] = f.semantic_params.as_ref()?.as_slice()
    else {
        return None;
    };
    let TypeRef::Concrete(input) = inner.as_ref() else {
        return None;
    };
    if module.resolved_function_id(f.id.0) != f.id {
        return None;
    }
    let parent = module.get_type(f.parent_type?)?;
    let source = f.source_receiver.as_ref()?;
    let TypeRef::Instantiated { base, args } = source else {
        return None;
    };
    if parent.id != *base
        || f.parent_type != Some(*base)
        || parent.kind != TypeKind::Record
        || parent.fields.is_empty()
        || parent.fields.len() > 64
        || !exclusive(source, receiver)
        || args.len() != parent.type_params.len()
        || !args
            .iter()
            .zip(&parent.type_params)
            .enumerate()
            .all(|(i, (arg, p))| usize::from(p.id.0) == i && *arg == TypeRef::Generic(p.id))
    {
        return None;
    }
    let ops = decode_instructions(code(module, f)?).ok()?;
    let mut wrapper = Wrapper {
        module,
        parent,
        input: *input,
        caller: f,
        registers: (0..f.register_count).map(|_| None).collect(),
        accesses: parent.fields.iter().map(|_| None).collect(),
        calls: List::new(),
        call_slots: List::new(),
    };
    wrapper.registers[0] = Some(Origin::Receiver);
    wrapper.registers[1] = Some(Origin::Input);
    wrapper.body(&ops)?;
    let mut fields = List::new();
    let mut names = Set::new();
    for (declared, access) in parent.fields.iter().zip(wrapper.accesses) {
        let name = Text::from(module.get_string(declared.name)?);
        if !names.insert(name.clone()) {
            return None;
        }
        fields.push((name, access?));
    }
    let receiver = nominal(module, parent)?;
    let input_record = module.get_type(*input)?;
    let input = nominal(module, input_record)?;
    let records = [
        record_receipt(module, &receiver, parent)?,
        record_receipt(module, &input, input_record)?,
    ];
    Some(ReceiverProjection {
        method: Definition::selected(module, f)?,
        receiver,
        input,
        fields,
        calls: wrapper.calls,
        call_slots: wrapper.call_slots,
        member: Text::from(module.name.as_str()),
        method_slot: f.id.0,
        admission: Admission::FromBody(std::sync::Arc::new(records)),
    })
}
