//! Declaration-owned destruction shared by interpreted and native execution.
//! Runtime tags select a declared sum branch; they never establish ownership.
use crate::{
    associated_types::instantiate_storage,
    module::{FunctionId, VbcModule},
    mono::TypeSubstitution,
    types::{BuiltinValueStorage, TypeId, TypeKind, TypeRef},
};
use std::{borrow::Cow, sync::Arc};
use verum_common::{Heap, List, Text};

/// Sites that can require an executable destructor, shared by discovery and
/// final native body selection. An allocating site still owns the concrete
/// element declaration when a later Heap drop sees only a protocol object.
pub(crate) fn destruction_operand(instruction: &crate::Instruction) -> Option<&TypeRef> {
    use crate::instruction::{HeapSlotAction, Instruction};
    match instruction {
        Instruction::DropTyped { type_ref, .. }
        | Instruction::HeapSlot {
            action: HeapSlotAction::Init(_) | HeapSlotAction::Drop
                | HeapSlotAction::SharedInit(_) | HeapSlotAction::SharedDrop,
            type_ref,
            ..
        } => Some(type_ref),
        _ => None,
    }
}

/// Verified pure element cleanup for canonical `core.collections.list.List.drop`.
///
/// Only populated when `DropPlan::Glue` targets the standard `List<T>` record,
/// its `Drop` body is statically verified to contain zero guest calls and only
/// the canonical reverse-read/drop/zero-resize loop, and the concrete element
/// declaration resolves to a callback-free leaf (`Ignore` or `Text`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CanonicalListCleanup {
    /// Trivial / scalar elements (`DropPlan::Ignore`): detach storage and free.
    Ignore,
    /// Leaf `Text` elements (`DropPlan::Text`): batch-destroy heap strings and free.
    Text,
}

/// A complete cleanup operation. Explicit Drop implementations own their body;
/// structural cleanup visits only components with carried declaration types.
#[derive(Clone, Debug)]
pub enum DropPlan {
    /// No implicit cleanup operation. Built-in lifecycle limitations are
    /// recorded by `builtin_drop_plan`; this is not identity-copy permission.
    Ignore,
    /// Release one owning handle to the CPU tensor allocation.
    TensorStorage,
    /// The canonical Text codec, with storage authority issued by its producer.
    Text,
    /// A callable handle whose actual producer and empty environment must be
    /// proved before the binding can be retired. This is never a blanket no-op.
    Callable {
        /// Exact semantic signature of the received callable.
        signature: TypeRef,
    },
    /// Owned elements in a managed sequence, including fixed arrays of owned values.
    SequenceStorage {
        /// A fixed array requires this exact initialized length before any cleanup.
        fixed_length: Option<u64>,
        /// Element witness carried by the source declaration.
        element_type: TypeRef,
        /// Complete cleanup plan for every initialized element.
        element: Heap<DropPlan>,
    },
    /// A declared Drop method and its exact generic arguments.
    Glue {
        /// Exact nominal receiver.
        owner: TypeId,
        /// Pre-resolved standard record identity (`List`, `Map`, `Heap`, ...) when
        /// `owner` declares a `TypeKind::Record` in the standard library (T6604).
        standard_record: Option<verum_common::well_known_types::WellKnownType>,
        /// Concrete arguments of the declaring receiver, in declaration order.
        owner_args: List<TypeRef>,
        /// Declared Drop body.
        function: FunctionId,
        /// Immutable witnesses in the body's declared parameter order.
        /// A recursive destructor keeps the same evidence even if the VM
        /// evicts this plan while a nested call is active.
        type_args: Arc<[TypeRef]>,
        /// Verified callback-free leaf element cleanup when `owner` is the
        /// standard `List<T>` declaration and `function` is the pure canonical
        /// `core.collections.list.List.drop` body.
        canonical_list_cleanup: Option<CanonicalListCleanup>,
    },
    /// Contiguous owned record or tuple fields.
    Record {
        /// Exact nominal record, or the canonical structural tuple carrier.
        owner: TypeId,
        /// Pre-resolved standard record identity (`List`, `Map`, `Heap`, ...) when
        /// `owner` declares a `TypeKind::Record` in the standard library (T6604).
        standard_record: Option<verum_common::well_known_types::WellKnownType>,
        /// Concrete arguments of the declaration (empty for a structural tuple).
        owner_args: List<TypeRef>,
        /// Payload slots in declaration order.
        fields: List<DropPlan>,
    },
    /// Nominal alternatives, each with its declared payload list.
    Sum {
        /// Exact nominal sum declaration.
        owner: TypeId,
        /// Declared tags and their payload slots.
        variants: List<(u32, List<DropPlan>)>,
    },
}

impl DropPlan {
    /// Each pass visits the owner, every immediate field (even Ignore),
    /// and the final release. The caller has checked the bounded arity.
    #[inline]
    pub(crate) const fn flat_owner_work(arity: usize) -> usize {
        arity + 2
    }

    /// Element witness for the standard List declaration. A native backing
    /// encoding alone cannot authorize destruction as a List of this type.
    pub fn list_element<'a>(&'a self, module: &VbcModule) -> Result<Option<&'a TypeRef>, Text> {
        use verum_common::well_known_types::WellKnownType;
        if let Self::SequenceStorage { element_type, .. } = self {
            return Ok(Some(element_type));
        }
        match self.standard_record_arguments(module, WellKnownType::List) {
            None => Ok(None),
            Some([element]) => Ok(Some(element)),
            Some(_) => Err("List destruction requires its declared element witness".into()),
        }
    }

    /// Generic arguments of this exact, source-declared standard record.
    /// A runtime representation may interpret them only after checking its own storage.
    #[inline]
    pub(crate) fn standard_record_arguments(
        &self,
        _module: &VbcModule,
        expected: verum_common::well_known_types::WellKnownType,
    ) -> Option<&[TypeRef]> {
        let (standard_record, arguments) = match self {
            Self::Glue {
                standard_record,
                owner_args,
                ..
            }
            | Self::Record {
                standard_record,
                owner_args,
                ..
            } => (*standard_record, owner_args.as_slice()),
            _ => return None,
        };
        (standard_record == Some(expected)).then_some(arguments)
    }

    /// Generic destructor bodies required by this concrete plan.
    pub fn generic_calls(&self) -> List<(FunctionId, List<TypeRef>)> {
        let mut calls = List::new();
        self.visit_glue(|function, args| {
            if !args.is_empty() {
                calls.push((function, args.iter().cloned().collect()));
            }
        });
        calls
    }

    /// Every destructor that can execute, including those of nested fields
    /// and payloads. The call uses the witnesses selected by the declaration.
    pub(crate) fn visit_glue(&self, mut visit: impl FnMut(FunctionId, &[TypeRef])) {
        let mut pending = List::new();
        pending.push(self);
        while let Some(plan) = pending.pop() {
            match plan {
                Self::Glue { function, type_args, .. } => visit(*function, type_args),
                Self::SequenceStorage { element, .. } => pending.push(element),
                Self::Record { fields, .. } => pending.extend(fields.iter().rev()),
                Self::Sum { variants, .. } => pending.extend(
                    variants.iter().rev().flat_map(|(_, fields)| fields.iter().rev()),
                ),
                Self::Ignore | Self::Text | Self::TensorStorage | Self::Callable { .. } => {}
            }
        }
    }
}

/// The implicit cleanup actually executed for a canonical built-in carrier.
/// Borrow-write analysis consumes this same plan instead of inferring cleanup
/// behavior from value-copy semantics or storage spelling.
pub fn builtin_drop_plan(owner: TypeId) -> Option<DropPlan> {
    // The language tensor has a compiler-owned carrier and no source
    // descriptor. The storage plan checks the live handle before use.
    if owner == TypeId::TENSOR { return Some(DropPlan::TensorStorage); }
    Some(match owner.builtin_value_storage()? {
        BuiltinValueStorage::Immediate => DropPlan::Ignore,
        BuiltinValueStorage::Text => DropPlan::Text,
    })
}

/// References and immediate values can retire their register without
/// observing a payload or running cleanup. Unknown declarations grant no such right.
pub fn has_trivial_cleanup(ty: &TypeRef) -> bool {
    match ty {
        TypeRef::Reference { .. } => true,
        TypeRef::Concrete(owner) => matches!(builtin_drop_plan(*owner), Some(DropPlan::Ignore)),
        _ => false,
    }
}

/// Refuse unresolved/legacy ownership instead of interpreting layout carriers.
pub fn build(module: &VbcModule, ty: &TypeRef) -> Result<DropPlan, Text> {
    // The ownership of a reference is known even in an unspecialized function.
    if matches!(ty, TypeRef::Reference { .. }) {
        return Ok(DropPlan::Ignore);
    }
    if let TypeRef::Concrete(id) = ty
        && let Some(plan) = builtin_drop_plan(*id)
    {
        return Ok(plan);
    }
    let empty = TypeSubstitution::empty();
    let root = storage_witness(module, &empty, ty)?;
    if !crate::mono::closed_storage(&root) {
        return Err("typed destruction has unresolved declaration witnesses".into());
    }
    build_inner(module, &root, None, &mut 4096)
}

// A direct parameter uses its caller's witness with zero binder shift.
// A concrete leaf or a one-level array of that leaf is already closed and
// normalized. Borrow it even when several fields share the same argument.
// Extent expressions, projections and nested witnesses keep the checked path.
fn storage_witness<'a>(
    module: &VbcModule,
    substitution: &'a TypeSubstitution,
    ty: &'a TypeRef,
) -> Result<Cow<'a, TypeRef>, Text> {
    let direct = match ty {
        TypeRef::Generic(id) => substitution.get(*id).unwrap_or(ty),
        _ => ty,
    };
    if matches!(direct, TypeRef::Concrete(_))
        || matches!(
            direct.array_storage_parts(),
            Some((TypeRef::Concrete(_), _))
        )
    {
        return Ok(Cow::Borrowed(direct));
    }
    instantiate_storage(module, substitution, ty)
        .map(Cow::Owned)
        .map_err(|error| Text::from(error.to_string()))
}

fn standard_record_kind(
    module: &VbcModule,
    declaration: &crate::types::TypeDescriptor,
) -> Option<verum_common::well_known_types::WellKnownType> {
    if declaration.kind != TypeKind::Record {
        return None;
    }
    let origin = declaration
        .origin_module
        .and_then(|id| module.get_string(id))
        .unwrap_or(&module.name);
    verum_common::well_known_types::WellKnownType::from_declaration(
        module.get_string(declaration.name)?,
        origin,
    )
}

// The caller owns every witness until its descendants return. Borrow
// those declarations along this path only. Cloning at each level copied
// every remaining subtree, including the siblings of the active child.
struct Ancestor<'a> {
    ty: &'a TypeRef,
    parent: Option<&'a Self>,
    depth: usize,
}

fn build_inner(
    module: &VbcModule,
    ty: &TypeRef,
    parent: Option<&Ancestor<'_>>,
    budget: &mut usize,
) -> Result<DropPlan, Text> {
    let depth = parent.map_or(0, |p| p.depth);
    if *budget == 0
        || depth >= 64
        || std::iter::successors(parent, |p| p.parent).any(|p| p.ty == ty)
    {
        return Err("typed destruction exceeds the finite declaration plan boundary".into());
    }
    *budget -= 1;
    let current = Ancestor {
        ty,
        parent,
        depth: depth + 1,
    };
    let active = Some(&current);
    // A runtime extent still carries its exact element declaration. The storage
    // supplies the initialized prefix; only a fixed extent asserts its length.
    let array = match ty {
        TypeRef::Array { .. } | TypeRef::Instantiated { base: TypeId::ARRAY, .. } => Some(
            ty.array_storage_parts().ok_or("array destruction requires one declared element witness")?
        ),
        _ => None,
    };
    if let Some((element_type, fixed_length)) = array {
        return Ok(match build_inner(module, element_type, active, budget)? {
            DropPlan::Ignore => DropPlan::Ignore,
            plan => DropPlan::SequenceStorage {
                fixed_length,
                element_type: element_type.clone(),
                element: Heap::new(plan),
            },
        });
    }
    let (owner, args) = match ty {
        TypeRef::Reference { .. } => return Ok(DropPlan::Ignore),
        TypeRef::Function { .. } | TypeRef::Rank2Function { .. } => {
            if !crate::mono::closed_signature(ty) {
                return Err("typed callable destruction requires a resolved semantic signature".into());
            }
            return Ok(DropPlan::Callable { signature: ty.clone() });
        }
        TypeRef::Concrete(id) => {
            if let Some(plan) = builtin_drop_plan(*id) {
                return Ok(plan);
            }
            (*id, &[][..])
        }
        TypeRef::Instantiated { base, args } => (*base, args.as_slice()),
        TypeRef::Tuple(parts) => {
            let fields = parts
                .iter()
                .map(|part| build_inner(module, part, active, budget))
                .collect::<Result<List<_>, Text>>();
            return fields.map(|fields| DropPlan::Record {
                owner: TypeId::TUPLE,
                standard_record: None,
                owner_args: List::new(),
                fields,
            });
        }
        _ => {
            return Err(
                format!(
                    "typed destruction lacks a concrete owned declaration: {}",
                    module.display_type_ref(ty)
                ).into(),
            );
        }
    };
    let Some(declaration) = module.get_type(owner) else {
        if owner != TypeId::LIST {
            return Err(format!("typed destruction has no descriptor for {owner:?}").into());
        }
        let [element_type] = args else {
            return Err("built-in List destruction requires one declared element witness".into());
        };
        let element = build_inner(module, element_type, active, budget)?;
        return Ok(DropPlan::SequenceStorage {
            fixed_length: None,
            element_type: element_type.clone(),
            element: Heap::new(element),
        });
    };
    if declaration.type_params.len() != args.len() {
        return Err("typed destruction generic arity does not match its declaring owner".into());
    }
    crate::shared_payload::validate(module, declaration)?;
    if module.declares_tensor_storage(owner) {
        return Ok(DropPlan::TensorStorage);
    }
    if let Some(payload) = crate::source_declaration_integrity::transparent_value_type(
        declaration, &module.strings,
    )? {
        // Existing Glue takes an object carrier with the nominal owner's header.
        // A transparent value has only the payload's carrier, so silently using
        // that Glue (or dropping only the payload) would violate the declaration.
        if declaration.drop_fn.is_some() {
            return Err("typed destruction of a transparent value requires a carrier-aware explicit Drop call".into());
        }
        let substitution = TypeSubstitution::new(&declaration.type_params, args);
        let payload = storage_witness(module, &substitution, payload)?;
        return build_inner(module, &payload, active, budget);
    }
    if let Some(reference) = declaration.drop_fn {
        let receiver_type = module.lifecycle_receiver(ty)?;
        let function = module.resolved_function_id(reference);
        let descriptor = module
            .get_function(function)
            .ok_or_else(|| {
                let name = module.get_string(declaration.name).unwrap_or("<unnamed>");
                Text::from(format!("typed destruction of {name} refers to missing Drop function {reference}"))
            })?;
        let receiver = descriptor
            .semantic_parameter_types()
            .and_then(|params| (params.len() == 1).then(|| params[0].as_ref()).flatten())
            .ok_or_else(|| {
                Text::from("typed destruction Drop receiver has no declaration evidence")
            })?;
        let TypeRef::Reference {
            inner: receiver, ..
        } = receiver
        else {
            return Err("typed destruction Drop receiver is not a borrowed owner".into());
        };
        let mut substitution = TypeSubstitution::empty();
        if !crate::mono::unify_declared_types(receiver, &receiver_type, &mut substitution) {
            return Err("typed destruction Drop receiver belongs to another owner".into());
        }
        let type_args = if descriptor.type_params.is_empty() {
            Arc::default()
        } else {
            descriptor
                .type_params
                .iter()
                .map(|parameter| substitution.get(parameter.id).cloned())
                .collect::<Option<Arc<[TypeRef]>>>()
                .ok_or_else(|| Text::from("typed destruction Drop generic evidence is incomplete"))?
        };
        if descriptor.bytecode_length == 0
            && descriptor
                .instructions
                .as_ref()
                .is_none_or(|body| body.is_empty())
        {
            return Err("typed destruction Drop body is unavailable".into());
        }
        let standard_record = standard_record_kind(module, declaration);
        let owner_args: List<TypeRef> = match receiver_type.as_ref() {
            TypeRef::Instantiated { args, .. } => args.iter().cloned().collect(),
            _ => List::new(),
        };
        let canonical_list_cleanup = if standard_record
            == Some(verum_common::well_known_types::WellKnownType::List)
            && owner_args.len() == 1
            && is_pure_canonical_list_drop(module, function, descriptor)
        {
            let mut elem_budget = (*budget).min(64);
            match build_inner(module, &owner_args[0], active, &mut elem_budget) {
                Ok(DropPlan::Ignore) => Some(CanonicalListCleanup::Ignore),
                Ok(DropPlan::Text) => Some(CanonicalListCleanup::Text),
                _ => None,
            }
        } else {
            None
        };
        return Ok(DropPlan::Glue {
            owner,
            standard_record,
            owner_args,
            function,
            type_args,
            canonical_list_cleanup,
        });
    }
    let substitution = TypeSubstitution::new(&declaration.type_params, args);
    let mut fields = |fields: &[crate::types::FieldDescriptor]| -> Result<List<DropPlan>, Text> {
        fields
            .iter()
            .map(|field| {
                let declared = field.declaration_type.as_ref().ok_or_else(|| {
                    Text::from("typed destruction field lacks declaration evidence")
                })?;
                let declared = storage_witness(module, &substitution, declared)?;
                build_inner(module, &declared, active, budget)
            })
            .collect()
    };
    match declaration.kind {
        // The graph owns its base. A lexical handle is only a projection
        // ticket, exactly as at the GraphHandle parameter boundary. Never
        // destroy the base when a ticket leaves scope. Ordinary aliases
        // still require the explicit declaration target below.
        TypeKind::Alias if declaration.is_glue_family() && args.len() == 1 => {
            Ok(DropPlan::Ignore)
        }
        TypeKind::Alias => {
            let target = declaration.alias_storage_target().ok_or_else(|| {
                Text::from("typed destruction alias has no resolved declaration target")
            })?;
            // Older producers used a pointer or Unit as the stand-in for an
            // unresolved alias. A written scalar target must attest these two
            // ambiguous encodings before either can authorize an empty drop.
            if matches!(target, TypeRef::Concrete(TypeId::UNIT | TypeId::PTR)) {
                let spelling = declaration.alias_target_name.and_then(|name| module.get_string(name));
                if spelling.and_then(TypeId::from_well_known_scalar_name) != target.base_type_id() {
                    return Err("typed destruction alias target lacks scalar declaration evidence".into());
                }
            }
            let target = storage_witness(module, &substitution, target)?;
            build_inner(module, &target, active, budget)
        }
        TypeKind::Record => {
            let standard_record = standard_record_kind(module, declaration);
            fields(&declaration.fields).map(|fields| DropPlan::Record {
                owner,
                standard_record,
                owner_args: args.iter().cloned().collect(),
                fields,
            })
        }
        TypeKind::Sum => declaration
            .variants
            .iter()
            .map(|variant| {
                let expected = match variant.kind {
                    crate::types::VariantKind::Unit => 0,
                    crate::types::VariantKind::Tuple => usize::from(variant.arity),
                    crate::types::VariantKind::Record => variant.fields.len(),
                };
                if variant.fields.len() != expected {
                    return Err(
                        "typed destruction variant payload declaration is incomplete".into(),
                    );
                }
                fields(&variant.fields).map(|fields| (variant.tag, fields))
            })
            .collect::<Result<List<_>, Text>>()
            .map(|variants| DropPlan::Sum { owner, variants }),
        TypeKind::Unit => Ok(DropPlan::Ignore),
        TypeKind::Primitive => {
            Err("typed destruction nominal primitive lacks an owned declaration".into())
        }
        _ => Err(format!(
            "typed destruction requires a record, sum, tuple or explicit Drop declaration; found {:?} {}",
            declaration.kind,
            module.get_string(declaration.name).unwrap_or("<unnamed>"),
        ).into()),
    }
}

/// Find a native destructor using the exact specialization receipt, never its
/// generated display name (which is not an injective type identity).
pub fn native_glue(
    module: &VbcModule,
    function: FunctionId,
    args: &[TypeRef],
) -> Option<FunctionId> {
    module.specialized_function_id(function, args)
}

/// Statically verify that `descriptor` is the pure, zero-call canonical
/// `core.collections.list.List.drop` body: checks `needs_drop(T)`, reads each
/// element via `list_storage_read`, drops only `Generic(_)` or trivial values,
/// updates only `self.len` (field 0), and resizes storage to `0` via
/// `list_storage_resize`. Any custom, renamed, side-effecting, or non-zero-resize
/// destructor returns `false` and executes via ordinary `DropPlan::Glue`.
fn is_pure_canonical_list_drop(
    module: &VbcModule,
    function: FunctionId,
    descriptor: &crate::module::FunctionDescriptor,
) -> bool {
    use crate::{
        bytecode::decode_instruction,
        encoding::decode_reg,
        instruction::{Instruction as I, MemSubOpcode, Reg, TypeInspection},
        module::Constant,
    };

    if module.get_string(descriptor.name) != Some("core.collections.list.List.drop") {
        return false;
    }
    let width = descriptor.register_count;
    if descriptor.id != function
        || width == 0
        || width > 64
        || descriptor.params.len() != 1
        || !descriptor.contexts.is_empty()
        || descriptor.closure_capture_count.is_some()
        || descriptor.is_generator
        || descriptor.requires_intrinsic_implementation()
    {
        return false;
    }

    // Decode into (start_pc, end_pc, instruction), supporting both encoded
    // bytecode and in-memory instruction lists used by unit tests.
    let mut decoded: List<(usize, usize, I)> = List::new();
    if let Some(instrs) = descriptor.instructions.as_deref()
        && !instrs.is_empty()
    {
        if instrs.len() > 128 {
            return false;
        }
        for (idx, instr) in instrs.iter().enumerate() {
            decoded.push((idx, idx + 1, instr.clone()));
        }
    } else {
        if !(1..=512).contains(&descriptor.bytecode_length) {
            return false;
        }
        let off = descriptor.bytecode_offset as usize;
        let Some(end) = off.checked_add(descriptor.bytecode_length as usize) else {
            return false;
        };
        let Some(wire) = module.bytecode.get(off..end) else {
            return false;
        };
        let mut pc = 0usize;
        while pc < wire.len() {
            if decoded.len() >= 128 {
                return false;
            }
            let start = pc;
            let Ok(instr) = decode_instruction(wire, &mut pc) else {
                return false;
            };
            decoded.push((start, pc, instr));
        }
    }
    if decoded.is_empty() {
        return false;
    }

    let aliases = |mask: u64, r: Reg| r.0 >= 64 || (mask & (1u64 << r.0)) != 0;
    let mut alias_mask = 1u64; // r0 is the `&mut self` receiver
    for _ in 0..=width {
        let before = alias_mask;
        for (_, _, instr) in &decoded {
            if let I::Mov { dst, src } = instr
                && aliases(alias_mask, *src)
            {
                if dst.0 == 0 || dst.0 >= width {
                    return false;
                }
                alias_mask |= 1u64 << dst.0;
            }
        }
        if alias_mask == before {
            break;
        }
    }

    // Collect every branch / handler target PC so straight-line `known_zero`
    // facts reset conservatively at every control-flow merge point.
    let mut targets: List<usize> = List::new();
    let uses_wire_offsets = descriptor
        .instructions
        .as_deref()
        .is_none_or(|instrs| instrs.is_empty());
    for (idx, (_, end_pc, instr)) in decoded.iter().enumerate() {
        let offset = match instr {
            I::Jmp { offset } | I::JmpIf { offset, .. } | I::JmpNot { offset, .. } => Some(*offset),
            I::TryBegin { handler_offset } => Some(*handler_offset),
            _ => None,
        };
        if let Some(delta) = offset {
            let base = if uses_wire_offsets {
                *end_pc as i64
            } else {
                (idx + 1) as i64
            };
            let target = base + i64::from(delta);
            if target < 0 {
                return false;
            }
            targets.push(target as usize);
        }
    }

    let decode_storage_ops = |bytes: &[u8]| -> Option<(Reg, Reg, Reg)> {
        let mut cursor = 0;
        let dst = decode_reg(bytes, &mut cursor).ok()?;
        let owner = decode_reg(bytes, &mut cursor).ok()?;
        let arg = decode_reg(bytes, &mut cursor).ok()?;
        (cursor == bytes.len()
            && [dst, owner, arg].iter().all(|r| r.0 < width)
            && aliases(alias_mask, owner)
            && !aliases(alias_mask, dst)
            && !aliases(alias_mask, arg))
        .then_some((dst, owner, arg))
    };

    let other = |r: Reg| !aliases(alias_mask, r) && r.0 < width;
    let mut known_zero = 0u64;
    let mut has_needs_drop = false;
    let mut has_storage_read = false;
    let mut has_element_drop = false;
    let mut has_storage_resize = false;

    for (start_pc, _, instr) in &decoded {
        if targets.contains(start_pc) {
            known_zero = 0;
        }
        let valid = match instr {
            I::Mov { dst, src } => {
                if aliases(alias_mask, *dst) != aliases(alias_mask, *src)
                    || dst.0 >= width
                    || src.0 >= width
                {
                    false
                } else {
                    if !aliases(alias_mask, *dst) {
                        if (known_zero & (1u64 << src.0)) != 0 {
                            known_zero |= 1u64 << dst.0;
                        } else {
                            known_zero &= !(1u64 << dst.0);
                        }
                    }
                    true
                }
            }
            I::Nop
            | I::RetV
            | I::TryBegin { .. }
            | I::TryEnd
            | I::RethrowException => true,
            I::Ret { value } => other(*value),
            I::LoadSmallI { dst, value } => {
                if !other(*dst) {
                    false
                } else {
                    if *value == 0 {
                        known_zero |= 1u64 << dst.0;
                    } else {
                        known_zero &= !(1u64 << dst.0);
                    }
                    true
                }
            }
            I::LoadI { dst, value } => {
                if !other(*dst) {
                    false
                } else {
                    if *value == 0 {
                        known_zero |= 1u64 << dst.0;
                    } else {
                        known_zero &= !(1u64 << dst.0);
                    }
                    true
                }
            }
            I::LoadK { dst, const_id } => {
                if !other(*dst) {
                    false
                } else {
                    if matches!(
                        module.get_constant(crate::module::ConstId(*const_id)),
                        Some(Constant::Int(0))
                    ) {
                        known_zero |= 1u64 << dst.0;
                    } else {
                        known_zero &= !(1u64 << dst.0);
                    }
                    true
                }
            }
            I::LoadUnit { dst } | I::LoadTrue { dst } | I::LoadFalse { dst } => {
                if !other(*dst) {
                    false
                } else {
                    known_zero &= !(1u64 << dst.0);
                    true
                }
            }
            I::CmpI { dst, a, b, .. } | I::BinaryI { dst, a, b, .. } => {
                if !(other(*dst) && other(*a) && other(*b)) {
                    false
                } else {
                    known_zero &= !(1u64 << dst.0);
                    true
                }
            }
            I::Not { dst, src } => {
                if !(other(*dst) && other(*src)) {
                    false
                } else {
                    known_zero &= !(1u64 << dst.0);
                    true
                }
            }
            I::TypeInspect {
                dst,
                query: TypeInspection::NeedsDrop,
                type_ref,
            } => {
                if !other(*dst) || !matches!(type_ref, TypeRef::Generic(_)) {
                    false
                } else {
                    has_needs_drop = true;
                    known_zero &= !(1u64 << dst.0);
                    true
                }
            }
            I::GetF {
                dst,
                obj,
                field_idx: 0,
            } => {
                if *obj != Reg(0) || !other(*dst) {
                    false
                } else {
                    known_zero &= !(1u64 << dst.0);
                    true
                }
            }
            I::SetF {
                obj,
                field_idx: 0,
                value,
            } => *obj == Reg(0) && other(*value),
            I::Jmp { .. } => true,
            I::JmpIf { cond, .. } | I::JmpNot { cond, .. } => other(*cond),
            I::DropTyped { src, type_ref } => {
                if !other(*src) {
                    false
                } else if matches!(type_ref, TypeRef::Generic(_)) {
                    has_element_drop = true;
                    known_zero &= !(1u64 << src.0);
                    true
                } else if has_trivial_cleanup(type_ref) {
                    known_zero &= !(1u64 << src.0);
                    true
                } else {
                    false
                }
            }
            I::MemExtended { sub_op, operands } => match MemSubOpcode::from_byte(*sub_op) {
                Some(MemSubOpcode::ListStorageRead) => {
                    if let Some((dst, _, _)) = decode_storage_ops(operands) {
                        has_storage_read = true;
                        known_zero &= !(1u64 << dst.0);
                        true
                    } else {
                        false
                    }
                }
                Some(MemSubOpcode::ListStorageResize) => {
                    if let Some((dst, _, cap)) = decode_storage_ops(operands)
                        && (known_zero & (1u64 << cap.0)) != 0
                    {
                        has_storage_resize = true;
                        known_zero &= !(1u64 << dst.0);
                        true
                    } else {
                        false
                    }
                }
                _ => false,
            },
            _ => false,
        };
        if !valid {
            return false;
        }
    }

    has_needs_drop && has_storage_read && has_element_drop && has_storage_resize
}
