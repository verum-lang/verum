//! Declaration-owned destruction shared by interpreted and native execution.
//! Runtime tags select a declared sum branch; they never establish ownership.
use crate::{
    associated_types::instantiate_storage,
    module::{FunctionId, VbcModule},
    mono::TypeSubstitution,
    types::{BuiltinValueStorage, TypeId, TypeKind, TypeRef},
};
use std::sync::Arc;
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
    let root = instantiate_storage(module, &TypeSubstitution::empty(), ty)
        .map_err(|error| Text::from(error.to_string()))?;
    if !crate::mono::closed_storage(&root) {
        return Err("typed destruction has unresolved declaration witnesses".into());
    }
    build_inner(module, &root, &mut List::new(), &mut 4096)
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

fn build_inner(
    module: &VbcModule,
    ty: &TypeRef,
    active: &mut List<TypeRef>,
    budget: &mut usize,
) -> Result<DropPlan, Text> {
    if *budget == 0 || active.len() >= 64 || active.contains(ty) {
        return Err("typed destruction exceeds the finite declaration plan boundary".into());
    }
    *budget -= 1;
    // A runtime extent still carries its exact element declaration. The storage
    // supplies the initialized prefix; only a fixed extent asserts its length.
    let array = match ty {
        TypeRef::Array { .. } | TypeRef::Instantiated { base: TypeId::ARRAY, .. } => Some(
            ty.array_storage_parts().ok_or("array destruction requires one declared element witness")?
        ),
        _ => None,
    };
    if let Some((element_type, fixed_length)) = array {
        active.push(ty.clone());
        let cleanup = build_inner(module, element_type, active, budget);
        active.pop();
        return Ok(match cleanup? {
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
            active.push(ty.clone());
            let fields = parts
                .iter()
                .map(|part| build_inner(module, part, active, budget))
                .collect::<Result<List<_>, Text>>();
            active.pop();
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
        active.push(ty.clone());
        let element = build_inner(module, element_type, active, budget);
        active.pop();
        return Ok(DropPlan::SequenceStorage {
            fixed_length: None,
            element_type: element_type.clone(),
            element: Heap::new(element?),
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
        let payload = instantiate_storage(module, &substitution, payload)
            .map_err(|error| Text::from(error.to_string()))?;
        active.push(ty.clone());
        let result = build_inner(module, &payload, active, budget);
        active.pop();
        return result;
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
        return Ok(DropPlan::Glue {
            owner,
            standard_record,
            owner_args: match receiver_type.as_ref() {
                TypeRef::Instantiated { args, .. } => args.iter().cloned().collect(),
                _ => List::new(),
            },
            function,
            type_args,
        });
    }
    let substitution = TypeSubstitution::new(&declaration.type_params, args);
    active.push(ty.clone());
    let mut fields = |fields: &[crate::types::FieldDescriptor]| -> Result<List<DropPlan>, Text> {
        fields
            .iter()
            .map(|field| {
                let declared = field.declaration_type.as_ref().ok_or_else(|| {
                    Text::from("typed destruction field lacks declaration evidence")
                })?;
                let declared = instantiate_storage(module, &substitution, declared)
                    .map_err(|error| Text::from(error.to_string()))?;
                build_inner(module, &declared, active, budget)
            })
            .collect()
    };
    let result = match declaration.kind {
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
            let target = instantiate_storage(module, &substitution, target)
                .map_err(|error| Text::from(error.to_string()))?;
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
    };
    active.pop();
    result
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
