//! An archived declaration alone does not say where a result's loans came
//! from. Replay the paired executable's construction of a fresh aggregate.
//! The caller still checks the resulting field graph against its instantiated
//! types and requires complete, evaluated origins for each argument.
use super::*;
use crate::context::{ReturnedValue, ReturnedValueNode as Node};
use verum_common::{
    ResourceDiscipline,
    value_use::{DuplicationOperation, ValueUseOperation, ValueUseSite},
};
use verum_vbc::instruction::CompareOp;

/// A register either holds a completed node, or a fresh object to which
/// fields can be attached exactly once. A move consumes the old binding.
/// This is a flat graph, bounded by the checked instruction stream.
enum Slot {
    Complete(usize),
    Building {
        id: TypeId,
        tag: Option<u32>,
        fields: List<Option<usize>>,
    },
}

fn aggregate(
    module: &VbcModule,
    graph: &mut ReturnedValue,
    parameters: &[verum_vbc::module::ParamDescriptor],
    id: TypeId,
    tag: Option<u32>,
    fields: &[Option<usize>],
) -> Option<usize> {
    let ty = module.get_type(id)?;
    if ty.id != id
        || ty.drop_fn.is_some()
        || !matches!(ty.type_params.as_slice(), [p] if p.id == TypeParamId(0))
    {
        return None;
    }
    let owner = nominal(module, ty)?;
    let (case, declared) = match tag {
        None if ty.kind == TypeKind::Record => (None, ty.fields.as_slice()),
        Some(tag) if ty.kind == TypeKind::Sum => {
            let mut variants = ty.variants.iter().filter(|v| v.tag == tag);
            let variant = variants.next()?;
            if variants.next().is_some() {
                return None;
            }
            let name = module.get_string(variant.name)?.into();
            match variant.kind {
                VariantKind::Unit
                    if fields.is_empty()
                        && variant.fields.is_empty()
                        && variant.payload.is_none() =>
                {
                    graph.nodes.push(Node::Variant {
                        owner,
                        name,
                        fields: List::new(),
                    });
                    return Some(graph.nodes.len() - 1);
                }
                VariantKind::Record => (Some(name), variant.fields.as_slice()),
                _ => return None,
            }
        }
        _ => return None,
    };
    if declared.len() != fields.len() {
        return None;
    }
    let fields = declared
        .iter()
        .zip(fields)
        .map(|(field, child)| {
            let child = (*child)?;
            let slot = field.declaration_type.as_ref()?;
            if slot != &field.type_ref {
                return None;
            }
            // Check the executable field types here, before the source checker
            // independently instantiates this graph in the caller's environment.
            match graph.nodes.get(child)? {
                Node::Parameter(index) if slot == &parameters.get(*index)?.type_ref => {}
                Node::Literal(crate::Type::Bool) if slot == &TypeRef::Concrete(TypeId::BOOL) => {}
                Node::Record { owner, .. } | Node::Variant { owner, .. } => {
                    let (nested, _) = formals(slot)?;
                    if nominal(module, module.get_type(nested)?)? != *owner {
                        return None;
                    }
                }
                _ => return None,
            }
            Some((module.get_string(field.name)?.into(), child))
        })
        .collect::<Option<List<_>>>()?;
    graph.nodes.push(Node::Record {
        owner,
        case,
        fields,
    });
    Some(graph.nodes.len() - 1)
}

/// Recognize the checked generic handoff as one producer. The unrestricted
/// branch duplicates only the argument. The move branch clears that same
/// argument before either cleanup exit. No scratch register may overwrite
/// another live value.
fn handoff(
    ops: &[Instruction],
    registers: &[Option<Slot>],
    input: Reg,
    formal: &TypeRef,
) -> Option<(Reg, usize)> {
    use Instruction::*;
    let [
        TypeResource {
            dst: mode,
            type_ref,
        },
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
            src: moved_from,
        },
        LoadUnit { dst: cleared },
        Jmp { offset: 2 },
        CloneTyped {
            dst: cloned,
            src: cloned_from,
            type_ref: clone_ty,
        },
        ..,
    ] = ops
    else {
        return None;
    };
    if formal != type_ref
        || formal != clone_ty
        || *moved_from != input
        || *cleared != input
        || *cloned_from != input
        || moved != cloned
        || *unknown != ResourceDiscipline::Unknown as i64
        || *unrestricted != ResourceDiscipline::Unrestricted as i64
        || tag != mode
        || threshold != zero
        || check != known
        || resource != mode
        || expected != one
        || copy != branch
        || mode == zero
        || mode == known
        || mode == one
    {
        return None;
    }
    for r in [mode, zero, known, one, copy, moved] {
        if r.0 <= input.0 || registers.get(usize::from(r.0))?.is_some() {
            return None;
        }
    }
    Some((*moved, 11))
}

fn constructor(
    module: &VbcModule,
    f: &FunctionDescriptor,
    formal: &TypeRef,
) -> Option<ReturnedValue> {
    use Instruction::*;
    let bytes = code(module, f)?;
    let mut ops = decode_instructions(bytes).ok()?;
    verum_vbc::bytecode::jump_offsets_to_instr_indices(&mut ops);
    // The final formal is the only input requiring a generic handoff.
    // A preceding numeric scalar can be stored directly from its argument.
    let payload = Reg(u16::try_from(f.params.len().checked_sub(1)?).ok()?);
    let plan = f.value_uses.as_ref()?;
    let [usage] = plan.uses.as_slice() else {
        return None;
    };
    if !plan.matches_body(&ops)
        || !plan.matches_signature(f)
        || usage.operand != payload
        || usage.declaration_type.as_ref() != Some(formal)
        || usage.event.destination.is_some()
        || usage.event.site != ValueUseSite::Local
        || !matches!(
            (&usage.event.operation, formal),
            (ValueUseOperation::Unknown, TypeRef::Generic(_))
                | (
                    ValueUseOperation::Copy(DuplicationOperation::ValueCopy),
                    TypeRef::Function { .. }
                )
        )
    {
        return None;
    }
    let [
        TryBegin { handler_offset },
        body @ ..,
        TryEnd,
        Ret { value },
        DropTyped {
            src: retired,
            type_ref: unwind,
        },
        RethrowException,
    ] = ops.as_slice()
    else {
        return None;
    };
    if *handler_offset != i32::try_from(ops.len() - 2).ok()?
        || *retired != payload
        || unwind != formal
    {
        return None;
    }
    // Normal return retires all arguments in reverse order. Only the
    // generic payload needs cleanup on unwind. The prefix was checked
    // against both the source scalar and its trivial executable drop plan.
    let (body, cleanup) = body.split_at(body.len().checked_sub(f.params.len())?);
    for (index, (parameter, drop)) in f.params.iter().zip(cleanup.iter().rev()).enumerate() {
        if !matches!(drop, DropTyped { src, type_ref }
            if usize::from(src.0) == index && *type_ref == parameter.type_ref)
        {
            return None;
        }
    }
    let mut graph = ReturnedValue {
        nodes: (0..f.params.len()).map(Node::Parameter).collect(),
        result: 0,
        locals: List::new(),
        writes: List::new(),
    };
    let mut regs = List::from_iter((0..f.register_count).map(|_| None));
    for (index, slot) in regs.iter_mut().take(usize::from(payload.0)).enumerate() {
        *slot = Some(Slot::Complete(index));
    }
    let mut input = false;
    let mut pc = 0;
    while let Some(op) = body.get(pc) {
        let (dst, slot, size) = match op {
            New {
                dst,
                type_id,
                field_count,
            }
            | MakeVariantTyped {
                dst,
                type_id,
                field_count,
                ..
            } => {
                let count = usize::try_from(*field_count).ok()?;
                if count > body.len() {
                    return None;
                }
                let tag = if let MakeVariantTyped { tag, .. } = op {
                    Some(*tag)
                } else {
                    None
                };
                let id = TypeId(*type_id);
                let slot = if count == 0 {
                    Slot::Complete(aggregate(module, &mut graph, &f.params, id, tag, &[])?)
                } else {
                    Slot::Building {
                        id,
                        tag,
                        fields: List::from_iter((0..count).map(|_| None)),
                    }
                };
                (*dst, slot, 1)
            }
            LoadTrue { dst } | LoadFalse { dst } => {
                graph.nodes.push(Node::Literal(crate::Type::Bool));
                (*dst, Slot::Complete(graph.nodes.len() - 1), 1)
            }
            TypeResource { .. } if !input => {
                let (dst, size) = handoff(&body[pc..], &regs, payload, formal)?;
                // The producer indexes CloneTyped in the whole function,
                // including the leading TryBegin.
                if usize::try_from(usage.instruction).ok()? != pc + size {
                    return None;
                }
                input = true;
                (dst, Slot::Complete(usize::from(payload.0)), size)
            }
            Mov { dst, src } => (*dst, regs.get_mut(usize::from(src.0))?.take()?, 1),
            SetF {
                obj,
                field_idx,
                value,
            }
            | SetVariantData {
                variant: obj,
                field: field_idx,
                value,
            } => {
                let Slot::Complete(node) = regs.get_mut(usize::from(value.0))?.take()? else {
                    return None;
                };
                let Slot::Building {
                    id,
                    tag,
                    mut fields,
                } = regs.get_mut(usize::from(obj.0))?.take()?
                else {
                    return None;
                };
                if tag.is_some() != matches!(op, SetVariantData { .. })
                    || fields.get_mut(*field_idx as usize)?.replace(node).is_some()
                {
                    return None;
                }
                let slot = if fields.iter().all(Option::is_some) {
                    Slot::Complete(aggregate(module, &mut graph, &f.params, id, tag, &fields)?)
                } else {
                    Slot::Building { id, tag, fields }
                };
                (*obj, slot, 1)
            }
            _ => return None,
        };
        if dst.0 <= payload.0 || regs.get_mut(usize::from(dst.0))?.replace(slot).is_some() {
            return None;
        }
        pc += size;
    }
    let Slot::Complete(result) = regs.get_mut(usize::from(value.0))?.take()? else {
        return None;
    };
    if !input || regs.iter().any(Option::is_some) {
        return None;
    }
    // Require exact byte destinations as well as the canonical instruction
    // graph. Invalid displacements must never be accepted as instruction IDs.
    let mut wire = List::new().into();
    verum_vbc::bytecode::encode_instructions_with_fixup(&ops, &mut wire);
    if wire.as_slice() != bytes {
        return None;
    }
    let Node::Record {
        owner, case: None, ..
    } = graph.nodes.get(result)?
    else {
        return None;
    };
    if nominal(module, module.get_type(f.parent_type?)?)? != *owner {
        return None;
    }
    graph.result = result;
    Some(graph)
}

fn replay_record_constructor_impl<M: crate::core_metadata_index::MetadataLookup>(
    meta: &M,
    name: &Text,
) -> Option<ReturnedValue> {
    use verum_ast::ty::TypeKind as Syntax;
    let decl = meta.md_function(name.as_str())?;
    let parent = decl.parent_type.as_ref()?;
    let sig = decl.source_signature.as_ref()?;
    if !matches!(sig.params.len(), 1 | 2) || sig.params.len() != decl.params.len() {
        return None;
    }
    let [binder] = decl.impl_generic_names.as_slice() else {
        return None;
    };
    let [generic] = decl.generic_params.as_slice() else {
        return None;
    };
    let owner = decl
        .origin_module_path
        .as_ref()
        .unwrap_or(&decl.module_path);
    if meta.md_version() != super::super::CORE_METADATA_VERSION
        || !sig.generics.is_empty()
        || !matches!(&sig.return_type.as_ref()?.kind,Syntax::Path(path) if matches!(path.segments.as_slice(),[verum_ast::PathSegment::SelfValue]))
        || decl.intrinsic_id.is_some()
        || *name != decl.name
        || parent.rsplit_once('.').map(|(module, _)| module) != Some(owner.as_str())
        || !meta.md_type(parent.as_str()).is_some_and(|ty| {
            nominal_declaring_key(ty) == *parent
                && matches!(ty.kind, TypeDescriptorKind::Record { .. })
        })
            || *name != verum_common::qualified_name::qualify_module_name(parent, &sig.name.name)
            || generic.name != *binder
            || generic.pid != Some(0)
            || generic.default.is_some()
            || !generic.bounds.is_empty()
            || !generic.type_bounds.is_empty()
            || decl.return_type.as_str() != format!("{parent}<__generic_0>")
        {
            return None;
        }
        let input = TypeRef::Generic(TypeParamId(0));
        let generic_name = |ty: &verum_ast::ty::Type| matches!(&ty.kind,Syntax::Path(path) if path.as_ident().is_some_and(|id| id.name==*binder));
        let mut parameters = List::new();
        for (index, (param, row)) in sig.params.iter().zip(&decl.params).enumerate() {
            let FunctionParamKind::Regular {
                pattern,
                ty,
                default_value: None,
            } = &param.kind
            else {
                return None;
            };
            let verum_ast::PatternKind::Ident {
                by_ref: false,
                mutable: false,
                name: binding,
                subpattern: None,
            } = &pattern.kind
            else {
                return None;
            };
            if !param.attributes.is_empty()
                || row.name != binding.name
                || row.has_default
                || row.default_literal.is_some()
            {
                return None;
            }
            let formal = match &ty.kind {
                Syntax::Int | Syntax::Float | Syntax::Path(_) if index + 1 < sig.params.len() => {
                    let spelling = match &ty.kind {
                        Syntax::Int => "Int",
                        Syntax::Float => "Float",
                        Syntax::Path(path) => path.as_ident()?.name.as_str(),
                        _ => unreachable!(),
                    };
                    let id = TypeId::from_well_known_scalar_name(spelling)?;
                    let ty = TypeRef::Concrete(id);
                    if !id.is_numeric()
                        || row.ty.as_str() != spelling
                        || !verum_vbc::drop_plan::has_trivial_cleanup(&ty)
                    {
                        return None;
                    }
                    ty
                }
                Syntax::Function {
                    is_async: false,
                    params,
                    return_type,
                    calling_convention: None,
                    contexts,
                } if sig.params.len() == 1
                    && params.is_empty()
                    && contexts.requirements.is_empty()
                    && generic_name(return_type)
                    && row.ty == "fn() -> __generic_0" =>
                {
                    TypeRef::Function {
                        is_async: false,
                        params: Default::default(),
                        return_type: Box::new(input.clone()),
                        contexts: Default::default(),
                    }
                }
                _ if index + 1 == sig.params.len()
                    && generic_name(ty)
                    && row.ty == "__generic_0" =>
                {
                    input.clone()
                }
                _ => return None,
            };
            parameters.push(formal);
        }
        let formal = parameters.last()?;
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
                    .is_some_and(|source| source.span == sig.span)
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
        let semantic = f.semantic_params.as_ref()?;
        if f.params.len() != parameters.len() || semantic.len() != parameters.len() {
            return None;
        }
        for (index, abi) in f.params.iter().enumerate() {
            if abi.is_mut
                || abi.default.is_some()
                || module.get_string(abi.name)? != decl.params[index].name.as_str()
                || abi.type_ref != parameters[index]
                || semantic[index].as_ref() != Some(&parameters[index])
            {
                return None;
            }
        }
        let [symbol] = f.type_params.as_slice() else {
            return None;
        };
        let (id, _) = formals(&f.return_type)?;
        let record = module.get_type(id)?;
        let identity = f.source_definition.as_ref()?;
        if targets.next().is_some()
            || f.id.0 as usize != index
            || !Definition::selected(&module, f)?.matches_header(meta, Some(parent))
            || !f.owned_value_parameters
            || !f.is_generic
            || f.invocation_type_params != 0
            || f.instructions.is_some()
            || f.intrinsic_name.is_some()
            || identity.version != verum_ast::source_definition::VERSION
            || identity.implementation_scope.is_none()
            || module
                .function_variants
                .iter()
                .any(|v| v.function_id == f.id)
            || module.get_string(symbol.name)? != binder.as_str()
            || symbol.id != TypeParamId(0)
            || !symbol.bounds.is_empty()
            || !symbol.type_bounds.is_empty()
            || symbol.default.is_some()
            || f.source_receiver.as_ref() != Some(&f.return_type)
            || f.parent_type != Some(id)
            || record.id != id
            || record.kind != TypeKind::Record
            || (parameters.len() == 2
                && (record.resource_discipline != ResourceDiscipline::Unrestricted
                    || record.fields.len() != 2))
            || nominal(&module, record)? != *parent
        {
            return None;
        }
        constructor(&module, f, formal)
}

impl CoreMetadata {
    /// Replay a static record constructor with one type binder. The input
    /// is the payload, optionally preceded by a direct numeric field, or a
    /// single zero-argument factory producing that payload. Declaration,
    /// executable and result graph must agree about all inputs.
    pub(crate) fn replay_record_constructor(&self, name: &Text) -> Option<ReturnedValue> {
        replay_record_constructor_impl(self, name)
    }
}

impl crate::core_metadata_index::CoreMetadataIndex {
    pub(crate) fn replay_record_constructor(&self, name: &Text) -> Option<ReturnedValue> {
        replay_record_constructor_impl(self, name)
    }
}
