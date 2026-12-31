//! Synchrony of fresh records. A constructor from parameters proves an
//! initial prefix. A nullary constructor returning a tree of closures must
//! prove the entire body, including transfer of every fresh allocation.
use verum_common::{List, ResourceDiscipline};
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction, Reg, TypeId, TypeRef, VbcModule,
    bytecode::decode_instruction,
    drop_plan::DropPlan,
    source_declaration_integrity::validate_type_descriptor,
    types::{TypeDescriptor, TypeKind},
};

fn declaration(module: &VbcModule, id: TypeId) -> Option<&TypeDescriptor> {
    let record = module.get_type(id)?;
    if id.is_builtin()
        || record.id != id
        || record.kind != TypeKind::Record
        || record.drop_fn.is_some()
        || !record.type_params.is_empty()
        || record.resource_discipline != ResourceDiscipline::Unrestricted
        || record.fields.is_empty()
    {
        return None;
    }
    record
        .fields
        .iter()
        .all(|field| {
            let TypeRef::Concrete(t) = field.type_ref else {
                return false;
            };
            (t.is_numeric() || matches!(t, TypeId::TEXT | TypeId::CHAR | TypeId::BOOL))
                && field.declaration_type.as_ref() == Some(&field.type_ref)
        })
        .then_some(record)
}

/// A closure allocation does not invoke its body. Only admit the current
/// explicit empty environment and lexical witnesses of this exact creator.
fn closed_environment(
    module: &VbcModule,
    creator: &FunctionDescriptor,
    id: FunctionId,
    witnesses: &[TypeRef],
    arity: usize,
) -> bool {
    let Some(target) = module.get_function(id) else {
        return false;
    };
    target.id == id
        && target.has_source_body
        && target.has_definition()
        && target.closure_capture_count == Some(0)
        && target.invocation_type_params == 0
        && target.callable_parameter_count() == Some(arity)
        && target.contexts.is_empty()
        && !target.is_generator
        && !target.properties.intersects(
            verum_vbc::types::PropertySet::ASYNC | verum_vbc::types::PropertySet::GENERATOR,
        )
        && witnesses.len() == creator.type_params.len()
        && witnesses.len() == target.type_params.len()
        && witnesses
            .iter()
            .zip(&target.type_params)
            .zip(&creator.type_params)
            .all(|((ty, inner), outer)| inner.id == outer.id && *ty == TypeRef::Generic(outer.id))
}

/// Every open record owns a distinct live register. A completed child must
/// be moved into the next field immediately. No branch, callback, capture,
/// overwrite or cleanup can hide between construction and the final return.
fn closed_constructor(
    module: &VbcModule,
    function: &FunctionDescriptor,
    body: &[Instruction],
) -> Option<usize> {
    use Instruction::*;
    let [ops @ .., Ret { value }] = body else {
        return None;
    };
    if !function.source_signature.as_ref()?.params.is_empty()
        || !function.semantic_parameter_types()?.is_empty()
        || function.semantic_return.as_ref()? != &function.return_type
        || value.0 >= function.register_count
    {
        return None;
    }
    let (ops, result) = match ops {
        [prefix @ .., Mov { dst, src }] if dst == value => (prefix, *src),
        _ => (ops, *value),
    };
    let mut open: List<(Reg, &TypeDescriptor, usize)> = List::new();
    let mut ready = None;
    for op in ops {
        if let Some(child) = ready.take() {
            let SetF {
                obj,
                field_idx,
                value,
            } = op
            else {
                return None;
            };
            let (parent, record, next) = open.last_mut()?;
            if obj != parent || *field_idx as usize != *next || *value != child {
                return None;
            }
            *next += 1;
            if *next == record.fields.len() {
                ready = Some(open.pop()?.0);
            }
            continue;
        }
        let expected = match open.last() {
            None => &function.return_type,
            Some((_, record, next)) => {
                let field = record.fields.get(*next)?;
                if field.declaration_type.as_ref()? != &field.type_ref {
                    return None;
                }
                &field.type_ref
            }
        };
        let fresh = |dst: &Reg| {
            dst.0 < function.register_count && open.iter().all(|(parent, _, _)| parent != dst)
        };
        match op {
            New {
                dst,
                type_id,
                field_count,
            } if fresh(dst) => {
                let id = TypeId(*type_id);
                let arity = match expected {
                    TypeRef::Concrete(base) if *base == id => 0,
                    TypeRef::Instantiated { base, args } if *base == id => args.len(),
                    _ => return None,
                };
                let record = module.get_type(id)?;
                if id.is_builtin()
                    || record.id != id
                    || record.kind != TypeKind::Record
                    || record.is_transparent_wrapper
                    || record.drop_fn.is_some()
                    || record.clone_fn.is_some()
                    || record.resource_discipline != ResourceDiscipline::Unrestricted
                    || record.type_params.len() != arity
                    || record.fields.is_empty()
                    || record.fields.len() != *field_count as usize
                    || !matches!(
                        &record.source_declaration.as_ref()?.body,
                        verum_ast::TypeDeclBody::Record(_)
                    )
                {
                    return None;
                }
                validate_type_descriptor(record, &module.strings).ok()?;
                open.push((*dst, record, 0));
            }
            NewClosure {
                dst,
                func_id,
                captures,
                owns_captures: true,
                capture_types: Some(types),
                lexical_types,
            } if fresh(dst) && captures.is_empty() && types.is_empty() => {
                let TypeRef::Function {
                    is_async: false,
                    params,
                    contexts,
                    ..
                } = expected
                else {
                    return None;
                };
                if open.is_empty()
                    || !contexts.is_empty()
                    || !closed_environment(
                        module,
                        function,
                        FunctionId(*func_id),
                        lexical_types,
                        params.len(),
                    )
                {
                    return None;
                }
                ready = Some(*dst);
            }
            _ => return None,
        }
    }
    (open.is_empty() && ready == Some(result)).then_some(body.len())
}

pub(super) fn local_cleanup(module: &VbcModule, ty: &TypeRef, plan: &DropPlan) -> bool {
    let (
        TypeRef::Concrete(id),
        DropPlan::Record {
            owner,
            owner_args,
            fields,
            ..
        },
    ) = (ty, plan)
    else {
        return false;
    };
    id == owner
        && owner_args.is_empty()
        && declaration(module, *id).is_some_and(|record| {
            fields.len() == record.fields.len()
                && fields.iter().zip(&record.fields).all(|(drop, field)| {
                    if field.type_ref == TypeRef::Concrete(TypeId::TEXT) {
                        matches!(drop, DropPlan::Text)
                    } else {
                        matches!(drop, DropPlan::Ignore)
                    }
                })
        })
}

/// Return the number of proved instructions. Without an entry constructor,
/// all instructions still go through the normal per-operation checks.
pub(super) fn checked_prefix(
    module: &VbcModule,
    function: &FunctionDescriptor,
    body: &[Instruction],
) -> Option<usize> {
    use Instruction::*;
    let first = body
        .iter()
        .take_while(|op| matches!(op, TryBegin { .. }))
        .count();
    let Some(New {
        dst,
        type_id,
        field_count,
    }) = body.get(first)
    else {
        return Some(0);
    };
    if function.params.is_empty() {
        return closed_constructor(module, function, body);
    }
    let record = declaration(module, TypeId(*type_id))?;
    let parameters = function.semantic_parameter_types()?;
    let fresh = |reg: u16| usize::from(reg) >= parameters.len() && reg < function.register_count;
    if !fresh(dst.0) || *field_count as usize != record.fields.len() {
        return None;
    }
    let mut next = first + 1;
    for (index, field) in record.fields.iter().enumerate() {
        let copy = match body.get(next)? {
            op @ CloneTyped {
                dst: temp,
                src,
                type_ref,
            } if temp != dst
                && fresh(temp.0)
                && *type_ref == field.type_ref
                && super::local_instruction(module, op) =>
            {
                next += 1;
                Some((temp, src))
            }
            _ => None,
        };
        let SetF {
            obj,
            field_idx,
            value,
        } = body.get(next)?
        else {
            return None;
        };
        if obj != dst || *field_idx as usize != index {
            return None;
        }
        let source = match copy {
            Some((temp, src)) if temp == value => src,
            None if field.type_ref != TypeRef::Concrete(TypeId::TEXT) => value,
            _ => return None,
        };
        let slot = usize::from(source.0);
        if parameters.get(slot)?.as_ref()? != &field.type_ref
            || function.params.get(slot)?.type_ref != field.type_ref
        {
            return None;
        }
        next += 1;
    }

    // No alternate entry into a partially initialized object. Wire jumps
    // and handler offsets are relative to the end of the encoded operation.
    // Re-read exact boundaries only for constructors with control transfers.
    let displacement = |op: &Instruction| match op {
        Jmp { offset }
        | JmpNot { offset, .. }
        | TryBegin {
            handler_offset: offset,
        } => Some(*offset),
        _ => None,
    };
    if body.iter().any(|op| displacement(op).is_some()) {
        let start = function.bytecode_offset as usize;
        let bytes = module
            .bytecode
            .get(start..start.checked_add(function.bytecode_length as usize)?)?;
        let mut cursor = 0;
        let mut starts = List::with_capacity(body.len() - next);
        let mut targets = List::new();
        for (index, op) in body.iter().enumerate() {
            if index >= next {
                starts.push(cursor);
            }
            decode_instruction(bytes, &mut cursor).ok()?;
            if let Some(offset) = displacement(op) {
                targets.push(cursor.checked_add_signed(offset as isize)?);
            }
        }
        if targets
            .iter()
            .any(|target| starts.binary_search(target).is_err())
        {
            return None;
        }
    }
    Some(next)
}
