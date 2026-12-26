//! A selected call can return a closed sum even when its generic declaration
//! has no global synchrony proof. Replay the numeric path with both witnesses.
//! This is a call-site proof only. It never changes the exported function type.
use super::{by_name_edge, eligible};
use crate::core_metadata::{
    CoreMetadata, FunctionDescriptor, TypeDescriptorKind, nominal_declaring_key,
};
use verum_ast::FunctionDecl;
use verum_common::{List, ResourceDiscipline, Text};
use verum_vbc::{
    FunctionId, Instruction, Reg, TypeRef, VbcModule,
    bytecode::decode_instruction,
    drop_plan,
    type_layout::{NumericRepresentation, scalar_bitcast_with},
    types::{TypeKind, VariantKind},
};

fn definition<'a>(
    module: &'a VbcModule,
    descriptor: &FunctionDescriptor,
) -> Option<(&'a verum_vbc::FunctionDescriptor, &'a [u8])> {
    let mut matches = module
        .functions
        .iter()
        .enumerate()
        .filter(|(_, f)| module.get_string(f.name) == Some(descriptor.name.as_str()));
    let (slot, f) = matches.next()?;
    let source = f.source_signature.as_ref()?;
    let identity = f.declaration_identity.as_ref()?;
    let owner = descriptor
        .origin_module_path
        .as_ref()
        .unwrap_or(&descriptor.module_path);
    if matches.next().is_some()
        || descriptor.module_path.as_str() != module.name.as_str()
        || descriptor.name
            != verum_common::qualified_name::qualify_module_name(owner, &source.name.name)
        || descriptor.source_signature.as_ref() != Some(source)
        || descriptor.is_async
        || descriptor.is_const
        || descriptor.parent_type.is_some()
        || descriptor.params.len() != 1
        || !descriptor.contexts.is_empty()
        || slot != f.id.0 as usize
        || !f.has_source_body
        || !f.has_definition()
        || !eligible(source)
        || identity.lexical_parent.is_some()
        || module.get_string(identity.source_name)? != source.name.name.as_str()
        || f.parent_type.is_some()
        || f.source_receiver.is_some()
        || f.is_generator
        || f.is_const
        || f.closure_capture_count.is_some()
        || f.suspend_point_count != 0
        || !f.contexts.is_empty()
        || f.properties
            .intersects(verum_vbc::PropertySet::ASYNC | verum_vbc::PropertySet::GENERATOR)
        || f.params.len() != 1
        || source.params.len() != 1
        || f.params[0].default.is_some()
        || f.type_params.len() != source.generics.len()
        || f.type_params.len() != descriptor.generic_params.len()
        || f.type_params
            .iter()
            .zip(&descriptor.generic_params)
            .enumerate()
            .any(|(i, (p, s))| usize::from(p.id.0) != i || s.pid != Some(p.id.0))
        || f.semantic_params.as_deref() != Some(&[Some(f.params[0].type_ref.clone())][..])
        || f.semantic_return.as_ref() != Some(&f.return_type)
        || module
            .function_variants
            .iter()
            .any(|v| v.function_id == f.id)
        || f.bytecode_length > 512
        || !(1..=64).contains(&f.register_count)
    {
        return None;
    }
    let start = f.bytecode_offset as usize;
    Some((
        f,
        module
            .bytecode
            .get(start..start.checked_add(f.bytecode_length as usize)?)?,
    ))
}

fn call_target<'a, M: crate::core_metadata_index::MetadataLookup>(
    metadata: &'a M,
    module: &VbcModule,
    id: u32,
) -> Option<&'a FunctionDescriptor> {
    let mut rows = module
        .external_function_names
        .iter()
        .filter(|(fid, _)| fid.0 == id);
    let target = if by_name_edge(id) {
        let name = module.get_string(rows.next()?.1)?;
        if rows.next().is_some() || module.get_function(FunctionId(id)).is_some() {
            return None;
        }
        name
    } else {
        if rows.next().is_some() {
            return None;
        }
        let f = module.get_function(FunctionId(id))?;
        if f.id.0 != id || !f.has_source_body || !f.has_definition() {
            return None;
        }
        module.get_string(f.name)?
    };
    let selected = metadata.md_function(target)?;
    (selected.name.as_str() == target
        && (by_name_edge(id) || selected.module_path.as_str() == module.name.as_str()))
    .then_some(selected)
}

// The projection used for contradiction reporting needs only the first
// operation. A positive synchrony proof must also verify both exits, the
// source of the returned value, and every cleanup, including unwind.
fn transfer(module: &VbcModule, descriptor: &FunctionDescriptor) -> Option<()> {
    use Instruction::*;
    let (f, bytes) = definition(module, descriptor)?;
    let [s, d] = f.type_params.as_slice() else {
        return None;
    };
    let from = TypeRef::Generic(s.id);
    let to = TypeRef::Generic(d.id);
    if s.id == d.id || f.params[0].type_ref != from || f.return_type != to {
        return None;
    }
    let mut pc = 0;
    let TryBegin { handler_offset } = decode_instruction(bytes, &mut pc).ok()? else {
        return None;
    };
    let handler = pc.checked_add(usize::try_from(handler_offset).ok()?)?;
    let ScalarBitcast {
        src: Reg(0),
        dst,
        source,
        target,
    } = decode_instruction(bytes, &mut pc).ok()?
    else {
        return None;
    };
    if source != from || target != to || dst.0 == 0 || dst.0 >= f.register_count {
        return None;
    }
    let Mov { src, dst: out } = decode_instruction(bytes, &mut pc).ok()? else {
        return None;
    };
    if src != dst || out.0 == 0 || out.0 >= f.register_count {
        return None;
    }
    let cleanup = DropTyped {
        src: Reg(0),
        type_ref: from,
    };
    (decode_instruction(bytes, &mut pc).ok()? == cleanup
        && decode_instruction(bytes, &mut pc).ok()? == TryEnd
        && decode_instruction(bytes, &mut pc).ok()? == (Ret { value: out })
        && pc == handler
        && decode_instruction(bytes, &mut pc).ok()? == cleanup
        && decode_instruction(bytes, &mut pc).ok()? == RethrowException
        && pc == bytes.len())
    .then_some(())
}

#[derive(Clone, Copy, PartialEq)]
enum Value {
    Empty,
    Scalar,
    Test,
    Payload,
    Pending,
    Unit,
    Populated,
}

fn sum_tags(module: &VbcModule, base: verum_vbc::TypeId, result: &Text) -> Option<(u32, u32)> {
    let sum = module.get_type(base)?;
    let namespace = verum_vbc::module::declaration_origin(&module.name, sum.origin_module, |i| {
        module.get_string(i)
    })
    .ok()?;
    if sum.id != base
        || sum.kind != TypeKind::Sum
        || sum.drop_fn.is_some()
        || sum.resource_discipline != ResourceDiscipline::Unrestricted
        || verum_vbc::module::qualify_module_name(namespace, module.get_string(sum.name)?)
            != result.as_str()
    {
        return None;
    }
    let [binder] = sum.type_params.as_slice() else {
        return None;
    };
    let [a, b] = sum.variants.as_slice() else {
        return None;
    };
    let (unit, item) = if a.kind == VariantKind::Unit {
        (a, b)
    } else {
        (b, a)
    };
    let [field] = item.fields.as_slice() else {
        return None;
    };
    if unit.kind != VariantKind::Unit
        || unit.arity != 0
        || !unit.fields.is_empty()
        || unit.payload.is_some()
        || unit.tag == item.tag
        || item.kind != VariantKind::Tuple
        || item.arity != 1
        || item.payload.is_some()
        || field.type_ref != TypeRef::Generic(binder.id)
        || field.declaration_type.as_ref() != Some(&field.type_ref)
    {
        return None;
    }

    Some((unit.tag, item.tag))
}

fn synchronous_scalar_sum_impl<M: crate::core_metadata_index::MetadataLookup>(
    meta: &M,
    owner: &Text,
    source: &FunctionDecl,
    input: TypeRef,
    result: &Text,
    output: TypeRef,
) -> Option<()> {
    use Instruction::*;
    if !eligible(source)
        || source.generics.len() != 1
        || source.params.len() != 1
        || !matches!(
            (&input, &output),
            (TypeRef::Concrete(_), TypeRef::Concrete(_))
        )
        || !drop_plan::has_trivial_cleanup(&input)
        || !drop_plan::has_trivial_cleanup(&output)
    {
        return None;
    }
    let (NumericRepresentation::Integer { .. }, _) =
        scalar_bitcast_with(&input, &output, |_| None).ok()??
    else {
        return None;
    };
    let name = verum_common::qualified_name::qualify_module_name(owner, &source.name.name);
    let selected = meta.md_function(name.as_str())?;
    let declared = meta.md_type(result.as_str())?;
    if selected.name != name
        || selected.source_signature.as_deref() != Some(source)
        || selected
            .origin_module_path
            .as_ref()
            .unwrap_or(&selected.module_path)
            != owner
        || nominal_declaring_key(declared) != *result
        || !matches!(declared.kind, TypeDescriptorKind::Variant { .. })
        || declared.generic_params.len() != 1
    {
        return None;
    }
    let loader = meta.md_runtime_archive()?;
    let module = meta.md_paired_member(loader, &selected.module_path)?;
        let (f, bytes) = definition(&module, selected)?;
        let [type_arg] = f.type_params.as_slice() else {
            return None;
        };
        let param = TypeRef::Generic(type_arg.id);
        let TypeRef::Instantiated { base, args } = &f.return_type else {
            return None;
        };
        if args.as_slice() != [param.clone()] || f.params[0].type_ref != input {
            return None;
        }
        let (unit_tag, item_tag) = sum_tags(&module, *base, result)?;
        let mut code = List::new();
        let mut pc = 0;
        while pc < bytes.len() {
            let start = pc;
            let op = decode_instruction(bytes, &mut pc).ok()?;
            code.push((start, pc, op));
        }
        // A short-circuit test can skip its right operand and jump directly
        // to the final test of the same register. Keep those facts apart
        // until the split into the two constructor paths.
        let mut registers = [Value::Empty; 64];
        registers[0] = Value::Scalar;
        let mut branch = None;
        let mut short_circuit = None;
        let mut index = 0;
        let mut forked = false;
        let mut read = false;
        let mut converted = false;
        let mut first = None;
        let mut reached = verum_common::Set::new();
        loop {
            let (_, next, op) = code.get(index)?;
            reached.insert(index);
            index += 1;
            let destination = |offset: i32| {
                let pos = next.checked_add(usize::try_from(offset).ok()?)?;
                code.binary_search_by_key(&pos, |row| row.0).ok()
            };
            let get = |reg: Reg| registers.get(usize::from(reg.0)).copied();
            let (dst, value) = match op {
                Mov { dst, src } => {
                    let v = get(*src)?;
                    if !matches!(
                        v,
                        Value::Scalar | Value::Test | Value::Unit | Value::Populated
                    ) {
                        return None;
                    }
                    (*dst, v)
                }
                LoadI { dst, .. } => (*dst, Value::Scalar),
                CmpI { dst, a, b, .. }
                    if get(*a)? == Value::Scalar && get(*b)? == Value::Scalar =>
                {
                    (*dst, Value::Test)
                }
                Not { dst, src } if get(*src)? == Value::Test => (*dst, Value::Test),
                JmpNot { cond, offset } if !forked && get(*cond)? == Value::Test => {
                    let target = destination(*offset)?;
                    let mut negative = registers;
                    if let Some((join, skipped)) = short_circuit.take() {
                        if join != index - 1 {
                            return None;
                        }
                        // Either test can take the false arm. Only a fact
                        // established on both paths can justify a later read.
                        // No constructor or payload can be live before forked.
                        for (fact, prior) in negative.iter_mut().zip(skipped) {
                            if *fact != prior {
                                *fact = Value::Empty;
                            }
                        }
                    } else if matches!(
                        &code.get(target)?.2,
                        JmpNot { cond: repeated, .. } if repeated == cond
                    ) {
                        short_circuit = Some((target, registers));
                        continue;
                    }
                    forked = true;
                    branch = Some((target, negative));
                    continue;
                }
                Jmp { offset } if short_circuit.is_none() => {
                    index = destination(*offset)?;
                    continue;
                }
                Call { dst, func_id, args }
                    if !forked && args.count == 1 && get(args.start)? == Value::Scalar =>
                {
                    let callee = call_target(meta, &module, *func_id)?;
                    let owner = callee
                        .origin_module_path
                        .as_ref()
                        .unwrap_or(&callee.module_path);
                    if !super::checked_synchronous_lookup(meta, owner, callee.source_signature.as_ref()?) {
                        return None;
                    }
                    let external;
                    let member = if callee.module_path == selected.module_path {
                        &module
                    } else {
                        external = meta.md_paired_member(loader, &callee.module_path)?;
                        &external
                    };
                    let (reader, _) = definition(member, callee)?;
                    if !reader.type_params.is_empty() || reader.params[0].type_ref != input {
                        return None;
                    }
                    if short_circuit.is_some()
                        && reader.return_type == TypeRef::Concrete(verum_vbc::TypeId::BOOL)
                    {
                        (*dst, Value::Test)
                    } else if !read && reader.return_type == input {
                        read = true;
                        (*dst, Value::Scalar)
                    } else {
                        return None;
                    }
                }
                CallG {
                    dst,
                    func_id,
                    args,
                    type_args,
                } if forked
                    && !converted
                    && args.count == 1
                    && get(args.start)? == Value::Scalar
                    && type_args.as_slice() == [input.clone(), param.clone()] =>
                {
                    let callee = call_target(meta, &module, *func_id)?;
                    transfer(&meta.md_paired_member(loader, &callee.module_path)?, callee)?;
                    converted = true;
                    (*dst, Value::Payload)
                }
                MakeVariantTyped {
                    dst,
                    type_id,
                    tag,
                    field_count,
                } if *type_id == base.0 && forked => {
                    if *tag == unit_tag && *field_count == 0 {
                        (*dst, Value::Unit)
                    } else if *tag == item_tag && *field_count == 1 {
                        (*dst, Value::Pending)
                    } else {
                        return None;
                    }
                }
                SetVariantData {
                    variant,
                    field: 0,
                    value,
                } if get(*variant)? == Value::Pending && get(*value)? == Value::Payload => {
                    registers[usize::from(value.0)] = Value::Empty;
                    (*variant, Value::Populated)
                }
                DropTyped { src, type_ref }
                    if type_ref == &input && get(*src)? == Value::Scalar =>
                {
                    (*src, Value::Empty)
                }
                Ret { value }
                    if matches!(get(*value)?, Value::Unit | Value::Populated)
                        && !registers.contains(&Value::Pending)
                        && !registers.contains(&Value::Payload) =>
                {
                    if let Some((target, state)) = branch.take() {
                        first = Some(get(*value)?);
                        registers = state;
                        index = target;
                        continue;
                    }
                    return (converted
                        && first != Some(get(*value)?)
                        && reached.len() == code.len())
                    .then_some(());
                }
                _ => return None,
            };
            if dst.0 >= f.register_count {
                return None;
            }
            registers[usize::from(dst.0)] = value;
        }
}

impl CoreMetadata {
    pub(crate) fn synchronous_scalar_sum(
        &self,
        owner: &Text,
        source: &FunctionDecl,
        input: TypeRef,
        result: &Text,
        output: TypeRef,
    ) -> Option<()> {
        synchronous_scalar_sum_impl(self, owner, source, input, result, output)
    }
}

impl crate::core_metadata_index::CoreMetadataIndex {
    pub(crate) fn synchronous_scalar_sum(
        &self,
        owner: &Text,
        source: &FunctionDecl,
        input: TypeRef,
        result: &Text,
        output: TypeRef,
    ) -> Option<()> {
        synchronous_scalar_sum_impl(self, owner, source, input, result, output)
    }
}
