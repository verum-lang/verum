//! Keep two different facts separate. A receiver loan can escape on return,
//! while the only *write* is a scoped, argument-free call on a field.
//! Replay this distinction from the paired body. No name grants a loan or
//! substitutes for the ordinary caller-side origin and conflict checks.
use super::*;
use verum_ast::{source_signature, ty::TypeKind as Syntax};
use verum_common::value_use::{ValueUseOperation, ValueUseSite};
use verum_vbc::{
    bytecode,
    module::{ConstId, Constant},
    value::Capabilities,
};

// A member hash is necessary but not sufficient. Bind the selected function
// to the unique declaration and to the executable's own source and use plan.
fn selected<'a, M: crate::core_metadata_index::MetadataLookup>(
    meta: &M,
    m: &'a VbcModule,
    name: &Text,
    parent: Option<&Text>,
) -> Option<&'a FunctionDescriptor> {
    let decl = meta.md_function(name.as_str())?;
    let sig = decl.source_signature.as_ref()?;
    let owner = decl
        .origin_module_path
        .as_ref()
        .unwrap_or(&decl.module_path);
    let mut rows = m
        .functions
        .iter()
        .enumerate()
        .filter(|(_, f)| m.get_string(f.name) == Some(name.as_str()));
    let (i, f) = rows.next()?;
    let definition = Definition::selected(m, f)?;
    let identity = f.source_definition.as_ref()?;
    if rows.next().is_some()
        || f.id.0 as usize != i
        || m.resolved_function_id(f.id.0) != f.id
        || m.name.as_str() != decl.module_path.as_str()
        || decl.intrinsic_id.is_some()
        || !definition.matches_header(meta, parent)
        || identity.version != verum_ast::source_definition::VERSION
        || identity.implementation_scope.is_some() != parent.is_some()
        || f.invocation_type_params != 0
        || !f.owned_value_parameters
        || f.instructions.is_some()
        || f.intrinsic_name.is_some()
        || m.function_variants.iter().any(|v| v.function_id == f.id)
        || meta.md_has_other_function_matching(owner.as_str(), |key, d| {
            key != name
                && key == &d.name
                && d.origin_module_path.as_ref().unwrap_or(&d.module_path) == owner
                && d.source_signature
                    .as_ref()
                    .is_some_and(|s| s.span == sig.span)
        })
    {
        return None;
    }
    let mut ops = decode_instructions(body_bytes(m, f)?).ok()?;
    bytecode::jump_offsets_to_instr_indices(&mut ops);
    let plan = f.value_uses.as_ref()?;
    if !plan.matches_body(&ops) || !plan.matches_signature(f) {
        return None;
    }
    Some(f)
}

// Both the lender and its one scoped operation receive precisely &mut R<T>.
fn receiver<'a, M: crate::core_metadata_index::MetadataLookup>(
    meta: &M,
    m: &'a VbcModule,
    name: &Text,
    parent: &Text,
    scoped: bool,
) -> Option<(&'a FunctionDescriptor, &'a TypeDescriptor)> {
    let f = selected(meta, m, name, Some(parent))?;
    let sig = f.source_signature.as_ref()?;
    let [p] = sig.params.as_slice() else {
        return None;
    };
    let [abi] = f.params.as_slice() else {
        return None;
    };
    let [Some(borrow)] = f.semantic_params.as_ref()?.as_slice() else {
        return None;
    };
    let source = f.source_receiver.as_ref()?;
    let (id, _) = formals(source)?;
    let owner = m.get_type(id)?;
    let [binder] = f.type_params.as_slice() else {
        return None;
    };
    let decl = meta.md_function(name.as_str())?;
    let [generic] = decl.impl_generic_names.as_slice() else {
        return None;
    };
    if !matches!(p.kind, FunctionParamKind::SelfRefMut)
        || !sig.generics.is_empty()
        || source_signature::scoped_borrow_operands(sig).ok()?.receiver != scoped
        || f.parent_type != Some(id)
        || owner.id != id
        || owner.drop_fn.is_some()
        || !matches!(owner.type_params.as_slice(),[p] if p.id==TypeParamId(0))
        || nominal(m, owner)? != *parent
        || nominal_declaring_key(meta.md_type(parent.as_str())?) != *parent
        || !f.is_generic
        || binder.id != TypeParamId(0)
        || m.get_string(binder.name)? != generic.as_str()
        || !exclusive(source, borrow)
        || &abi.type_ref != borrow
        || abi.is_mut
        || abi.default.is_some()
        || verum_common::qualified_name::qualify_module_name(parent, &sig.name.name) != *name
        || !matches!(decl.params.as_slice(),[p] if p.ty.as_str()==format!("&mut {parent}<__generic_0>") && !p.has_default)
    {
        return None;
    }
    if scoped {
        if f.return_type != TypeRef::Concrete(TypeId::UNIT)
            || decl.return_type != "Unit"
            || sig.return_type.is_some()
        {
            return None;
        }
        code(m, f)?;
    } else {
        let Syntax::Reference {
            mutable: false,
            inner,
        } = &sig.return_type.as_ref()?.kind
        else {
            return None;
        };
        if !matches!(&inner.kind,Syntax::Path(path) if path.as_ident().is_some_and(|v|v.name==*generic))
            || decl.return_type != "&__generic_0"
            || f.return_type != TypeRef::Generic(TypeParamId(0))
            || !shared(&f.return_type, f.semantic_return.as_ref()?)
        {
            return None;
        }
    }
    Some((f, owner))
}

fn shared(inner: &TypeRef, ty: &TypeRef) -> bool {
    matches!(ty, TypeRef::Reference {inner:t,mutability:Mutability::Immutable,tier:CbgrTier::Tier0} if t.as_ref()==inner)
}

// An external failure arm receives just a literal, never the place. Even
// there require a selected, context-free, non-capturing Text -> Never body.
fn failure<M: crate::core_metadata_index::MetadataLookup>(
    meta: &M,
    m: &VbcModule,
    id: u32,
) -> Option<()> {
    let target = m.resolved_function_id(id);
    if target != FunctionId(id)
        || m.get_function(target).is_some()
        || !verum_vbc::stub_ranges::is_xmod_name_reference(id)
    {
        return None;
    }
    let mut names = m
        .external_function_names
        .iter()
        .filter(|(slot, _)| *slot == target);
    let name = Text::from(m.get_string(names.next()?.1)?);
    if names.next().is_some() {
        return None;
    }
    let decl = meta.md_function(name.as_str())?;
    let foreign = meta.md_paired_member(meta.md_runtime_archive()?, &decl.module_path)?;
    let f = selected(meta, &foreign, &name, None)?;
    let sig = f.source_signature.as_ref()?;
    code(&foreign, f)?;
    if f.parent_type.is_some()
        || f.source_receiver.is_some()
        || f.is_generic
        || !f.type_params.is_empty()
        || !matches!(f.params.as_slice(),[p] if p.type_ref==TypeRef::Concrete(TypeId::TEXT))
        || !matches!(
            f.semantic_params.as_ref()?.as_slice(),
            [Some(TypeRef::Concrete(TypeId::TEXT))]
        )
        || f.return_type != TypeRef::Concrete(TypeId::NEVER)
        || !matches!(sig.params.as_slice(),[p] if matches!(&p.kind,FunctionParamKind::Regular{ty,..} if matches!(ty.kind,Syntax::Text)))
        || !matches!(sig.return_type.as_ref()?.kind, Syntax::Never)
    {
        return None;
    }
    Some(())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Origin {
    Root,
    Field,
    Unit,
    Shared(TypeId),
    Case(TypeId, u32),
    Payload,
    Literal,
    Divergent,
}

/// Follow each branch, including all failure arms. A tag test admits only
/// fields of that variant, preserving one type parameter at every step.
fn field_origin(m: &VbcModule, id: TypeId, tag: u32, index: u32) -> Option<Origin> {
    let ty = m.get_type(id)?;
    if ty.id != id
        || ty.kind != TypeKind::Sum
        || !matches!(ty.type_params.as_slice(),[p] if p.id==TypeParamId(0))
    {
        return None;
    }
    let mut variants = ty.variants.iter().filter(|v| v.tag == tag);
    let variant = variants.next()?;
    let field = variant.fields.get(index as usize)?;
    if variants.next().is_some() || field.declaration_type.as_ref() != Some(&field.type_ref) {
        return None;
    }
    if field.type_ref == TypeRef::Generic(TypeParamId(0)) {
        Some(Origin::Payload)
    } else {
        Some(Origin::Shared(formals(&field.type_ref)?.0))
    }
}

fn replay_lending_write_impl<M: crate::core_metadata_index::MetadataLookup>(
    meta: &M,
    name: &Text,
    parent: &Text,
) -> Option<()> {
    use Instruction::*;
    use Origin::*;
    let decl = meta.md_function(name.as_str())?;
    let m = meta.md_paired_member(meta.md_runtime_archive()?, &decl.module_path)?;
    let (f, record) = receiver(meta, &m, name, parent, false)?;
        let [field] = record.fields.as_slice() else {
            return None;
        };
        let slot = field.declaration_type.as_ref()?;
        let (storage, args) = formals(slot)?;
        let base = nominal(&m, m.get_type(storage)?)?;
        if record.kind != TypeKind::Record || &field.type_ref != slot {
            return None;
        }
        let [usage] = m.value_use_receipts(f.id)? else {
            return None;
        };
        if usage.event.operation != ValueUseOperation::Borrow
            || usage.event.site != ValueUseSite::Argument(0)
            || !exclusive(slot, usage.declaration_type.as_ref()?)
        {
            return None;
        }
        let bytes = body_bytes(&m, f)?;
        let mut ops = decode_instructions(bytes).ok()?;
        bytecode::jump_offsets_to_instr_indices(&mut ops);
        let mut wire = List::new().into();
        bytecode::encode_instructions_with_fixup(&ops, &mut wire);
        if wire.as_slice() != bytes {
            return None;
        }
        let mut regs = List::from_iter((0..f.register_count).map(|_| None));
        *regs.get_mut(0)? = Some(Root);
        let mut pending = List::from_single((0usize, regs));
        let mut reached = Set::new();
        let mut returned = false;
        let mut fuel = 256usize;
        let mut failed = None;
        while let Some((mut pc, mut regs)) = pending.pop() {
            loop {
                fuel = fuel.checked_sub(1)?;
                let op = ops.get(pc)?;
                reached.insert(pc);
                let lending = pc > usage.instruction as usize;
                let read = |r: Reg| regs.get(usize::from(r.0)).copied().flatten();
                let (dst, origin) = match op {
                    Mov { dst, src } => (*dst, read(*src)?),
                    CbgrExtended { sub_op, operands }
                        if *sub_op == CbgrSubOpcode::RefField as u8 =>
                    {
                        let mut cursor = 0;
                        let ([dst, obj], index) =
                            decode_record_field_projection(operands, &mut cursor).ok()?;
                        if cursor != operands.len() || index != 0 || read(obj)? != Root {
                            return None;
                        }
                        (dst, Field)
                    }
                    CallG {
                        dst,
                        func_id,
                        type_args,
                        args: actual,
                    } if pc == usage.instruction as usize
                        && actual.count == 1
                        && actual.start == usage.operand
                        && read(actual.start)? == Field
                        && type_args.as_slice() == args =>
                    {
                        let id = m.resolved_function_id(*func_id);
                        let callee = m.get_function(id)?;
                        let target = Text::from(m.get_string(callee.name)?);
                        let (selected, ty) = receiver(meta, &m, &target, &base, true)?;
                        if id != FunctionId(*func_id)
                            || selected.id != id
                            || ty.id != storage
                            || selected.source_receiver.as_ref() != Some(slot)
                        {
                            return None;
                        }
                        // Invalidate *all* pre-call field aliases.
                        for r in regs.iter_mut() {
                            if *r == Some(Field) {
                                *r = None;
                            }
                        }
                        (*dst, Unit)
                    }
                    CbgrExtended { sub_op, operands }
                        if lending && *sub_op == CbgrSubOpcode::CapAttenuate as u8 =>
                    {
                        let mut cursor = 0;
                        let dst = decode_reg(operands, &mut cursor).ok()?;
                        let src = decode_reg(operands, &mut cursor).ok()?;
                        if read(src)? != Field
                            || operands[cursor..] != Capabilities::READ_ONLY.0.to_le_bytes()
                        {
                            return None;
                        }
                        (dst, Shared(storage))
                    }
                    IsVar { dst, value, tag } if lending && dst != value => {
                        let Shared(id) = read(*value)? else {
                            return None;
                        };
                        pc += 1;
                        let JmpNot { cond, offset } = ops.get(pc)? else {
                            return None;
                        };
                        if cond != dst || *offset <= 0 {
                            return None;
                        }
                        reached.insert(pc);
                        *regs.get_mut(usize::from(dst.0))? = None;
                        pending.push((pc.checked_add(*offset as usize)?, regs.clone()));
                        (*value, Case(id, *tag))
                    }
                    GetVariantDataRef {
                        dst,
                        variant,
                        field,
                    } if lending => {
                        let Case(id, tag) = read(*variant)? else {
                            return None;
                        };
                        (*dst, field_origin(&m, id, tag, *field)?)
                    }
                    Jmp { offset } if lending && *offset > 0 => {
                        pc = pc.checked_add(*offset as usize)?;
                        continue;
                    }
                    LoadK { dst, const_id } if lending => {
                        let Constant::String(id) = m.get_constant(ConstId(*const_id))? else {
                            return None;
                        };
                        m.get_string(*id)?;
                        (*dst, Literal)
                    }
                    Call { dst, func_id, args }
                        if lending && args.count == 1 && read(args.start)? == Literal =>
                    {
                        match failed {
                            Some(id) if id != *func_id => return None,
                            None => {
                                failure(meta, &m, *func_id)?;
                                failed = Some(*func_id);
                            }
                            _ => {}
                        }
                        (*dst, Divergent)
                    }
                    DropTyped { src, type_ref }
                        if lending
                            && shared(slot, type_ref)
                            && matches!(read(*src)?,Case(id,_) | Shared(id) if id==storage) =>
                    {
                        (*src, Unit)
                    }
                    Ret { value } if lending => {
                        match read(*value)? {
                            Payload => returned = true,
                            Divergent => {}
                            _ => return None,
                        }
                        break;
                    }
                    Panic { .. } if lending => break,
                    _ => return None,
                };
                *regs.get_mut(usize::from(dst.0))? = Some(origin);
                pc += 1;
            }
        }
        (returned && reached.len() == ops.len()).then_some(())
}

impl CoreMetadata {
    pub(crate) fn replay_lending_write(&self, name: &Text, parent: &Text) -> Option<()> {
        replay_lending_write_impl(self, name, parent)
    }
}

impl crate::core_metadata_index::CoreMetadataIndex {
    pub(crate) fn replay_lending_write(&self, name: &Text, parent: &Text) -> Option<()> {
        replay_lending_write_impl(self, name, parent)
    }
}
