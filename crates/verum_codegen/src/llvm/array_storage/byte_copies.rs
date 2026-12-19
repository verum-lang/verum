//! A whole shared byte input or an unescaped allocation can supply a typed copy.
//! A returned object belongs to the copy, never to the borrowed cell.
//! The independent native argument audit must still accept every caller.
use super::{ArrayResultFact, ArrayStorage};
use verum_common::Maybe;
use verum_vbc::{
    instruction::{Instruction as I, Reg},
    module::{CallingConvention, FunctionDescriptor, FunctionId, VbcModule},
    types::{TypeId, TypeKind, TypeRef},
};

mod branch;
mod local;
pub(super) use local::private_bytes;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum CopySource {
    Shared,
    Local,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct ByteCopy {
    pub target: FunctionId,
    pub count: u64,
    /// The last preparation before CloneTyped, either a checked dereference
    /// or construction of the shell protecting a local copy.
    pub source_pc: usize,
    pub source: CopySource,
    pub guarded: bool,
    pub raw: Reg,
    pub output: Reg,
    pub variant: Maybe<(TypeId, u32)>,
}

impl ByteCopy {
    pub(in crate::llvm) fn borrowed(self) -> bool {
        self.source == CopySource::Shared
    }

    pub(in crate::llvm) fn fact(self) -> ArrayResultFact {
        ArrayResultFact::Packed {
            width: 1,
            float: false,
            count: self.count,
        }
    }
}

/// Resolve the exact constructor and payload type. A numeric tag, a
/// declaration name or a different variant of the same type is insufficient.
fn payload_matches(
    module: &VbcModule,
    declared: &TypeRef,
    owner: TypeId,
    tag: u32,
    input: &TypeRef,
) -> Maybe<()> {
    let args: &[TypeRef] = match declared {
        TypeRef::Instantiated { base, args } if *base == owner => args.as_slice(),
        TypeRef::Concrete(id) if *id == owner => &[],
        _ => return None,
    };
    let record = module.get_type(owner)?;
    if args.len() > 64
        || record.id != owner
        || record.kind != TypeKind::Sum
        || record.type_params.len() != args.len()
        || record.variants.len() > 256
    {
        return None;
    }
    let mut choices = record.variants.iter().filter(|v| v.tag == tag);
    let chosen = choices.next()?;
    let [field] = chosen.fields.as_slice() else {
        return None;
    };
    if choices.next().is_some()
        || chosen.arity != 1
        || chosen.kind != verum_vbc::types::VariantKind::Tuple
    {
        return None;
    }
    let ty = match &field.type_ref {
        TypeRef::Generic(param) => {
            let mut bindings = record
                .type_params
                .iter()
                .zip(args)
                .filter(|(decl, _)| decl.id == *param);
            let (_, value) = bindings.next()?;
            if bindings.next().is_some() {
                return None;
            }
            value
        }
        concrete => concrete,
    };
    if ty == input {
        return Some(());
    }
    let norm_ty = super::normalize_byte_array(Some(module), ty);
    let norm_input = super::normalize_byte_array(Some(module), input);
    if norm_ty.as_ref() == norm_input.as_ref() {
        return Some(());
    }
    // An alias used inside the instantiated payload can survive linking
    // while CloneTyped carries the expanded type. Require the actual
    // declaration and a closed target, never a matching display name.
    let TypeRef::Concrete(id) = ty else {
        return None;
    };
    let alias = module.get_type(*id)?;
    (alias.id == *id
        && alias.kind == TypeKind::Alias
        && alias.type_params.is_empty()
        && alias
            .alias_target
            .as_ref()
            .is_some_and(|t| super::normalize_byte_array(Some(module), t).as_ref() == norm_input.as_ref()))
    .then_some(())
}

/// A conditional producer may first inspect its shared input and reject it
/// with another, independently checked constructor. Its only live exit from
/// the guard must land before the fresh constructor, never inside the copy.
fn guard(
    module: &VbcModule,
    f: &FunctionDescriptor,
    prefix: &[I],
    owner: TypeId,
    tag: u32,
) -> Maybe<()> {
    let branch = prefix
        .iter()
        .position(|op| matches!(op, I::JmpNot { .. } | I::JmpIf { .. }))?;
    let (tests, rest) = prefix.split_at(branch);
    if tests
        .iter()
        .any(|op| matches!(op, I::Jmp { .. } | I::Ret { .. } | I::RetV))
    {
        return None;
    }
    // The same proof as for ordinary immutable byte reads covers the
    // condition, including its final branch operand. No slot escapes.
    super::byte_borrows::required(Some(module), &prefix[..=branch], &f.params)?;
    let [
        I::JmpNot { offset, .. } | I::JmpIf { offset, .. },
        I::MakeVariantTyped {
            dst: shell,
            type_id,
            tag: other,
            field_count: 1,
        },
        I::LoadI { dst: code, .. },
        I::SetVariantData {
            variant,
            field: 0,
            value,
        },
        I::Ret { value: returned },
        padding @ ..,
    ] = rest
    else {
        return None;
    };
    let local = |reg: Reg| reg.0 > 0 && reg.0 < f.register_count;
    if TypeId(*type_id) != owner
        || *other == tag
        || shell == code
        || shell != variant
        || shell != returned
        || code != value
        || !local(*shell)
        || !local(*code)
    {
        return None;
    }
    payload_matches(
        module,
        &f.return_type,
        owner,
        *other,
        &TypeRef::Concrete(TypeId::INT),
    )?;
    let resume = usize::try_from(*offset).ok()?.checked_sub(5)?;
    if resume > padding.len() {
        return None;
    }
    // Source lowering may keep the dead unit result of a terminating arm.
    // Only an unreachable jump to the checked constructor is harmless.
    for (index, op) in padding.iter().enumerate() {
        match op {
            I::LoadUnit { dst } if local(*dst) => {}
            I::Nop => {}
            I::Jmp { offset }
                if index < resume
                    && index.checked_add_signed(*offset as isize) == Some(padding.len()) => {}
            _ => return None,
        }
    }
    Some(())
}

/// The temporary address has exactly one consumer. From that point only
/// the independent copy can be moved, installed into a fresh single-field
/// constructor, or returned. An alternate branch must carry a different
/// constructor all the way to the same return.
pub(super) fn selected(module: &VbcModule, f: &FunctionDescriptor, body: &[I]) -> Maybe<ByteCopy> {
    // Discard unrelated functions before loading declaration metadata.
    match f.params.as_slice() {
        [] if body.len() <= 1024 && matches!(body, [.., I::RethrowException, I::Ret { .. }]) => {}
        [input]
            if body.len() <= 128
                && !input.is_mut
                && matches!(
                    super::normalize_byte_array(Some(module), &input.type_ref).as_ref(),
                    TypeRef::Array { .. }
                ) => {}
        _ => return None,
    }
    if !matches!(
        f.return_type,
        TypeRef::Array { .. } | TypeRef::Instantiated { .. } | TypeRef::Concrete(_)
    ) || !f.contexts.is_empty()
        || !matches!((f.parent_type, f.source_receiver.as_ref()), (None, None))
            && !matches!((f.parent_type, f.source_receiver.as_ref()),
                (Some(owner), Some(TypeRef::Concrete(receiver)))
                if owner == *receiver && module.get_type(owner).is_some()
                    && f.source_signature.as_ref().is_some_and(|s| !s.is_method()))
        || f.closure_capture_count.is_some()
        || f.is_generic
        || !f.type_params.is_empty()
        || f.invocation_type_params != 0
        || f.is_generator
        || f.is_gpu_only
        || f.suspend_point_count != 0
        || f.intrinsic_name.is_some()
        || !f.has_source_body
        || !f.has_definition()
        || f.calling_convention != CallingConvention::C
        || f.semantic_return.as_ref().is_some_and(|ty| {
            super::normalize_byte_array(Some(module), ty).as_ref()
                != super::normalize_byte_array(Some(module), &f.return_type).as_ref()
        })
        || !module
            .get_function(f.id)
            .is_some_and(|selected| std::ptr::eq(selected, f))
    {
        return None;
    }
    if f.params.is_empty() {
        return local::selected(module, f, body);
    }
    let parameter = &f.params[0];
    let norm_param = super::normalize_byte_array(Some(module), &parameter.type_ref);
    let TypeRef::Array { element, length } = norm_param.as_ref() else {
        return None;
    };
    if !matches!(element.as_ref(), TypeRef::Concrete(TypeId::U8)) || *length == 0 {
        return None;
    }
    let local = |reg: Reg| reg.0 > 0 && reg.0 < f.register_count;
    let checked = body.iter().position(|op| matches!(op, I::ChkRef { .. }))?;
    let (prefix, suffix) = body.split_at(checked.saturating_sub(1));
    let (variant, remaining) = match suffix {
        [
            I::MakeVariantTyped {
                dst,
                type_id,
                tag,
                field_count: 1,
            },
            tail @ ..,
        ] if local(*dst) => {
            let owner = TypeId(*type_id);
            payload_matches(module, &f.return_type, owner, *tag, norm_param.as_ref())?;
            (Some((*dst, owner, *tag)), tail)
        }
        _ if checked == 0
            && super::normalize_byte_array(Some(module), &f.return_type).as_ref()
                == norm_param.as_ref() =>
        {
            (None, body)
        }
        _ => return None,
    };
    let [
        I::ChkRef { ref_reg: Reg(0) },
        I::Deref {
            dst: raw,
            ref_reg: Reg(0),
        },
        I::CloneTyped {
            dst: output,
            src,
            type_ref,
        },
        transfers @ ..,
        I::Ret { value },
    ] = remaining
    else {
        return None;
    };
    if super::normalize_byte_array(Some(module), type_ref).as_ref() != norm_param.as_ref()
        || src != raw
        || raw == output
        || !local(*raw)
        || !local(*output)
        || variant.is_some_and(|(dst, _, _)| dst == *raw || dst == *output)
    {
        return None;
    }
    let mut owner = *output;
    let mut shell = variant.map(|(dst, _, _)| dst);
    let (straight, alternate) = transfers.split_at(
        transfers
            .iter()
            .position(|op| matches!(op, I::Jmp { .. }))
            .unwrap_or(transfers.len()),
    );
    for op in straight {
        match *op {
            I::Mov { dst, src } if local(dst) && src == owner && Some(dst) != shell => owner = dst,
            I::SetVariantData {
                variant,
                field: 0,
                value,
            } if Some(variant) == shell && value == owner => {
                shell = None;
                owner = variant;
            }
            _ => return None,
        }
    }
    if shell.is_some() {
        return None;
    }
    if !alternate.is_empty() {
        let (_, ty, tag) = variant?;
        branch::joined(module, f, body, prefix.len(), alternate, (ty, tag), owner)?;
    } else {
        if !prefix.is_empty() {
            let (_, ty, tag) = variant?;
            guard(module, f, prefix, ty, tag)?;
        }
        if owner != *value {
            return None;
        }
    }
    Some(ByteCopy {
        target: f.id,
        guarded: !prefix.is_empty(),
        count: *length,
        source: CopySource::Shared,
        source_pc: body.len() - remaining.len() + 1,
        raw: *raw,
        output: *output,
        variant: variant.map(|(_, ty, tag)| (ty, tag)),
    })
}

impl ArrayStorage {
    pub(in crate::llvm) fn install_copy(
        &mut self,
        module: &VbcModule,
        function: FunctionId,
        body: &[I],
        copy: ByteCopy,
    ) {
        if copy.target == function
            && module
                .get_function(function)
                .is_some_and(|f| f.instructions.as_deref() == Some(body))
        {
            if copy.borrowed() {
                self.byte_reads.insert(Reg(0), copy.count);
            }
            if copy.guarded {
                // The prefix was checked by byte_borrows::required. It
                // contains the only generic accesses in this exact body.
                self.has_generic_access = false;
            }
            self.byte_copy = Some(copy);
        }
    }

    pub(in crate::llvm) fn stage_copy_source(&mut self, copy: ByteCopy) {
        // The borrow must not become the owner of an array. Give only
        // CloneTyped the layout, and retire that fact after it consumes it.
        self.pending_result = Some((copy.raw, copy.fact()));
    }

    pub(super) fn finish_copy(&mut self, instruction: &I) {
        let Some(copy) = self.byte_copy else { return };
        // The local proof has a unique constructor immediately before
        // CloneTyped. Only that edge may recover the input across TryBegin.
        if !copy.borrowed() && matches!(instruction, I::MakeVariantTyped { .. }) {
            self.stage_copy_source(copy);
        }
        if matches!(instruction, I::CloneTyped { dst, src, type_ref: TypeRef::Array { .. } }
                if copy.raw == *src && copy.output == *dst)
        {
            self.facts.forget(copy.raw);
            self.mark_array(copy.output);
        }
    }
}
