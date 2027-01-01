//! A local record starts private at frame entry. Each builder has a single
//! transfer to one field. Its original slot must then die on every edge.

use super::{
    Body, FieldStores, FunctionId, I, MAX_RECORD_FIELDS, Maybe, RecordPlan, Reg, TypeId, TypeRef,
    VbcModule, Vocabulary, dead, decode_instruction,
};
use crate::{
    copy_plan::{CopyNode, direct_node},
    drop_plan,
    types::TypeKind,
};
use verum_common::List;

impl RecordPlan {
    pub fn prove_local(
        module: &VbcModule,
        caller: FunctionId,
        resume: u32,
        output: Reg,
        kind: TypeId,
        count: usize,
    ) -> Maybe<Self> {
        let f = module.get_function(caller)?;
        let ty = module.get_type(kind)?;
        if f.id != caller
            || f.arity() != 0
            || f.is_generator
            || f.closure_capture_count.is_some()
            || !f.type_params.is_empty()
            || f.invocation_type_params != 0
            || ty.id != kind
            || ty.kind != TypeKind::Record
            || ty.drop_fn.is_some()
            || !ty.type_params.is_empty()
            || !(1..=MAX_RECORD_FIELDS).contains(&count)
            || ty.fields.len() != count
        {
            return None;
        }
        for field in &ty.fields {
            let TypeRef::Array { element, length } = field.declaration_type.as_ref()? else {
                return None;
            };
            if u16::try_from(*length).is_err()
                || !matches!(element.as_ref(), TypeRef::Concrete(id) if id.is_numeric())
                || !matches!(direct_node(element), Some(CopyNode::Identity))
            {
                return None;
            }
        }
        let body = Body::read_with(module, f, Vocabulary::RecordCaller, None)?;
        let mut pc = 0;
        let I::New {
            dst,
            type_id,
            field_count,
        } = decode_instruction(body.wire, &mut pc).ok()?
        else {
            return None;
        };
        if dst != output
            || type_id != kind.0
            || field_count as usize != count
            || pc != resume as usize
        {
            return None;
        }
        let start = construction(&body, output, count)?;
        Self::consumer(module, f, body, start, output, kind, Some(count))
    }
}

fn construction(body: &Body<'_>, output: Reg, count: usize) -> Maybe<usize> {
    let mut builder = None;
    let mut assigned = [false; MAX_RECORD_FIELDS];
    // A branch can skip scalar work or iterate within a fill. Neither a
    // forward edge nor a back edge may cross NewList, SetF or the binding.
    let mut lower = 1;
    let mut furthest = 0;
    for (i, step) in body.steps.iter().enumerate().skip(1) {
        if let Some(target) = step.target {
            if target < lower {
                return None;
            }
            furthest = furthest.max(target);
        }
        let mut pc = step.pc;
        let op = decode_instruction(body.wire, &mut pc).ok()?;
        match op {
            I::NewList { dst, .. } if builder.is_none() && dst != output => builder = Some(dst),
            I::ListPush { list, val } if Some(list) == builder && val != list && val != output => {
                continue;
            }
            I::SetF {
                obj,
                field_idx,
                value,
            } if obj == output && Some(value) == builder && (field_idx as usize) < count => {
                let field = &mut assigned[field_idx as usize];
                if *field {
                    return None;
                }
                *field = true;
                dead(body, i + 1, value, None)?;
                builder = None;
            }
            I::Mov { src, .. } if src == output => {
                return (builder.is_none()
                    && assigned[..count].iter().all(|&v| v)
                    && furthest <= i)
                    .then_some(i);
            }
            _ => {
                let touches = |r| step.writes == Some(r) || step.operand(r);
                if touches(output) || builder.is_some_and(touches) {
                    return None;
                }
                match op {
                    I::Nop
                    | I::LoadI { .. }
                    | I::LoadF { .. }
                    | I::LoadK { .. }
                    | I::Mov { .. }
                    | I::UnaryI { .. }
                    | I::UnaryF { .. }
                    | I::BinaryI { .. }
                    | I::BinaryF { .. }
                    | I::CmpI { .. }
                    | I::CmpF { .. }
                    | I::Jmp { .. }
                    | I::JmpIf { .. }
                    | I::JmpNot { .. } => {}
                    I::CloneTyped { type_ref, .. }
                        if matches!(direct_node(&type_ref), Some(CopyNode::Identity)) => {}
                    I::DropTyped { type_ref, .. } if drop_plan::has_trivial_cleanup(&type_ref) => {}
                    _ => return None,
                }
                continue;
            }
        }
        if furthest > i {
            return None;
        }
        lower = i + 1;
    }
    None
}

pub(super) fn lifetime(body: &Body<'_>, start: usize, binding: Reg) -> Maybe<()> {
    // The ticket captures the binding generation at New. No old lifetime,
    // implicit receiver or edge back into construction can intervene.
    let mut uses = 0;
    for (i, step) in body.steps.iter().enumerate() {
        if step.receiver.is_some()
            || (i < start && (step.operand(binding) || step.writes == Some(binding)))
            || (i > start && step.target.is_some_and(|target| target <= start))
        {
            return None;
        }
        // Each projection may need two bounded CFG walks.
        if step.operand(binding) {
            uses += 1;
            if uses > 64 {
                return None;
            }
        }
    }
    // Cover passive cleanups as well as normal returns. The shared consumer
    // checks the exact type of every drop. No later use or second retirement
    // is allowed on a normal continuation of any of them.
    let mut released = List::new();
    body.walk(start + 1, None, |s| {
        if s.operand(binding) {
            let mut pc = s.pc;
            if matches!(
                decode_instruction(body.wire, &mut pc).ok()?,
                I::DropTyped { .. }
            ) {
                released.push(body.index(s.pc)? + 1);
                return Some(false);
            }
        }
        (s.fallthrough || s.target.is_some()).then_some(true)
    })?;
    body.walk_from(released, false, None, |s| {
        (!s.operand(binding) && s.writes != Some(binding)).then_some(true)
    })
}

pub(super) fn field_loan(
    body: &Body<'_>,
    index: usize,
    binding: Reg,
    slot: Reg,
    stores: &mut FieldStores,
) -> Maybe<()> {
    if slot == binding || body.steps.iter().any(|s| s.borrow == Some(slot)) {
        return None;
    }
    // A failing operation may leave the old handle in place. No handler
    // may consume it, even on an edge that bypassed a successful overwrite.
    body.walk_from([], true, None, |s| {
        (!s.operand(slot)).then_some(s.writes != Some(slot))
    })?;
    body.walk_edges(index + 1, false, None, |s| {
        if s.operand(slot) {
            let mut pc = s.pc;
            match decode_instruction(body.wire, &mut pc).ok()? {
                I::GetE { arr, idx, .. } if arr == slot && idx != slot => {}
                I::SetE { arr, idx, value } if arr == slot && idx != slot && value != slot => {
                    // The runtime rechecks every element before retirement.
                    *stores = FieldStores::Possible;
                }
                _ => return None,
            }
        }
        if s.writes == Some(slot) {
            return Some(false);
        }
        (!s.operand(binding) && (s.fallthrough || s.target.is_some())).then_some(true)
    })
}
