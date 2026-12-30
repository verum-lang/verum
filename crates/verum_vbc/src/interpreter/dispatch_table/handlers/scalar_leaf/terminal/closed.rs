//! Closed, previously selected CallG edges. A concrete scalar witness may
//! bind a single lexical type parameter. No substitution depends on a live
//! caller, and every invocation rechecks the full direct-call cache key.
use super::{
    FunctionDescriptor, FunctionId, I, InterpreterState, Maybe, TypeId, TypeRef, encoding,
};
use crate::{instruction::{MathSubOpcode, UnaryFloatOp}, types::TypeParamId};

#[derive(Clone, Copy)]
pub(super) struct Edge {
    pub(super) pc: u16,
    pub(super) target: FunctionId,
    pub(super) witness: Maybe<TypeId>,
}

impl Edge {
    pub(super) fn selected(
        self,
        state: &InterpreterState,
        caller: FunctionId,
    ) -> Maybe<super::super::super::direct_calls::Body> {
        use super::super::super::direct_calls::{GenericSite, Sites};
        match self.witness {
            None => Sites::plain_body(state, caller, self.pc),
            Some(id) => GenericSite::selected_scalar(state, caller, self.pc, id),
        }
    }
}

pub(super) fn scalar(ty: &TypeRef, witness: Maybe<TypeId>) -> Maybe<TypeId> {
    let id = match ty {
        TypeRef::Concrete(id) => *id,
        TypeRef::Generic(TypeParamId(0)) => witness?,
        _ => return None,
    };
    matches!(id, TypeId::FLOAT | TypeId::U64).then_some(id)
}

pub(super) fn signature(f: &FunctionDescriptor, witness: Maybe<TypeId>) -> bool {
    if witness.is_none() {
        return f.type_params.is_empty();
    }
    let [param] = f.type_params.as_slice() else {
        return false;
    };
    f.is_generic
        && f.has_source_body
        && !f.is_gpu_only
        && f.contexts.is_empty()
        && f.intrinsic_name.is_none()
        && param.id == TypeParamId(0)
        && param.default.is_none()
        && param.bounds.is_empty()
        && param.type_bounds.is_empty()
}

// Bound witness arity and reject recursive type tags *before* invoking
// the ordinary decoder. Dropped, reordered and open vectors take the wire.
pub(super) fn check_call(code: &[u8], start: usize) -> Maybe<()> {
    let mut pos = start.checked_add(1)?;
    encoding::decode_reg(code, &mut pos).ok()?;
    crate::bytecode::decode_call_target(code, &mut pos).ok()?;
    if encoding::decode_varint(code, &mut pos).ok()? != 1
        || *code.get(pos)? != crate::bytecode::CONCRETE_TYPE_TAG
    {
        return None;
    }
    Some(())
}

// This child executes under a balanced, non-throwing normal path. The
// handler is unreachable only on a *completed* plan. Any failed check,
// interruption or insufficient fuel leaves the whole call to dispatch.
pub(super) fn cleanup(code: &[u8], mut pc: usize, width: u16, witness: Maybe<TypeId>) -> Maybe<()> {
    for _ in 0..=super::SLOTS {
        match super::super::decode(code, &mut pc)?.1 {
            I::DropTyped { src, type_ref } if src.0 < width => {
                scalar(&type_ref, witness)?;
            }
            I::RethrowException if pc == code.len() => return Some(()),
            _ => return None,
        }
    }
    None
}

pub(super) fn unary(op: u8) -> Maybe<UnaryFloatOp> {
    // Same scalar operations as unary_f64_with_derivative. Recording
    // and Hessian modes are excluded at entry.
    Some(match MathSubOpcode::from_byte(op)? {
        MathSubOpcode::ExpF64 => UnaryFloatOp::Exp,
        MathSubOpcode::LogF64 => UnaryFloatOp::Log,
        MathSubOpcode::SqrtF64 => UnaryFloatOp::Sqrt,
        MathSubOpcode::SinF64 => UnaryFloatOp::Sin,
        MathSubOpcode::CosF64 => UnaryFloatOp::Cos,
        MathSubOpcode::TanF64 => UnaryFloatOp::Tan,
        _ => return None,
    })
}
