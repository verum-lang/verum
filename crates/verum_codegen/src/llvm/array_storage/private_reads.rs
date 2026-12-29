//! The lifetime pass can propose two independent claims: a fresh List word
//! reaches a read, and a scalar field was extracted from a guarded iterator
//! result. No type spelling, method name, or pre-lowering dispatch candidate
//! proves the second claim. Validate both against actual native calls.
use super::{ArrayReturns, ArrayStorage, LlvmLoweringError, Result};
use crate::llvm::{
    native_call::{NativeCallReceipt, ResultView},
    vbc_lowering::instruction_flow::InstructionFlow,
};
use verum_common::{Map, Maybe};
use verum_llvm::values::{AsValueRef, FunctionValue};
use verum_vbc::{
    instruction::{Instruction as I, Reg, RegRange},
    module::{FunctionDescriptor, VbcModule},
    types::{TypeId, TypeRef},
};

/// Physical fields of a newly built, nonescaping receiver. A value is a
/// word only after its defining instruction and initializing SetF agree.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(in crate::llvm) struct Shape {
    pub owner: u32,
    pub fields: u32,
    pub integers: u32,
    pub flags: u32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Word {
    Int,
    Bool,
    Open,
    Variant,
}

impl Shape {
    fn field(self, n: u32) -> Maybe<Word> {
        if n >= self.fields || n >= 32 {
            return None;
        }
        match (self.integers >> n & 1, self.flags >> n & 1) {
            (1, 0) => Some(Word::Int),
            (0, 1) => Some(Word::Bool),
            _ => None,
        }
    }

    fn declared(self, module: &VbcModule, receiver: &TypeRef) -> bool {
        let Some(owner) = receiver.base_type_id() else {
            return false;
        };
        owner.0 == self.owner
            && self.fields >= 2
            && self.fields <= 32
            && !receiver.is_generic()
            && module.get_type(owner).is_some_and(|record| {
                record.kind == verum_vbc::types::TypeKind::Record
                    && record.drop_fn.is_none()
                    && record.fields.len() == self.fields as usize
            })
            && (0..self.fields).all(|n| {
                matches!(
                    (
                        self.field(n),
                        super::sealed_fields::declared_scalar_field(module, receiver, n)
                    ),
                    (Some(Word::Int), Some(TypeId::INT)) | (Some(Word::Bool), Some(TypeId::BOOL))
                )
            })
    }

    /// The mutable receiver must preserve every initialized field. In
    /// particular a typed clone cannot turn an arbitrary pointer into Int.
    pub(in crate::llvm) fn produces_integer(self, module: &VbcModule, body: &[I]) -> bool {
        if body.is_empty()
            || body.len() > 256
            || !(1..=32).contains(&self.fields)
            || !(0..self.fields).all(|n| self.field(n).is_some())
        {
            return false;
        }
        let Ok(flow) = InstructionFlow::build(module, body) else {
            return false;
        };
        if flow.reachable[body.len()] {
            return false;
        }
        let mut returned = false;
        let mut some = false;
        let mut valid = true;
        let result = flow.propagate(
            body,
            Map::<Reg, Word>::new(),
            &Map::new(),
            |block, facts| {
                for pc in block {
                    let known = |r: Reg, word| facts.get(&r) == Some(&word);
                    let (dst, fact) = match body[pc] {
                        I::GetF {
                            dst,
                            obj: Reg(0),
                            field_idx,
                        } => (dst, self.field(field_idx)),
                        I::SetF {
                            obj: Reg(0),
                            field_idx,
                            value,
                        } if self.field(field_idx).is_some_and(|word| known(value, word)) => {
                            continue;
                        }
                        I::LoadI { dst, .. } | I::LoadSmallI { dst, .. } => (dst, Some(Word::Int)),
                        I::LoadTrue { dst } | I::LoadFalse { dst } => (dst, Some(Word::Bool)),
                        I::CloneTyped {
                            dst,
                            src,
                            type_ref: TypeRef::Concrete(TypeId::INT),
                        } if known(src, Word::Int) => (dst, Some(Word::Int)),
                        I::Mov { dst, src } if !known(src, Word::Open) => {
                            (dst, facts.get(&src).copied())
                        }
                        I::BinaryI { dst, a, b, .. }
                            if known(a, Word::Int) && known(b, Word::Int) =>
                        {
                            (dst, Some(Word::Int))
                        }
                        I::CmpI { dst, a, b, .. } if known(a, Word::Int) && known(b, Word::Int) => {
                            (dst, Some(Word::Bool))
                        }
                        I::JmpIf { cond, .. } | I::JmpNot { cond, .. }
                            if known(cond, Word::Bool) =>
                        {
                            continue;
                        }
                        I::Jmp { .. } | I::Nop => continue,
                        I::MakeVariantTyped {
                            dst,
                            type_id,
                            tag,
                            field_count,
                        } if type_id == TypeId::MAYBE.0 && tag <= 1 && tag == field_count => {
                            (dst, Some(if tag == 1 { Word::Open } else { Word::Variant }))
                        }
                        I::SetVariantData {
                            variant,
                            field: 0,
                            value,
                        } if known(variant, Word::Open) && known(value, Word::Int) => {
                            some = true;
                            (variant, Some(Word::Variant))
                        }
                        I::DropTyped {
                            src,
                            type_ref: TypeRef::Concrete(TypeId::INT),
                        } if known(src, Word::Int) => {
                            facts.remove(&src);
                            continue;
                        }
                        I::Ret { value } if known(value, Word::Variant) => {
                            returned = true;
                            continue;
                        }
                        _ => {
                            valid = false;
                            return;
                        }
                    };
                    let Some(word) = fact.filter(|_| dst != Reg(0)) else {
                        valid = false;
                        return;
                    };
                    facts.insert(dst, word);
                }
            },
            |prior, incoming| {
                let old = prior.len();
                prior.retain(|reg, word| incoming.get(reg) == Some(word));
                old != prior.len()
            },
        );
        result.is_ok() && valid && some && returned
    }
}

/// Classify the selected *body*, not a method declaration. Its normal
/// return carries the unmodified input. Cleanup cannot resume normally.
fn identity(body: &[I]) -> bool {
    match body {
        [I::Ret { value: Reg(0) }] => true,
        [I::Mov { dst, src: Reg(0) }, I::Ret { value }] => dst == value,
        [
            I::TryBegin { handler_offset: 4 },
            I::Mov { dst, src: Reg(0) },
            I::TryEnd,
            I::Ret { value },
            I::DropTyped { src: Reg(0), .. },
            I::RethrowException,
        ] => dst == value && *dst != Reg(0),
        _ => false,
    }
}

fn optional_int(ty: &TypeRef) -> bool {
    matches!(ty, TypeRef::Instantiated { base: TypeId::MAYBE, args }
        if matches!(args.as_slice(), [TypeRef::Concrete(TypeId::INT)]))
}

/// Only an unescaped header with this exact scalar repetition. This
/// geometry does not describe an upper bound on stored values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::llvm) struct Repeat {
    pub target: verum_vbc::FunctionId,
    pub element: TypeId,
    pub length: u64,
}

impl<'ctx> ArrayReturns<'ctx> {
    pub(super) fn observe_private(
        &mut self,
        module: &VbcModule,
        target: FunctionValue<'ctx>,
        f: &FunctionDescriptor,
        body: &[I],
    ) {
        if !target
            .get_type()
            .get_return_type()
            .is_some_and(|ty| ty.is_int_type() && ty.into_int_type().get_bit_width() == 64)
            || body.len() > 1024
        {
            return;
        }
        if f.params.len() == 1 {
            if identity(body) {
                self.identities.insert(target, f.id);
            }
            if optional_int(&f.return_type)
                && f.semantic_return.as_ref().is_none_or(optional_int)
                && body
                    .iter()
                    .any(|op| matches!(op, I::MakeVariantTyped { .. }))
            {
                self.integer_methods.insert(target, f.id);
            }
        }
        let ty = super::normalize_byte_array(Some(module), &f.return_type);
        let TypeRef::Array { element, length } = ty.as_ref() else {
            return;
        };
        if let TypeRef::Concrete(id @ (TypeId::FLOAT | TypeId::INT)) = **element
            && *length != 0
            && body.iter().any(|op| matches!(op, I::ListPush { .. }))
            && f.semantic_return.as_ref().is_none_or(|ret| {
                super::normalize_byte_array(Some(module), ret).as_ref() == ty.as_ref()
            })
            && let Some(slots) = InstructionFlow::build(module, body)
                .ok()
                .and_then(|flow| flow.returned_repeated_list(module, body, id, *length))
        {
            let witness = Repeat {
                target: f.id,
                element: id,
                length: *length,
            };
            self.repeated.insert(target, (witness, slots));
            return;
        }
        if **element != TypeRef::Concrete(TypeId::INT)
            || *length == 0
            || f.semantic_return.as_ref().is_some_and(|ret| {
                super::normalize_byte_array(Some(module), ret).as_ref() != ty.as_ref()
            })
            || !matches!(body.last(), Some(I::Ret { .. }))
            || body
                .iter()
                .filter(|op| matches!(op, I::ListPush { .. }))
                .count() as u64
                != *length
            || !body[..body.len() - 1].iter().all(|op| {
                matches!(
                    op,
                    I::NewList { .. }
                        | I::ListPush { .. }
                        | I::Mov { .. }
                        | I::LoadI { .. }
                        | I::LoadSmallI { .. }
                        | I::BinaryI { .. }
                )
            })
        {
            return;
        }
        if InstructionFlow::build(module, body)
            .ok()
            .is_some_and(|flow| flow.returned_list_word(body).unwrap_or(false))
        {
            self.private_lists.insert(target, f.id);
        }
    }
}

/// A payload is an integer only on the proved Some edge, for this exact
/// forwarding operation, receiver layout and selected method implementation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(in crate::llvm) struct Index {
    pub shape: Shape,
    pub identity: usize,
    pub method: usize,
}

impl ArrayStorage {
    pub(in crate::llvm) fn verify_index_method<'ctx>(
        &mut self,
        pc: usize,
        op: &I,
        module: Maybe<&VbcModule>,
        returns: &ArrayReturns<'ctx>,
        receipt: Maybe<&NativeCallReceipt<'ctx>>,
    ) -> Result<()> {
        let Some(index) = self.selected_indices.get(&pc) else {
            return Ok(());
        };
        let failure = |reason: &str| {
            LlvmLoweringError::UnprovenArrayStorage(
                format!("unverified integer index at method ordinal {pc}: {reason}").into(),
            )
        };
        let (
            I::CallM {
                receiver,
                dst,
                args,
                ..
            },
            Some(module),
            Some(call),
        ) = (op, module, receipt)
        else {
            return Err(failure("missing selected method"));
        };
        if args.count != 0
            || call.instruction != pc
            || call.destination != dst.0
            || call.arguments.len() != 1
            || !Self::register_arguments(call, &RegRange::new(*receiver, 1))
            || call.result_view != ResultView::Word
            || !call
                .result
                .is_some_and(|v| v.as_value_ref() == call.call.as_value_ref())
        {
            return Err(failure("changed native arguments or result carrier"));
        }
        let f = call
            .call
            .get_called_fn_value()
            .and_then(|target| returns.integer_methods.get(&target))
            .and_then(|id| module.get_function(*id))
            .ok_or_else(|| failure("missing closed integer method body"))?;
        if !f
            .source_receiver
            .as_ref()
            .is_some_and(|receiver| index.shape.declared(module, receiver))
        {
            return Err(failure("declared receiver and initialized fields differ"));
        }
        if !f
            .instructions
            .as_deref()
            .is_some_and(|body| index.shape.produces_integer(module, body))
        {
            return Err(failure(
                "receiver fields or variant payload were not proved",
            ));
        }
        use crate::llvm::native_call::private_reads::{ReadCall, Source};
        self.read_calls.insert(
            pc,
            ReadCall {
                source: Source::Index,
                declaration: f.id,
                dst: *dst,
                args: RegRange::new(*receiver, 1),
            },
        );
        self.selected_indices.remove(&pc);
        Ok(())
    }
}
