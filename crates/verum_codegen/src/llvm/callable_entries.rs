//! A private entry has the original argument ABI and a closed inventory of the
//! callable producers supplied by its selecting caller. External callers only
//! see the ordinary declaration. Specializations form a bounded work queue.
use super::{
    context::{CallableProducer, FunctionContext},
    error::{LlvmLoweringError, Result},
};
use std::cell::RefCell;
use verum_common::{List, Map, Set};
use verum_llvm::{
    module::{Linkage, Module},
    values::{
        AsValueRef, BasicMetadataValueEnum, BasicValue, BasicValueEnum, FunctionValue,
        InstructionOpcode,
    },
};
use verum_vbc::{FunctionId, Instruction, Reg, TypeRef, module::FunctionDescriptor};

pub(super) type Inputs = List<(Reg, usize)>;

#[derive(Clone, PartialEq, Eq, Hash)]
struct Formation {
    function: FunctionId,
    owned: Option<List<TypeRef>>,
    captured: Inputs,
}

#[derive(Default)]
pub(super) struct CallableEntries<'ctx> {
    pub registry: Option<super::callable_registry::Registry<'ctx>>,
    formations: List<CallableProducer>,
    by_formation: Map<Formation, usize>,
    entries: Map<(FunctionId, Inputs, List<Reg>), FunctionValue<'ctx>>,
    selected: Set<FunctionId>,
    pub pending: List<(FunctionId, Inputs, List<Reg>, FunctionValue<'ctx>)>,
}

impl<'ctx> CallableEntries<'ctx> {
    pub(super) fn producer(&self, id: usize) -> CallableProducer {
        self.formations[id].clone()
    }

    pub(super) fn intern(&mut self, producer: CallableProducer) -> usize {
        let key = Formation {
            function: producer.target,
            owned: producer.owned_captures.as_deref().cloned(),
            captured: producer.captured.clone(),
        };
        *self.by_formation.entry(key).or_insert_with(|| {
            let id = self.formations.len();
            self.formations.push(producer);
            id
        })
    }

    pub(super) fn selected(&self, function: FunctionId) -> bool {
        self.selected.contains(&function)
    }

    pub(super) fn select(
        &mut self,
        module: &Module<'ctx>,
        id: FunctionId,
        original: FunctionValue<'ctx>,
        inputs: Inputs,
        places: List<Reg>,
    ) -> Result<FunctionValue<'ctx>> {
        if inputs.is_empty() && places.is_empty() {
            return Ok(original);
        }
        if let Some(previous) = self.entries.get(&(id, inputs.clone(), places.clone())) {
            return Ok(*previous);
        }
        // A recursive source body can build a new wrapper around its input on
        // every iteration. Such an expanding proof must terminate compilation.
        if self.entries.len() >= 4096 {
            return Err(LlvmLoweringError::unsupported(
                "native callable specialization limit",
            ));
        }
        let name = format!(
            "{}$callable_{}",
            original.get_name().to_string_lossy(),
            self.entries.len()
        );
        let entry = module.add_function(&name, original.get_type(), Some(Linkage::Internal));
        entry.set_call_conventions(original.get_call_conventions());
        self.entries
            .insert((id, inputs.clone(), places.clone()), entry);
        self.selected.insert(id);
        self.pending.push((id, inputs, places, entry));
        Ok(entry)
    }
}

/// Only the same carrier word, or its lossless native ptr/i64 ABI cast, can
/// deliver a formation. Loading a referenced cell or adapting a scalar cannot.
pub(super) fn carrier_register<'ctx>(
    view: super::native_call::ArgumentView,
    before: BasicValueEnum<'ctx>,
    after: BasicMetadataValueEnum<'ctx>,
) -> Option<Reg> {
    let super::native_call::ArgumentView::Register(reg) = view else {
        return None;
    };
    let after = BasicValueEnum::try_from(after).ok()?;
    let word = |value: BasicValueEnum| {
        value.is_pointer_value()
            || value.is_int_value() && value.into_int_value().get_type().get_bit_width() == 64
    };
    if !word(before) || !word(after) {
        return None;
    }
    if before.as_value_ref() == after.as_value_ref() {
        return Some(Reg(reg));
    }
    let cast = after.as_instruction_value()?;
    (matches!(
        cast.get_opcode(),
        InstructionOpcode::PtrToInt | InstructionOpcode::IntToPtr
    ) && cast.get_operand(0)?.value()?.as_value_ref() == before.as_value_ref())
    .then_some(Reg(reg))
}

pub(super) fn select_call<'ctx>(
    ctx: &FunctionContext<'_, 'ctx>,
    original: FunctionValue<'ctx>,
    callee: &FunctionDescriptor,
    registers: impl Iterator<Item = Option<Reg>>,
) -> Result<FunctionValue<'ctx>> {
    let Some(entries) = ctx.callable_entries else {
        return Ok(original);
    };
    let Some(params) = callee.semantic_parameter_types() else {
        return Ok(original);
    };
    let mut inputs = Inputs::new();
    for (index, (param, reg)) in params.iter().zip(registers).enumerate() {
        let Some(signature @ TypeRef::Function { .. }) = param else {
            continue;
        };
        let Some(reg) = reg else { continue };
        let Some(producer) = ctx.callable_producer(reg) else {
            continue;
        };
        // A proven capture-free formation also has a complete lifecycle.
        // Unowned captured carriers never receive a CallableProducer.
        ctx.require_callable_copy(reg, signature)?;
        inputs.push((Reg(index as u16), entries.borrow_mut().intern(producer)));
    }
    entries
        .borrow_mut()
        .select(ctx.get_module(), callee.id, original, inputs, List::new())
}

/// Defer these declarations until their actual callers and formations have had
/// the opportunity to select private entries. A declaration alone grants none.
pub(super) fn may_take_callable(function: &FunctionDescriptor) -> bool {
    let Some(body) = &function.instructions else {
        return false;
    };
    let Some(params) = function.semantic_parameter_types() else {
        return false;
    };
    if params
        .iter()
        .flatten()
        .any(|ty| matches!(ty, TypeRef::Function { .. }))
    {
        return true;
    }
    let captures = function.closure_capture_count.unwrap_or(0);
    let env = usize::from(function.closure_capture_count.is_some());
    let mut possible: Set<Reg> = (0..captures).map(Reg).collect();
    for (index, ty) in params.iter().skip(env).enumerate() {
        if matches!(ty, Some(TypeRef::Generic(_))) {
            possible.insert(Reg(captures + index as u16));
        }
    }
    // This pass only schedules templates. A generic parameter unrelated to
    // the callable must not cause an otherwise ordinary body to be refused.
    body.iter().any(|op| match op {
        Instruction::CallClosure { closure, .. } | Instruction::CallClosureTyped { closure, .. } => possible.contains(closure),
        Instruction::NewClosure { captures, .. } => {
            captures.iter().any(|reg| possible.contains(reg))
        }
        Instruction::Mov { dst, src }
        | Instruction::Clone { dst, src }
        | Instruction::CloneTyped { dst, src, .. } => {
            if possible.contains(src) {
                possible.insert(*dst);
            }
            false
        }
        _ => false,
    })
}

pub(super) type SharedEntries<'a, 'ctx> = Option<&'a RefCell<CallableEntries<'ctx>>>;
