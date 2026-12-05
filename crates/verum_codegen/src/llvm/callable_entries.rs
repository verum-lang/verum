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
    values::FunctionValue,
};
use verum_vbc::{FunctionId, Instruction, Reg, TypeRef, module::{CType, FunctionDescriptor}};

pub(super) type Inputs = List<(Reg, usize)>;

#[derive(Clone, PartialEq, Eq, Hash)]
struct Formation {
    function: FunctionId,
    lexical: List<TypeRef>,
    owned: Option<List<TypeRef>>,
    captured: Inputs,
}

#[derive(Default)]
pub(super) struct CallableEntries<'ctx> {
    pub registry: Option<super::callable_registry::Registry<'ctx>>,
    pub(super) ffi_callbacks: Map<(FunctionId, List<CType>, CType), FunctionValue<'ctx>>,
    pub ranked: List<verum_vbc::mono::RankedFormation>,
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
            lexical: producer.lexical.clone(),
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
        callee: &FunctionDescriptor,
        original: FunctionValue<'ctx>,
        inputs: Inputs,
        places: List<Reg>,
    ) -> Result<FunctionValue<'ctx>> {
        // A registered intrinsic receives its backend implementation after
        // source specialization. It has no VBC body to instantiate.
        if callee.requires_intrinsic_implementation() || (inputs.is_empty() && places.is_empty()) {
            return Ok(original);
        }
        let id = callee.id;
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
        .select(ctx.get_module(), callee, original, inputs, List::new())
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
