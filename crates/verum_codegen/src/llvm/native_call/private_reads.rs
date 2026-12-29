//! Recheck the original typed edge after runtime replacement and adaptation.
use super::{NativeCallAuthority, NativeCallReceipt, ResultView};
use crate::llvm::{
    Result,
    array_storage::{ArrayReturns, ArrayStorage},
    error::LlvmLoweringError,
};
use verum_common::{List, Map, Set, Text};
use verum_llvm::values::{AsValueRef, FunctionValue};
use verum_vbc::{FunctionId, Reg, instruction::RegRange};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::llvm) enum Source {
    List,
    Identity,
    Index,
    Repeat,
}

#[derive(Clone, Copy, Debug)]
pub(in crate::llvm) struct ReadCall {
    pub source: Source,
    pub declaration: FunctionId,
    pub dst: Reg,
    pub args: RegRange,
}

impl<'ctx> NativeCallAuthority<'ctx> {
    pub(in crate::llvm) fn require_read_calls(
        &mut self,
        function: FunctionValue<'ctx>,
        calls: Map<usize, ReadCall>,
    ) {
        if calls.is_empty() {
            return;
        }
        let name: Text = function.get_name().to_string_lossy().as_ref().into();
        self.read_calls.push((name, self.next_instance, calls));
    }

    pub(in crate::llvm) fn verify_read_calls(
        &self,
        calls: &Map<u32, List<(u32, NativeCallReceipt<'ctx>)>>,
        returns: &ArrayReturns<'ctx>,
    ) -> Result<()> {
        if self.read_calls.is_empty() {
            return Ok(());
        }
        let by_id: Map<_, _> = self
            .bodies
            .values()
            .map(|body| (body.instance, body))
            .collect();
        for (name, instance, required) in &self.read_calls {
            let failure = |pc| {
                LlvmLoweringError::UnprovenArrayStorage(
                    format!(
                        "{name} at VBC instruction {pc}: selected array read lost its sealed call"
                    )
                    .into(),
                )
            };
            if self
                .bodies
                .get(name)
                .is_none_or(|body| body.instance != *instance)
            {
                return Err(failure(required.keys().copied().min().unwrap_or(0)));
            }
            let mut seen = Set::new();
            // One traversal, even when several reads share a method call.
            for (id, edge) in calls.get(instance).into_iter().flatten() {
                let pc = edge.instruction;
                let Some(expected) = required.get(&pc) else {
                    continue;
                };
                let target = by_id.get(id).ok_or_else(|| failure(pc))?;
                let proof = match expected.source {
                    Source::Repeat => returns
                        .repeated
                        .get(&target.function)
                        .map(|(proof, _)| &proof.target),
                    Source::List => returns.private_lists.get(&target.function),
                    Source::Identity => returns.identities.get(&target.function),
                    Source::Index => returns.integer_methods.get(&target.function),
                };
                if !seen.insert(pc)
                    || target.declaration != expected.declaration
                    || proof != Some(&expected.declaration)
                    || edge.destination != expected.dst.0
                    || edge.call.get_called_fn_value() != Some(target.function)
                    || edge.result_view != ResultView::Word
                    || edge.result.map(|result| result.as_value_ref())
                        != Some(edge.call.as_value_ref())
                    || edge.arguments.len() != usize::from(expected.args.count)
                    || !ArrayStorage::register_arguments(edge, &expected.args)
                {
                    return Err(failure(pc));
                }
            }
            if let Some(&pc) = required.keys().filter(|pc| !seen.contains(pc)).min() {
                return Err(failure(pc));
            }
        }
        Ok(())
    }
}
