//! Collect the closed formation and invocation sites of locally quantified
//! closures. More concrete sites can appear when ordinary functions specialize.
use super::{InstantiationGraph, MonoPhaseError, SpecializationError, discovery};
use crate::{FunctionId, Instruction, TypeRef, VbcModule};
use verum_common::{List, Set};

/// The lexical arguments identify the stored environment. The remaining
/// arguments identify one activation of the family in that environment.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct RankedFormation {
    /// Generic function that supplies the closure body for this family.
    pub target: FunctionId,
    /// Closed type arguments fixed when the closure captures its environment.
    pub lexical: List<TypeRef>,
    /// Producer signature after applying the lexical arguments, with invocation binders intact.
    pub signature: TypeRef,
}

impl RankedFormation {
    /// The same concrete declaration drives dispatch and function reachability.
    pub fn activation(&self, module: &VbcModule, expected: &TypeRef) -> Option<FunctionId> {
        let args = module
            .callable_invocation_arguments(&self.signature, expected)
            .ok()?;
        if args.is_empty() {
            return None;
        }
        let witnesses: List<_> = self.lexical.iter().chain(&args).cloned().collect();
        let id = module.specialized_function_id(self.target, &witnesses)?;
        let concrete = module.get_function(id)?;
        let generic = module.get_function(self.target)?;
        if concrete.closure_capture_count != generic.closure_capture_count
            || concrete.owned_value_parameters != generic.owned_value_parameters
            || concrete.invocation_type_params != 0
        {
            return None;
        }
        module
            .validate_callable_contract(&concrete.semantic_callable_signature()?, expected)
            .ok()?;
        Some(id)
    }
}

/// Distinct closure formations and closed call signatures collected for specialization.
/// The site count and the number of candidate pairs both obey the collection limit.
#[derive(Default)]
pub struct RankedClosureSites {
    formations: List<RankedFormation>,
    formations_seen: Set<(FunctionId, List<TypeRef>)>,
    invocations: List<TypeRef>,
    invocations_seen: Set<TypeRef>,
}

impl RankedClosureSites {
    /// Returns no inventory for modules that contain only ordinary closures.
    pub fn collect(module: &VbcModule, limit: usize) -> Result<Option<Self>, MonoPhaseError> {
        Self::collect_scoped(module, None, limit)
    }

    /// Scoped inventory collector (T5583 / M3B-1B): when `reachable` is
    /// provided, skips unreachable function bodies so dead stdlib closures
    /// are neither decoded nor recorded into the instantiation graph.
    pub(crate) fn collect_scoped(
        module: &VbcModule,
        reachable: Option<&verum_common::Set<u32>>,
        limit: usize,
    ) -> Result<Option<Self>, MonoPhaseError> {
        if !module
            .functions
            .iter()
            .any(|f| f.invocation_type_params != 0)
        {
            return Ok(None);
        }
        let mut sites = Self::default();
        for f in &module.functions {
            if let Some(ids) = reachable
                && !ids.contains(&f.id.0)
            {
                continue;
            }
            let decoded;
            let instructions = if let Some(body) = &f.instructions {
                body
            } else {
                let start = f.bytecode_offset as usize;
                let bytes = module
                    .bytecode
                    .get(start..)
                    .and_then(|tail| tail.get(..f.bytecode_length as usize))
                    .ok_or_else(|| SpecializationError::InvalidBytecode {
                        offset: start,
                        message: "ranked formation body is outside its module".into(),
                    })?;
                decoded = crate::bytecode::decode_instructions(bytes).map_err(|error| {
                    SpecializationError::InvalidBytecode {
                        offset: start,
                        message: error.to_string(),
                    }
                })?;
                &decoded
            };
            sites.observe(module, instructions, f.func_id_base, limit)?;
        }
        Ok(Some(sites))
    }

    /// Return formations in discovery order, unique by target and lexical arguments.
    pub fn formations(&self) -> &[RankedFormation] {
        &self.formations
    }

    pub(super) fn observe(
        &mut self,
        module: &VbcModule,
        instructions: &[Instruction],
        base: u32,
        limit: usize,
    ) -> Result<(), MonoPhaseError> {
        for instruction in instructions {
            match instruction {
                Instruction::NewClosure {
                    func_id,
                    captures,
                    lexical_types,
                    ..
                } => {
                    let Some(target) = discovery::call_target(module, *func_id, base) else {
                        continue;
                    };
                    let Some(function) = module.get_function(target) else {
                        continue;
                    };
                    if function.invocation_type_params == 0
                        || !lexical_types.iter().all(super::closed_signature)
                    {
                        continue;
                    }
                    let lexical = List::from_iter(lexical_types.iter().cloned());
                    if !self.formations_seen.insert((target, lexical.clone())) {
                        continue;
                    }
                    let declaration = module
                        .resolve_callable_producer(target, captures.len(), &lexical)
                        .map_err(|error| SpecializationError::InvalidWitness(error.to_string()))?;
                    self.formations.push(RankedFormation {
                        target,
                        lexical,
                        signature: declaration.signature,
                    });
                }
                Instruction::CallClosureTyped { type_ref, .. }
                    if super::closed_signature(type_ref) =>
                {
                    if self.invocations_seen.insert(type_ref.clone()) {
                        self.invocations.push(type_ref.clone());
                    }
                }
                _ => (),
            }
            if self.formations.len().saturating_mul(self.invocations.len()) > limit {
                return Err(MonoPhaseError::ResourceLimit {
                    resource: "ranked formation and invocation pairs",
                    limit,
                });
            }
            if self.formations.len() + self.invocations.len() > limit {
                return Err(MonoPhaseError::ResourceLimit {
                    resource: "ranked callable sites",
                    limit,
                });
            }
        }
        Ok(())
    }

    pub(super) fn record(
        &self,
        module: &VbcModule,
        graph: &mut InstantiationGraph,
        limit: usize,
        previous: &mut (usize, usize),
    ) -> Result<(), MonoPhaseError> {
        for (index, formation) in self.formations.iter().enumerate() {
            let first = if index < previous.0 { previous.1 } else { 0 };
            for signature in self.invocations.iter().skip(first) {
                let Ok(invocation) =
                    module.callable_invocation_arguments(&formation.signature, signature)
                else {
                    continue;
                };
                let args = formation
                    .lexical
                    .iter()
                    .chain(&invocation)
                    .cloned()
                    .collect();
                discovery::record_concrete_instantiation(graph, formation.target, args, limit)?;
            }
        }
        *previous = (self.formations.len(), self.invocations.len());
        Ok(())
    }
}
