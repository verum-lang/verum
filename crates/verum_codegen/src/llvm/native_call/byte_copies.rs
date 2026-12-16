//! Recheck every selected copy use after reference adaptation.
use super::{NativeCallAuthority, NativeCallReceipt, ReferenceSite, ReferenceSiteKind, ResultView};
use crate::llvm::{error::LlvmLoweringError, vbc_lowering::instruction_flow::copied_arrays::Read};
use verum_common::{List, Map, Set, Text};
use verum_llvm::values::{AsValueRef, FunctionValue};

impl<'ctx> NativeCallAuthority<'ctx> {
    pub(in crate::llvm) fn require_byte_copies(
        &mut self,
        function: FunctionValue<'ctx>,
        reads: Set<Read>,
        mut receivers: Set<(usize, verum_vbc::Reg)>,
        projections: Map<usize, (verum_vbc::Reg, verum_vbc::FunctionId)>,
    ) {
        if !reads.is_empty() || !receivers.is_empty() || !projections.is_empty() {
            receivers.extend(reads.iter().filter_map(|read| read.receiver));
            let name: Text = function.get_name().to_string_lossy().as_ref().into();
            self.byte_copies
                .push((name, self.next_instance, reads, receivers, projections));
        }
    }

    pub(in crate::llvm) fn verify_byte_copies(
        &self,
        calls: &Map<u32, List<(u32, NativeCallReceipt<'ctx>)>>,
        sites: &Map<u32, List<ReferenceSite<'ctx>>>,
        returns: &crate::llvm::array_storage::ArrayReturns<'ctx>,
    ) -> crate::llvm::Result<()> {
        if self.byte_copies.is_empty() {
            return Ok(());
        }
        let by_id: Map<_, _> = self
            .bodies
            .values()
            .map(|body| (body.instance, body))
            .collect();
        let mut remaining = 262_144usize;
        for (name, instance, uses, receivers, projections) in &self.byte_copies {
            // A projection can name a wrapper. Every direct edge must
            // still return the exact call word after runtime selection and
            // reference adaptation. A missing or ambiguous edge is opaque.
            for (&root, &(dst, expected)) in projections {
                if self.bodies.get(name).is_none_or(|caller| caller.instance != *instance) {
                    return Err(LlvmLoweringError::UnprovenArrayStorage(
                        format!("{name} at VBC instruction {root}: stale returned slice caller").into(),
                    ));
                }
                let mut owner = *instance;
                let mut required = (root, dst, expected);
                loop {
                    let (pc, dst, declared) = required;
                    let fail = || LlvmLoweringError::UnprovenArrayStorage(
                        format!("{name} at VBC instruction {root}: returned array lost its selected producer at {pc}").into(),
                    );
                    let outgoing = calls.get(&owner).ok_or_else(fail)?;
                    remaining = remaining.checked_sub(outgoing.len() + 1).ok_or_else(fail)?;
                    let mut matches = outgoing.iter().filter(|(_, edge)| edge.instruction == pc);
                    let (id, edge) = matches.next().ok_or_else(fail)?;
                    let target = by_id.get(id).ok_or_else(fail)?;
                    let proof = returns.projections.get(&target.function).ok_or_else(fail)?;
                    if matches.next().is_some()
                        || target.declaration != declared
                        || proof.target != declared
                        || edge.destination != dst.0
                        || edge.result_view != ResultView::Word
                        || edge.call.get_called_fn_value() != Some(target.function)
                        || edge.result.map(|word| word.as_value_ref()) != Some(edge.call.as_value_ref())
                    {
                        return Err(fail());
                    }
                    if let Some((site, reg)) = proof.receiver {
                        let live = sites.get(id).ok_or_else(fail)?;
                        Self::private_receiver_slot(target.function, live, site, reg, &mut remaining)
                            .map_err(|_| fail())?;
                    }
                    let Some(next) = proof.edge else { break };
                    owner = *id;
                    required = next;
                }
            }
            for &(pc, register) in receivers {
                let fail = |why: &str| {
                    LlvmLoweringError::UnprovenArrayStorage(
                    format!("{name} at VBC instruction {pc}: reused byte-array slot r{} is not private ({why})", register.0).into()
                )
                };
                let caller = self
                    .bodies
                    .get(name)
                    .filter(|f| f.instance == *instance)
                    .ok_or_else(|| fail("stale body"))?;
                let live = sites
                    .get(instance)
                    .ok_or_else(|| fail("missing observations"))?;
                Self::private_receiver_slot(caller.function, live, pc, register, &mut remaining)
                    .map_err(fail)?;
            }
            for read in uses {
                let fail = || {
                    LlvmLoweringError::UnprovenArrayStorage(
                    format!("{name} at VBC instruction {}: typed byte copy lacks its selected native producer or payload", read.call).into()
                )
                };
                let caller = self
                    .bodies
                    .get(name)
                    .filter(|f| f.instance == *instance)
                    .ok_or_else(fail)?;
                let outgoing = calls.get(instance).ok_or_else(fail)?;
                remaining = remaining.checked_sub(outgoing.len()).ok_or_else(fail)?;
                let mut matches = outgoing
                    .iter()
                    .filter(|edge| edge.1.instruction == read.call);
                let (id, edge) = matches.next().ok_or_else(fail)?;
                let target = by_id.get(id).ok_or_else(fail)?;
                remaining = remaining
                    .checked_sub(target.reference_sites.len())
                    .ok_or_else(fail)?;
                if matches.next().is_some()
                    || target.declaration != read.copy.target
                    || edge.destination != read.dst.0
                    || edge.result_view != ResultView::Word
                    || edge.call.get_called_fn_value() != Some(target.function)
                    || edge.result.map(|word| word.as_value_ref()) != Some(edge.call.as_value_ref())
                    || !target.reference_sites.iter().any(|site| {
                        site.instruction == read.copy.source_pc + 1
                            && site.kind == ReferenceSiteKind::OwnedByteCopy(read.copy)
                    })
                {
                    return Err(fail());
                }
                if let Some((pc, register)) = read.projection {
                    remaining = remaining
                        .checked_sub(caller.reference_sites.len())
                        .ok_or_else(fail)?;
                    if !caller.reference_sites.iter().any(|site| {
                        site.instruction == pc
                            && site.kind
                                == ReferenceSiteKind::PayloadOutput {
                                    register: register.0,
                                    raw_word: true,
                                }
                    }) {
                        return Err(fail());
                    }
                }
            }
        }
        Ok(())
    }
}
