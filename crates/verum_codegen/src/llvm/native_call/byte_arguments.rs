//! Final admission of deferred private byte-view reads. A stale callee,
//! an unrecorded caller or a changed argument invalidates the whole proof.
use super::{NativeCallAuthority, NativeCallReceipt, ReferenceSiteKind, ResultView};
use crate::llvm::array_storage::{ByteReaderKind, ReadStorage, ViewStorage};
use crate::llvm::{error::LlvmLoweringError, return_representation::all_uses_are_calls};
use verum_common::{List, Map, Set, Text};
use verum_llvm::values::{AsValueRef, FunctionValue, InstructionValue};
use verum_vbc::Reg;

impl<'ctx> NativeCallAuthority<'ctx> {
    pub(in crate::llvm) fn require_byte_views(
        &mut self,
        function: FunctionValue<'ctx>,
        reads: Map<Reg, u64>,
        modes: &Map<Reg, ReadStorage>,
    ) {
        if !reads.is_empty() {
            // Every deferred element representation depends on the complete
            // set of selected callers, including through a bitcode round-trip.
            super::restrict_to_closed_callers(function);
            let name: Text = function.get_name().to_string_lossy().as_ref().into();
            let requirements = reads
                .into_iter()
                .map(|(reg, count)| {
                    let mode = modes.get(&reg).copied().unwrap_or(ReadStorage::Cell(1));
                    (reg, (count, mode))
                })
                .collect();
            self.byte_reads
                .push((name, self.next_instance, requirements));
        }
    }

    pub(in crate::llvm) fn register_slice_readers(
        &mut self,
        function: FunctionValue<'ctx>,
        reads: Map<Reg, u64>,
    ) {
        if !reads.is_empty() {
            let name: Text = function.get_name().to_string_lossy().as_ref().into();
            self.slice_readers.push((name, self.next_instance, reads));
        }
    }

    pub(in crate::llvm) fn require_reader_calls(
        &mut self,
        function: FunctionValue<'ctx>,
        calls: Map<usize, (usize, verum_vbc::FunctionId, u64, ByteReaderKind)>,
    ) {
        if !calls.is_empty() {
            let name: Text = function.get_name().to_string_lossy().as_ref().into();
            self.reader_calls.push((name, self.next_instance, calls));
        }
    }

    pub(in crate::llvm) fn verify_byte_views(
        &self,
        calls: &Map<u32, List<(u32, NativeCallReceipt<'ctx>)>>,
    ) -> crate::llvm::Result<()> {
        if self.byte_reads.is_empty() && self.reader_calls.is_empty() {
            return Ok(());
        }
        let required: Set<_> = self
            .byte_reads
            .iter()
            .map(|(_, instance, _)| *instance)
            .collect();
        let mut incoming = Map::<_, List<_>>::new();
        let mut suppliers = Set::new();
        for (&caller, edges) in calls {
            for (callee, receipt) in edges {
                if required.contains(callee) {
                    incoming.entry(*callee).or_default().push((caller, receipt));
                    suppliers.insert(caller);
                }
            }
        }
        let mut proven = Map::new();
        for body in self
            .bodies
            .values()
            .filter(|b| suppliers.contains(&b.instance))
        {
            for site in &body.reference_sites {
                if let ReferenceSiteKind::WholeByteView { register, view } = site.kind {
                    proven.insert((body.instance, site.instruction, register), view);
                }
            }
        }
        // A literal result is an additional native edge, not a register
        // annotation. Index the sealed edges once. Missing or duplicated
        // calls cannot explain an initializer even when their widths agree.
        let mut producers = Map::new();
        if proven.values().any(|view| view.initializer.is_some()) {
            let by_id: Map<_, _> = self.bodies.values().map(|b| (b.instance, b)).collect();
            for supplier in suppliers {
                if let Some(edges) = calls.get(&supplier) {
                    for (callee, edge) in edges {
                        producers
                            .entry((supplier, edge.instruction))
                            .and_modify(|unique| *unique = None)
                            .or_insert_with(|| by_id.get(callee).map(|target| (*target, edge)));
                    }
                }
            }
        }
        for (name, instance, reads) in &self.byte_reads {
            let fail = || {
                let detail = format!(
                    "{name} while checking parameters: fixed-array parameter needs a selected argument storage contract"
                );
                LlvmLoweringError::UnprovenArrayStorage(detail.into())
            };
            let body = self
                .bodies
                .get(name)
                .filter(|b| b.instance == *instance)
                .ok_or_else(fail)?;
            let entries = incoming.get(instance).ok_or_else(fail)?;
            let mut users = Set::new();
            for &(caller, receipt) in entries {
                users.insert(receipt.call.as_value_ref() as usize);
                for (param, (count, mode)) in reads {
                    // Reference adaptation runs after the seal check. Require the
                    // actual call to still carry the original operand. The saved
                    // value is only an identity until this check succeeds.
                    let arg = receipt
                        .arguments
                        .get(usize::from(param.0))
                        .ok_or_else(fail)?;
                    // SAFETY: This call came from the live body snapshot.
                    // Reference adaptation edits operands and removes only
                    // loads or placeholders. It does not erase calls.
                    let call = unsafe { InstructionValue::new(receipt.call.as_value_ref()) };
                    let current = call
                        .get_operand(u32::from(param.0))
                        .and_then(|op| op.value())
                        .ok_or_else(fail)?;
                    if current.as_value_ref() != arg.value.as_value_ref() {
                        return Err(fail());
                    }
                    let source = arg.carrier_register().ok_or_else(fail)?;
                    let view = proven.get(&(caller, receipt.instruction, source));
                    if view.is_none() && std::env::var_os("VERUM_TRACE_SEALED_FIELDS").is_some() {
                        let caller_name = self
                            .bodies
                            .iter()
                            .find(|(_, b)| b.instance == caller)
                            .map(|(n, _)| n.as_str())
                            .unwrap_or("?");
                        eprintln!(
                            "[byte-views] missing WholeByteView: callee={name} param=r{} caller={caller_name} pc={} source_reg=r{}",
                            param.0, receipt.instruction, source.0
                        );
                    }
                    let view = view.ok_or_else(fail)?;
                    if view.count != *count {
                        return Err(fail());
                    }
                    let arguments = match (*mode, view.storage) {
                        (ReadStorage::Cell(width), ViewStorage::Cell(actual))
                            if width == actual =>
                        {
                            0
                        }
                        (ReadStorage::ListWords, ViewStorage::List { arguments })
                            if view.initializer.is_some() =>
                        {
                            usize::from(arguments)
                        }
                        (ReadStorage::Repeated(expected), ViewStorage::Repeated { element, .. })
                            if expected == element && view.initializer.is_none() => 0,
                        _ => return Err(fail()),
                    };
                    if let Some(producer) = view.initializer {
                        let &(target, edge) = producers
                            .get(&(caller, producer.instruction))
                            .and_then(|edge| edge.as_ref())
                            .ok_or_else(fail)?;
                        if producer.instruction >= receipt.instruction
                            || target.declaration != producer.target
                            || edge.destination != producer.destination.0
                            || edge.arguments.len() != arguments
                            || edge.result_view != ResultView::Word
                            || edge.call.get_called_fn_value() != Some(target.function)
                            || edge.result.map(|r| r.as_value_ref())
                                != Some(edge.call.as_value_ref())
                        {
                            return Err(fail());
                        }
                    }
                }
            }
            if !super::requires_closed_callers(body.function)
                || !all_uses_are_calls(body.function, &users)
            {
                return Err(fail());
            }
        }
        if !self.reader_calls.is_empty() {
            let by_id: Map<_, _> = self.bodies.values().map(|b| (b.instance, b)).collect();
            let read_specs: Map<_, _> = self
                .byte_reads
                .iter()
                .map(|(_, instance, reads)| (*instance, reads))
                .collect();
            let slice_specs: Map<_, _> = self
                .slice_readers
                .iter()
                .map(|(_, instance, reads)| (*instance, reads))
                .collect();
            let mut reader_proven = Map::new();
            for (_, instance, _) in &self.reader_calls {
                if let Some(body) = by_id.get(instance) {
                    for site in &body.reference_sites {
                        if let ReferenceSiteKind::WholeByteView { register, view } = site.kind {
                            reader_proven.insert((*instance, site.instruction, register), view);
                        }
                    }
                }
            }
            for (name, instance, required_calls) in &self.reader_calls {
                if self
                    .bodies
                    .get(name)
                    .is_none_or(|caller| caller.instance != *instance)
                {
                    return Err(LlvmLoweringError::UnprovenArrayStorage(
                        format!("{name}: stale verified byte reader caller").into(),
                    ));
                }
                let outgoing = calls.get(instance);
                for (&call_pc, &(arg_index, expected_callee, expected_count, expected_kind)) in
                    required_calls
                {
                    let fail = || {
                        LlvmLoweringError::UnprovenArrayStorage(
                            format!(
                                "{name} at VBC instruction {call_pc}: borrowed byte array lost its verified read-only callee"
                            )
                            .into(),
                        )
                    };
                    let edges = outgoing.ok_or_else(fail)?;
                    let mut matches = edges.iter().filter(|(_, edge)| edge.instruction == call_pc);
                    let (callee_instance, edge) = matches.next().ok_or_else(fail)?;
                    if matches.next().is_some() {
                        return Err(fail());
                    }
                    let target = by_id.get(callee_instance).ok_or_else(fail)?;
                    if target.declaration != expected_callee
                        || edge.call.get_called_fn_value() != Some(target.function)
                    {
                        return Err(fail());
                    }
                    let param = u16::try_from(arg_index).map(Reg).map_err(|_| fail())?;
                    match expected_kind {
                        ByteReaderKind::Repeated(element) => {
                            let reads = read_specs.get(callee_instance).ok_or_else(fail)?;
                            if reads.get(&param) != Some(&(expected_count, ReadStorage::Repeated(element))) {
                                return Err(fail());
                            }
                        }
                        ByteReaderKind::Cell => {
                            let reads = read_specs.get(callee_instance).ok_or_else(fail)?;
                            if reads.get(&param) != Some(&(expected_count, ReadStorage::Cell(1))) {
                                return Err(fail());
                            }
                        }
                        ByteReaderKind::Slice => {
                            let reads = slice_specs.get(callee_instance).ok_or_else(fail)?;
                            if reads.get(&param) != Some(&expected_count) {
                                return Err(fail());
                            }
                            let arg = edge.arguments.get(arg_index).ok_or_else(fail)?;
                            // SAFETY: This call came from the live body snapshot.
                            let call = unsafe { InstructionValue::new(edge.call.as_value_ref()) };
                            let current = call
                                .get_operand(u32::from(param.0))
                                .and_then(|op| op.value())
                                .ok_or_else(fail)?;
                            if current.as_value_ref() != arg.value.as_value_ref() {
                                return Err(fail());
                            }
                            let source = arg.carrier_register().ok_or_else(fail)?;
                            let view = reader_proven
                                .get(&(*instance, edge.instruction, source))
                                .ok_or_else(fail)?;
                            if view.count != expected_count || view.storage != ViewStorage::Cell(1)
                            {
                                return Err(fail());
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }
}
