//! Discharge conditional array argument and record-field reads against the final native graph.
//! No incoming edge may be omitted, rewritten or supplied by an opaque body.
use super::{NativeCallAuthority, NativeCallReceipt, ReferenceSite, ReferenceSiteKind, ResultView};
use crate::llvm::{
    array_storage::ArrayReturns,
    error::{LlvmLoweringError, Result},
    return_representation::all_uses_are_calls,
    vbc_lowering::instruction_flow::parameter_fields::{self, Producer, Requirement, Source},
    vbc_lowering::instruction_flow::{InstructionFlow, field_transfer, list_loans, runtime_arrays},
};
use verum_common::{List, Map, Set, Text};
use verum_llvm::values::{AsValueRef, FunctionValue, InstructionValue};
use verum_vbc::{Instruction as I, Reg, VbcModule, array_storage::straight_line_array_return};

#[derive(Clone, Copy)]
enum Request {
    Input(Reg),
    LocalField(usize, Reg),
    Returned,
}

impl<'ctx> NativeCallAuthority<'ctx> {
    pub(in crate::llvm) fn require_list_loans(
        &mut self,
        function: FunctionValue<'ctx>,
        copied: List<list_loans::CopyUses>,
        reader: verum_common::Maybe<list_loans::Reader>,
    ) {
        if !copied.is_empty() || reader.is_some() {
            let name: Text = function.get_name().to_string_lossy().as_ref().into();
            self.list_loans
                .push((name, self.next_instance, copied, reader));
        }
    }
    pub(in crate::llvm) fn require_transfer(
        &mut self,
        function: FunctionValue<'ctx>,
        tr: field_transfer::Transfer,
    ) {
        let name: Text = function.get_name().to_string_lossy().as_ref().into();
        self.field_transfers.push((name, self.next_instance, tr));
    }
    pub(in crate::llvm) fn require_runtime_arrays(
        &mut self,
        function: FunctionValue<'ctx>,
        copies: List<(Reg, usize)>,
    ) {
        if !copies.is_empty() {
            let name: Text = function.get_name().to_string_lossy().as_ref().into();
            self.runtime_arrays.push((name, self.next_instance, copies));
        }
    }
    pub(in crate::llvm) fn require_field_copies(
        &mut self,
        function: FunctionValue<'ctx>,
        requirements: List<Requirement>,
        exact_body: bool,
        declaration: verum_vbc::FunctionId,
    ) {
        if exact_body {
            self.field_sources
                .insert(self.next_instance, (function, declaration));
        } else {
            self.field_sources.remove(&self.next_instance);
        }
        if !requirements.is_empty() {
            let name: Text = function.get_name().to_string_lossy().as_ref().into();
            self.field_copies
                .push((name, self.next_instance, requirements));
        }
    }

    pub(in crate::llvm) fn verify_field_copies(
        &self,
        module: &VbcModule,
        calls: &Map<u32, List<(u32, NativeCallReceipt<'ctx>)>>,
        sites: &Map<u32, List<ReferenceSite<'ctx>>>,
        returns: &ArrayReturns<'ctx>,
        record_loads: &crate::llvm::return_representation::RecordLoads<'ctx>,
    ) -> Result<()> {
        if self.field_copies.is_empty()
            && self.runtime_arrays.is_empty()
            && self.field_transfers.is_empty()
            && self.list_loans.is_empty()
        {
            return Ok(());
        }
        let by_id: Map<_, _> = self.bodies.values().map(|b| (b.instance, b)).collect();
        let declaration = |instance| {
            let body = *by_id.get(&instance)?;
            let f = module.get_function(body.declaration)?;
            (self.field_sources.get(&instance) == Some(&(body.function, body.declaration))
                && f.id == body.declaration
                && body.function.count_params() as usize == f.params.len()
                && !body.function.get_type().is_var_arg())
            .then_some(f)
        };
        let mut boxed = Set::new();
        let mut allocations = Set::new();
        for (&id, records) in sites {
            for site in records {
                if let ReferenceSiteKind::RecordAllocation { fields } = site.kind
                    && site.anchor.is_some()
                {
                    allocations.insert((id, site.instruction, fields as usize));
                }
                if let ReferenceSiteKind::BoxedWordField { base, field } = site.kind
                    && site.anchor.is_some()
                {
                    boxed.insert((id, site.instruction, base, field));
                }
            }
        }
        let mut incoming = Map::<_, List<_>>::new();
        let mut edges = Map::new();
        for (&caller, entries) in calls {
            for (target, edge) in entries {
                incoming.entry(*target).or_default().push((caller, edge));
                edges
                    .entry((caller, edge.instruction))
                    .and_modify(|unique| *unique = None)
                    .or_insert(Some((*target, edge)));
            }
        }
        let producer = |caller, source: Producer| {
            let (target, edge) = (*edges.get(&(caller, source.pc))?)?;
            let body = *by_id.get(&target)?;
            (edge.destination == source.dst.0
                && edge.result_view == ResultView::Word
                && edge.call.get_called_fn_value() == Some(body.function)
                && edge.result.map(|value| value.as_value_ref()) == Some(edge.call.as_value_ref())
                && declaration(target)?.params.len() == edge.arguments.len())
            .then_some(target)
        };
        let mut remaining = 262_144usize;
        // Validate an unaltered incoming word after all reference adaptations.
        let unchanged = |edge: &NativeCallReceipt<'ctx>, index: usize, reg: Reg| {
            let Some(arg) = edge.arguments.get(index) else {
                return false;
            };
            // SAFETY: resolve rebuilt this direct call from the sealed body.
            let actual = unsafe { InstructionValue::new(edge.call.as_value_ref()) }
                .get_operand(index as u32)
                .and_then(|op| op.value());
            arg.carrier_register() == Some(reg)
                && actual.is_some_and(|value| value.as_value_ref() == arg.value.as_value_ref())
        };
        let selected_call = |caller: u32, pc: usize, record: bool| {
            let (target, edge) = (*edges.get(&(caller, pc))?)?;
            let I::Call { args, dst, .. } =
                declaration(caller)?.instructions.as_deref()?.get(pc)?
            else {
                return None;
            };
            (edge.destination == dst.0
                && edge.call.get_called_fn_value() == Some(by_id.get(&target)?.function)
                && edge.arguments.len() == usize::from(args.count)
                && declaration(target)?.params.len() == edge.arguments.len()
                && args.iter().enumerate().all(|(i, r)| {
                    if record && i == 0 {
                        // RefLocal supplied the address of the owner's slot.
                        // The object consumer needs its exact loaded word.
                        record_loads.matches(edge, r)
                    } else {
                        unchanged(edge, i, r)
                    }
                }))
            .then_some(target)
        };
        let borrower = |caller, pc| selected_call(caller, pc, false);
        // Copying a runtime-sized array through List storage is a conditional
        // lowering. Require all uses of the exact selected body, including
        // potentially different argument registers in different callers.
        for (name, instance, copies) in &self.runtime_arrays {
            for &(parameter, pc) in copies {
                let fail = |why: &str| {
                    LlvmLoweringError::UnprovenArrayStorage(format!(
                        "{name} at VBC instruction {pc} (CloneTyped): runtime array parameter r{} lacks {why}",
                        parameter.0,
                    ).into())
                };
                let selected = self
                    .bodies
                    .get(name)
                    .filter(|body| body.instance == *instance)
                    .ok_or_else(|| fail("the original selected body"))?
                    .function;
                let mut uses = Set::new();
                for &(caller, edge) in incoming.get(instance).into_iter().flatten() {
                    let body = declaration(caller)
                        .and_then(|f| f.instructions.as_deref())
                        .ok_or_else(|| fail("a matching caller body"))?;
                    remaining = remaining
                        .checked_sub(body.len() + 1)
                        .ok_or_else(|| fail("the analysis budget"))?;
                    let reg = edge
                        .arguments
                        .get(usize::from(parameter.0))
                        .and_then(|arg| arg.carrier_register())
                        .ok_or_else(|| fail("an unmodified argument"))?;
                    if borrower(caller, edge.instruction) != Some(*instance)
                        || !uses.insert(edge.call.as_value_ref() as usize)
                    {
                        return Err(fail("an unchanged direct call"));
                    }
                    if !runtime_arrays::literal(body, edge.instruction, reg) {
                        return Err(fail("a proven List argument"));
                    }
                }
                if !all_uses_are_calls(selected, &uses) {
                    return Err(fail("complete incoming calls"));
                }
            }
        }
        // Each copy and loan has a separate instruction identity. Every
        // admitted output below creates mandatory obligations in this pass.
        let mut outputs = Map::<u32, List<_>>::new();
        for (_, instance, tr) in &self.field_transfers {
            outputs.entry(*instance).or_default().push(tr);
        }
        let mut checked = Map::<_, List<_>>::new();
        let mut forwarders = Map::<u32, Set<_>>::new();
        let mut pending = List::new();
        let mut proven_words = Set::new();
        let mut projections = Map::new();
        for (name, instance, tr) in &self.field_transfers {
            let fail = |step: &str| {
                LlvmLoweringError::UnprovenArrayStorage(format!(
                "{name} at VBC instruction {} (CloneTyped): record array transfer lacks {step}",tr.copy.pc
            ).into())
            };
            let Some(owner) = tr.needs.first().map(|need| need.owner) else {
                return Err(fail("record owner"));
            };
            let selected = self
                .bodies
                .get(name)
                .filter(|body| body.instance == *instance)
                .ok_or_else(|| fail("the selected copy body"))?
                .function;
            let origin = match tr.origin {
                field_transfer::Origin::Constructed(origin) => origin,
                field_transfer::Origin::Projected {
                    parent,
                    input,
                    read,
                } => {
                    if !boxed.contains(&(*instance, read, input.0, parent.field))
                        || tr.parent.is_some()
                        || !tr.loans.is_empty()
                    {
                        return Err(fail("the selected boxed child read"));
                    }
                    let mut uses = Set::new();
                    for &(caller, edge) in incoming
                        .get(instance)
                        .ok_or_else(|| fail("all enclosing arguments"))?
                    {
                        let reg = edge
                            .arguments
                            .get(usize::from(input.0))
                            .and_then(|arg| arg.carrier_register())
                            .ok_or_else(|| fail("an enclosing argument register"))?;
                        let body = declaration(caller)
                            .and_then(|f| f.instructions.as_deref())
                            .ok_or_else(|| fail("the enclosing caller body"))?;
                        let candidates = outputs
                            .get(&caller)
                            .ok_or_else(|| fail("the enclosing copy"))?;
                        remaining = remaining
                            .checked_sub((body.len() + 1) * candidates.len())
                            .ok_or_else(|| fail("enclosing input budget"))?;
                        if selected_call(caller, edge.instruction, false) != Some(*instance)
                            || !uses.insert(edge.call.as_value_ref() as usize)
                            || !candidates.iter().any(|outer| {
                                outer.parent == Some(parent)
                                    && outer.needs.first().is_some_and(|need| need.owner == owner)
                                    && outer.reaches(body, (edge.instruction, reg))
                            })
                        {
                            return Err(fail("an unchanged enclosing record copy"));
                        }
                    }
                    if !all_uses_are_calls(selected, &uses) {
                        return Err(fail("complete enclosing inputs"));
                    }
                    continue;
                }
            };
            // A parent is justified only by the selected constructor storing
            // an independently verified fresh child, never by a field type.
            let (constructor, child) = if let Some(parent) = tr.parent {
                let init = selected_call(*instance, origin.pc, false)
                    .ok_or_else(|| fail("the selected enclosing constructor"))?;
                let (_, edge) = edges
                    .get(&(*instance, origin.pc))
                    .copied()
                    .flatten()
                    .ok_or_else(|| fail("one enclosing constructor edge"))?;
                if edge.result_view != ResultView::Word
                    || edge.destination != origin.dst.0
                    || edge.result.map(|value| value.as_value_ref())
                        != Some(edge.call.as_value_ref())
                {
                    return Err(fail("the actual enclosing result"));
                }
                let f = declaration(init).ok_or_else(|| fail("the enclosing constructor body"))?;
                let candidates = outputs
                    .get(&init)
                    .ok_or_else(|| fail("an installed child copy"))?;
                remaining = remaining
                    .checked_sub(
                        candidates.len() * (f.instructions.as_ref().map_or(0, |ops| ops.len()) + 1),
                    )
                    .ok_or_else(|| fail("child installation budget"))?;
                let (child, stored) = candidates
                    .iter()
                    .find_map(|&child| {
                        field_transfer::installation(module, f, parent, owner, child)
                            .map(|installed| (child, installed))
                    })
                    .ok_or_else(|| {
                        fail("the unique returned parent with an installed child copy")
                    })?;
                if !allocations.contains(&(init, stored.allocation, stored.stores.len()))
                    || stored
                        .stores
                        .iter()
                        .any(|&(pc, field)| !boxed.contains(&(init, pc, stored.object.0, field)))
                {
                    return Err(fail("a boxed parent allocation and its exact stores"));
                }
                let field_transfer::Origin::Constructed(source) = child.origin else {
                    return Err(fail("a fresh child"));
                };
                (
                    producer(init, source).ok_or_else(|| fail("the selected child constructor"))?,
                    child,
                )
            } else {
                (
                    producer(*instance, origin).ok_or_else(|| fail("a selected constructor"))?,
                    tr,
                )
            };
            for &need in &tr.needs {
                pending.push((name, constructor, need, Request::Returned, tr.copy.pc));
            }
            let sites_here = sites
                .get(instance)
                .ok_or_else(|| fail("place observations"))?;
            for loan in &tr.loans {
                remaining = remaining
                    .checked_sub(sites_here.len() + 1)
                    .ok_or_else(|| fail("observation budget"))?;
                if !sites_here.iter().any(|site| {
                    site.instruction == loan.borrow.pc
                        && site.kind == ReferenceSiteKind::SlotOutput(loan.borrow.dst.0)
                        && site.anchor.is_some_and(|inst| {
                            inst.get_opcode() == verum_llvm::values::InstructionOpcode::Alloca
                        })
                }) {
                    return Err(fail("an exact local place"));
                }
                let receiver = selected_call(*instance, loan.call, true).ok_or_else(|| {
                    fail("the selected local record load and unchanged accompanying arguments")
                })?;
                let (source, call, target) = if let Some(parent) = tr.parent {
                    let f =
                        declaration(receiver).ok_or_else(|| fail("the enclosing mutable body"))?;
                    let observations = sites
                        .get(&receiver)
                        .ok_or_else(|| fail("a nested field observation"))?;
                    remaining = remaining
                        .checked_sub(
                            f.instructions.as_ref().map_or(0, |ops| ops.len())
                                + observations.len()
                                + 1,
                        )
                        .ok_or_else(|| fail("forwarding budget"))?;
                    let projection = field_transfer::forwarded(f, parent)
                        .ok_or_else(|| fail("a direct nested field loan"))?;
                    if !boxed.contains(&(receiver, projection.borrow.pc, 0, parent.field))
                        || !observations.iter().any(|site| {
                            site.instruction == projection.borrow.pc
                                && site.kind
                                    == ReferenceSiteKind::FieldOutput {
                                        register: projection.borrow.dst.0,
                                        base: 0,
                                        slot: false,
                                    }
                        })
                    {
                        return Err(fail("the nested field word"));
                    }
                    let (_, edge) = edges
                        .get(&(*instance, loan.call))
                        .copied()
                        .flatten()
                        .ok_or_else(|| fail("a unique parent loan"))?;
                    if !forwarders
                        .entry(receiver)
                        .or_default()
                        .insert(edge.call.as_value_ref() as usize)
                    {
                        return Err(fail("a distinct parent loan"));
                    }
                    let inner = borrower(receiver, projection.call)
                        .ok_or_else(|| fail("the unchanged nested receiver and slice"))?;
                    (receiver, projection.call, inner)
                } else {
                    (*instance, loan.call, receiver)
                };
                checked
                    .entry((source, call))
                    .or_default()
                    .push((target, constructor, child));
                let callee =
                    declaration(target).ok_or_else(|| fail("the selected mutable body"))?;
                let effects = field_transfer::preserves(module, callee, owner, &mut remaining)
                    .ok_or_else(|| fail("a storage-preserving body"))?;
                if effects
                    .fields
                    .iter()
                    .any(|&(pc, field)| !boxed.contains(&(target, pc, 0, field)))
                {
                    return Err(fail("boxed field addresses"));
                }
                for &(pc, reg) in &effects.projections {
                    proven_words.insert((target, pc, reg));
                    let observations = sites
                        .get(&target)
                        .ok_or_else(|| fail("field observations"))?;
                    remaining = remaining
                        .checked_sub(observations.len())
                        .ok_or_else(|| fail("projection budget"))?;
                    if !observations.iter().any(|site| {
                        site.instruction == pc
                            && site.kind
                                == ReferenceSiteKind::FieldOutput {
                                    register: reg.0,
                                    base: 0,
                                    slot: false,
                                }
                    }) {
                        return Err(fail("loaded field words"));
                    }
                }
                for &(pc, field) in &effects.calls {
                    projections.insert((target, pc), (owner, field));
                    let leaf = borrower(target, pc)
                        .and_then(declaration)
                        .ok_or_else(|| fail("the selected element operation"))?;
                    let ty = module
                        .get_type(owner)
                        .and_then(|t| t.fields.get(field as usize))
                        .ok_or_else(|| fail("a retained field type"))?;
                    remaining = remaining
                        .checked_sub(leaf.instructions.as_ref().map_or(0, |ops| ops.len()) + 1)
                        .ok_or_else(|| fail("element observation budget"))?;
                    if !field_transfer::elements_only(leaf, &ty.type_ref) {
                        return Err(fail("an element-only field loan"));
                    }
                }
            }
        }
        for (id, uses) in forwarders {
            if !all_uses_are_calls(by_id[&id].function, &uses) {
                return Err(LlvmLoweringError::UnprovenArrayStorage(
                    "nested field receiver has unverified parent inputs".into(),
                ));
            }
        }
        for (name, root, requirements) in &self.field_copies {
            for &need in requirements {
                let request = if declaration(*root).is_some_and(|f| {
                    usize::from(need.parameter.0) < f.params.len()
                        && parameter_fields::parameter(f, need.parameter) == Some(need.owner)
                }) {
                    Request::Input(need.parameter)
                } else {
                    Request::LocalField(need.read, need.parameter)
                };
                let site_pc = if matches!(request, Request::LocalField(_, _)) {
                    need.read
                } else {
                    need.read + 1
                };
                pending.push((name, *root, need, request, site_pc));
            }
        }
        for (name, root, need, request, pc) in pending {
            let fail = || {
                LlvmLoweringError::UnprovenArrayStorage(format!(
                "{name} at VBC instruction {pc} (CloneTyped): incoming record r{} field {} lacks a sealed matching array producer",
                need.parameter.0,need.field).into())
            };
            if matches!(request, Request::Input(_) | Request::LocalField(_, _))
                && (self
                    .bodies
                    .get(name)
                    .is_none_or(|body| body.instance != root)
                    || !boxed.contains(&(root, need.read, need.parameter.0, need.field)))
            {
                return Err(fail());
            }
            let mut work = List::from_iter([(root, request, 0usize)]);

            while let Some((instance, request, depth)) = work.pop() {
                if depth > 64 {
                    return Err(fail());
                }
                let f = declaration(instance).ok_or_else(fail)?;
                let mut sources = List::new();
                match request {
                    Request::Returned => sources.push((instance, None)),
                    Request::LocalField(read_pc, obj) => {
                        sources.push((instance, Some((read_pc, obj))));
                    }
                    Request::Input(parameter) => {
                        if parameter_fields::parameter(f, parameter) != Some(need.owner) {
                            return Err(fail());
                        }
                        let target = by_id[&instance].function;
                        let mut uses = Set::new();
                        for &(caller, edge) in incoming.get(&instance).ok_or_else(fail)? {
                            remaining = remaining.checked_sub(1).ok_or_else(fail)?;
                            let index = usize::from(parameter.0);
                            let reg = edge
                                .arguments
                                .get(index)
                                .and_then(|arg| arg.carrier_register())
                                .ok_or_else(fail)?;
                            if !unchanged(edge, index, reg) {
                                return Err(fail());
                            }
                            let op = declaration(caller)
                                .and_then(|f| f.instructions.as_deref())
                                .and_then(|body| body.get(edge.instruction));
                            if !matches!(op, Some(I::Call { args, .. }) if args.iter().nth(index) == Some(reg)
                                    && usize::from(args.count) == edge.arguments.len())
                                || edge.call.get_called_fn_value() != Some(target)
                                || !uses.insert(edge.call.as_value_ref() as usize)
                            {
                                return Err(fail());
                            }
                            sources.push((caller, Some((edge.instruction, reg))));
                        }
                        if !all_uses_are_calls(target, &uses) {
                            return Err(fail());
                        }
                    }
                }
                for (caller, site) in sources {
                    let f = declaration(caller).ok_or_else(fail)?;
                    let body = f.instructions.as_deref().ok_or_else(fail)?;
                    remaining = remaining.checked_sub(body.len() + 1).ok_or_else(fail)?;
                    if let Some(site) = site
                        && let Some(candidates) = outputs.get(&caller)
                    {
                        remaining = remaining
                            .checked_sub(candidates.len() * (body.len() + 1))
                            .ok_or_else(fail)?;
                        if candidates.iter().any(|tr| tr.supplies(body, site, need)) {
                            // This transfer's independent constructor and mutation
                            // obligations are in the same mandatory work set.
                            continue;
                        }
                    }
                    match parameter_fields::source(module, f, site, need).ok_or_else(fail)? {
                        Source::Parameter(input) => {
                            work.push((caller, Request::Input(input), depth + 1))
                        }
                        Source::Constructor(call) => work.push((
                            producer(caller, call).ok_or_else(fail)?,
                            Request::Returned,
                            depth + 1,
                        )),
                        Source::Stored {
                            allocation,
                            pc,
                            object,
                            array,
                        } => {
                            let count = module.get_type(need.owner).ok_or_else(fail)?.fields.len();
                            if !allocations.contains(&(caller, allocation, count))
                                || !boxed.contains(&(caller, pc, object.0, need.field))
                            {
                                return Err(fail());
                            }
                            if let Some(call) = array {
                                let id = producer(caller, call).ok_or_else(fail)?;
                                let callee = declaration(id).ok_or_else(fail)?;
                                let instructions =
                                    callee.instructions.as_deref().ok_or_else(fail)?;
                                remaining =
                                    remaining.checked_sub(instructions.len()).ok_or_else(fail)?;
                                let field = module
                                    .get_type(need.owner)
                                    .and_then(|t| t.fields.get(need.field as usize))
                                    .ok_or_else(fail)?;
                                let norm_callee_ret = crate::llvm::array_storage::normalize_byte_array(
                                    Some(module),
                                    &callee.return_type,
                                );
                                let norm_field_decl = field.declaration_type.as_ref().map(|d| {
                                    crate::llvm::array_storage::normalize_byte_array(Some(module), d)
                                });
                                if norm_field_decl.as_deref() != Some(norm_callee_ret.as_ref())
                                    || callee.semantic_return.as_ref().is_some_and(|ty| {
                                        crate::llvm::array_storage::normalize_byte_array(
                                            Some(module),
                                            ty,
                                        )
                                        .as_ref()
                                            != norm_callee_ret.as_ref()
                                    })
                                    || returns.arrays.get(&by_id[&id].function)
                                        != Some(&need.expected)
                                    || straight_line_array_return(instructions)
                                        != Some(need.expected)
                                {
                                    return Err(fail());
                                }
                            }
                        }
                    }
                }
            }
        }
        // Record every source of a mutable List word. A copy has already
        // checked the List extent. A projected field is also reachable before
        // any copy, so each constructor must independently prove its pushes.
        let mut offers = Set::new();
        for (name, instance, copies, _) in &self.list_loans {
            let fail = || {
                LlvmLoweringError::UnprovenArrayStorage(
                    format!("{name}: missing selected loan of a copied List field").into(),
                )
            };
            if self
                .bodies
                .get(name)
                .is_none_or(|body| body.instance != *instance)
            {
                return Err(fail());
            }
            for copy in copies {
                if !self
                    .field_copies
                    .iter()
                    .any(|(_, id, needs)| *id == *instance && needs.contains(&copy.need))
                {
                    return Err(fail());
                }
                let ty = &module
                    .get_type(copy.need.owner)
                    .and_then(|owner| owner.fields.get(copy.need.field as usize))
                    .ok_or_else(fail)?
                    .type_ref;
                let observations = sites.get(instance).ok_or_else(fail)?;
                for &(pc, loan) in &copy.calls {
                    let list_loans::Loan::Copy { site, source, reg } = loan else {
                        return Err(fail());
                    };
                    let leaf = borrower(*instance, pc).ok_or_else(fail)?;
                    let f = declaration(leaf).ok_or_else(fail)?;
                    remaining = remaining
                        .checked_sub(
                            observations.len() + f.instructions.as_ref().map_or(0, |b| b.len()) + 1,
                        )
                        .ok_or_else(fail)?;
                    if !observations.iter().any(|o| {
                        o.instruction == site
                            && o.kind
                                == ReferenceSiteKind::PassthroughOutput {
                                    register: reg.0,
                                    source: source.0,
                                }
                    }) || !field_transfer::elements_only(f, ty)
                    {
                        return Err(fail());
                    }
                    offers.insert((*instance, pc, leaf));
                }
            }
        }
        let mut observed = Set::new();
        for (name, root, _, reader) in &self.list_loans {
            let Some(reader) = reader else {
                continue;
            };
            let fail = |why: &str| {
                LlvmLoweringError::UnprovenArrayStorage(
                    format!("{name}: mutable fixed-array argument r0 lacks {why}").into(),
                )
            };
            let f = declaration(*root).ok_or_else(|| fail("a sealed body"))?;
            let ty = &f
                .params
                .first()
                .ok_or_else(|| fail("a parameter"))?
                .type_ref;
            for (&pc, &(dst, proof)) in &reader.producers {
                let id = producer(*root, Producer { pc, dst })
                    .ok_or_else(|| fail("a selected table"))?;
                if by_id[&id].declaration != proof.target
                    || returns.scalar_lists.get(&by_id[&id].function) != Some(&proof)
                {
                    return Err(fail("a matching table producer"));
                }
            }
            let mut uses = Set::new();
            for &(caller, edge) in incoming.get(root).ok_or_else(|| fail("incoming calls"))? {
                remaining = remaining
                    .checked_sub(1)
                    .ok_or_else(|| fail("analysis budget"))?;
                if borrower(caller, edge.instruction) != Some(*root)
                    || !uses.insert(edge.call.as_value_ref() as usize)
                {
                    return Err(fail("an unchanged direct argument"));
                }
                if offers.contains(&(caller, edge.instruction, *root)) {
                    continue;
                }
                let caller_fn = declaration(caller).ok_or_else(|| fail("a projection body"))?;
                let body = caller_fn
                    .instructions
                    .as_deref()
                    .ok_or_else(|| fail("a projection body"))?;
                remaining = remaining
                    .checked_sub(body.len())
                    .ok_or_else(|| fail("projection budget"))?;
                let flow = InstructionFlow::build(module, body)?;
                let Some(list_loans::Loan::Projected { site, field, reg }) =
                    list_loans::loan(&flow, body, edge.instruction)
                else {
                    return Err(fail("a definite field projection"));
                };
                let Some(&(owner, actual)) = projections.get(&(caller, edge.instruction)) else {
                    return Err(fail("a preserving projection"));
                };
                if field != actual
                    || module
                        .get_type(owner)
                        .and_then(|t| t.fields.get(field as usize))
                        .map(|d| &d.type_ref)
                        != Some(ty)
                    || !proven_words.contains(&(caller, site, reg))
                {
                    return Err(fail("an exact projected word"));
                }
                if !observed.insert((caller, field)) {
                    continue;
                }
                let mut borrowers = Set::new();
                for &(outer, loan) in incoming
                    .get(&caller)
                    .ok_or_else(|| fail("all record inputs"))?
                {
                    remaining = remaining
                        .checked_sub(1)
                        .ok_or_else(|| fail("record input budget"))?;
                    let records = checked
                        .get(&(outer, loan.instruction))
                        .ok_or_else(|| fail("a private record"))?;
                    if !borrowers.insert(loan.call.as_value_ref() as usize) {
                        return Err(fail("a checked unique record loan"));
                    }
                    for &(target, init, tr) in records {
                        if target != caller {
                            return Err(fail("the selected record mutation"));
                        }
                        let need = tr
                            .needs
                            .iter()
                            .find(|n| n.field == field && n.owner == owner)
                            .ok_or_else(|| fail("the selected record field"))?;
                        let created =
                            declaration(init).ok_or_else(|| fail("a record constructor body"))?;
                        remaining = remaining
                            .checked_sub(created.instructions.as_ref().map_or(0, |b| b.len()))
                            .ok_or_else(|| fail("constructor budget"))?;
                        let Some(Source::Stored {
                            array: Some(array), ..
                        }) = parameter_fields::source(module, created, None, *need)
                        else {
                            return Err(fail("a stored List producer"));
                        };
                        let output =
                            producer(init, array).ok_or_else(|| fail("a direct List result"))?;
                        let proof = returns
                            .scalar_lists
                            .get(&by_id[&output].function)
                            .ok_or_else(|| fail("a selected array with a checked List extent"))?;
                        if proof.target != by_id[&output].declaration
                            || !matches!(ty,verum_vbc::TypeRef::Array{length,..} if *length==proof.length)
                        {
                            return Err(fail("the declared List extent"));
                        }
                    }
                }
                if !all_uses_are_calls(by_id[&caller].function, &borrowers) {
                    return Err(fail("a closed set of record callers"));
                }
            }
            if !all_uses_are_calls(by_id[root].function, &uses) {
                return Err(fail("a closed set of direct callers"));
            }
        }

        Ok(())
    }
}
