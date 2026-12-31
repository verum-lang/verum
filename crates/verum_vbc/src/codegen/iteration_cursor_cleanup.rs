//! A semantic record may have an opaque runtime carrier. Even a by-value
//! conversion returning Self is insufficient evidence to free its result.
//! Retain the producer and the selected protocol slots until the bodies have
//! been linked. A separate proof recovers ownership from relocated archive
//! code. No producer permission crosses the archive boundary.
use super::VbcCodegen;
use crate::{
    Instruction,
    drop_plan::{self, DropPlan},
    instruction::Reg,
    iteration_step::{isolated_step, scalar},
    module::{FunctionDescriptor, FunctionId, VbcFunction, VbcModule},
    mono::TypeSubstitution,
    types::{StringId, TypeId, TypeRef},
    value_use::ValueUsePlan,
};
use verum_ast::method_dispatch::ReceiverKind;
use verum_common::{List, Maybe};

mod factory;
mod linked;

#[cfg(test)]
#[path = "../../tests/iteration_cursor_cleanup/guards.rs"]
mod guards;

#[derive(Clone, Debug)]
pub(super) struct CursorSite {
    start: usize,
    entry: usize,
    owner: Reg,
    cursor: TypeRef,
    factory: Maybe<FunctionId>,
    conversion: FunctionId,
    step: FunctionId,
    protocol: TypeId,
}

pub(super) struct CursorSites {
    body: [u8; 32],
    sites: List<CursorSite>,
    imported: Maybe<linked::Candidate>,
}

impl VbcCodegen {
    pub(super) fn record_cursor_site(
        &mut self,
        start: usize,
        conversion: FunctionId,
        owner: Reg,
        cursor: &TypeRef,
        protocol: TypeId,
        item: &TypeRef,
    ) {
        let Some(base) = cursor.base_type_id() else {
            return;
        };
        if !base.is_semantic_type() || !scalar(item) {
            return;
        }
        let Some(record) = self.type_by_id(base) else {
            return;
        };
        if record.kind != crate::types::TypeKind::Record
            || record.source_declaration.is_none()
            || record.drop_fn.is_some()
            || record.clone_fn.is_some()
            || record.is_transparent_wrapper
        {
            return;
        }
        let entry = self.ctx.current_pc();
        let Some(code) = self.ctx.instructions.get(start..entry) else {
            return;
        };
        let Some(Producer {
            root,
            argument,
            factory,
        }) = fresh_record(code, owner, base, record.fields.len(), conversion)
        else {
            return;
        };
        if self.ctx.has_label_in_instruction_range(start + 1, entry)
            || [root, argument].into_iter().any(|slot| {
                self.ctx.registers.is_local_register(slot)
                    || self.ctx.registers.is_referent_pinned(slot)
                    || self.ctx.is_raw_pointer(slot)
            })
        {
            return;
        }

        // Resolve the same protocol row that supplied Item, including the
        // actual receiver arguments. An unrelated method of this name cannot
        // authorize cleanup, nor can a bounded or borrowed iterator.
        let Ok(slots) =
            self.implementation_member_names(self.type_by_id(protocol), std::iter::empty())
        else {
            return;
        };
        let Some(slot) = slots.iter().position(|name| name.as_str() == "next") else {
            return;
        };
        let mut budget = crate::types::MAX_TYPE_REF_NODES;
        let Some((Some(step), selected_item)) = self.proven_member_and_method(
            cursor,
            protocol,
            &[],
            "Item",
            Some(slot),
            0,
            &mut budget,
        ) else {
            return;
        };
        if &selected_item == item {
            self.ctx.registers.value_uses.cursor_sites.push(CursorSite {
                start,
                entry,
                owner,
                cursor: cursor.clone(),
                factory: factory.map(|(id, _)| id),
                conversion,
                step,
                protocol,
            });
        }
    }
}

struct Producer {
    root: Reg,
    argument: Reg,
    factory: Maybe<(FunctionId, u8)>,
}

/// No place, projection, saved copy or call may intervene between creating
/// the shell, initializing each field once and handing the shell to the
/// consuming call. The argument may occupy the result's own temporary
/// or a separate staging slot (for example, with a source map).
fn fresh_record(
    code: &[Instruction],
    owner: Reg,
    base: TypeId,
    fields: usize,
    conversion: FunctionId,
) -> Maybe<Producer> {
    use Instruction::*;
    let [
        producer @ ..,
        Call { dst, func_id, args },
        Mov {
            dst: binding,
            src: value,
        },
    ] = code
    else {
        return None;
    };
    if *func_id != conversion.0
        || *binding != owner
        || args.start == owner
        || *dst == owner
        || value != dst
        || args.count != 1
    {
        return None;
    }
    let constructor = match producer {
        [init @ .., Mov { dst: arg, src }] if *arg == args.start && src == dst && arg != dst => {
            init
        }
        _ if args.start == *dst => producer,
        _ => return None,
    };
    let factory = match constructor {
        [
            inputs @ ..,
            Call {
                dst: result,
                func_id,
                args,
            },
        ] if result == dst => {
            // Only straight-line argument evaluation. A reference, hidden
            // operand or control transfer needs a separate ownership proof.
            for op in inputs {
                match op {
                    LoadI { .. }
                    | LoadSmallI { .. }
                    | LoadTrue { .. }
                    | LoadFalse { .. }
                    | Mov { .. }
                    | GetF { .. } => {}
                    CloneTyped { type_ref, .. } if scalar(type_ref) => {}
                    _ => return None,
                }
            }
            Some((FunctionId(*func_id), args.count))
        }
        _ => {
            let (root, ty, count) = super::direct_registers::fresh_record_operand(constructor)?;
            if root != *dst || ty != base || count != fields {
                return None;
            }
            None
        }
    };
    Some(Producer {
        root: *dst,
        argument: args.start,
        factory,
    })
}

impl CursorSites {
    pub(super) fn seal(code: &[Instruction], sites: List<CursorSite>) -> Maybe<Self> {
        (!sites.is_empty()).then(|| Self {
            body: ValueUsePlan::body_hash(code),
            sites,
            imported: None,
        })
    }

    pub(super) fn imported(code: &[Instruction]) -> Maybe<Self> {
        let candidate = linked::Candidate::find(code)?;
        Some(Self {
            body: ValueUsePlan::body_hash(code),
            sites: List::new(),
            imported: Some(candidate),
        })
    }

    /// Check the producer seal in its original ID space. Authorize cleanup
    /// against the final call operands, implementation rows and linked bodies.
    pub(super) fn apply(
        &self,
        module: &mut VbcModule,
        function: &VbcFunction,
        index: usize,
        lookup: impl Fn(FunctionId) -> Maybe<FunctionId>,
    ) {
        // Native Call tries the caller-relative ID before the literal
        // operand. Require a fully relocated caller on both producer paths.
        if self.imported.is_some()
            || module.functions[index].func_id_base != 0
            || self.body != ValueUsePlan::body_hash(&function.instructions)
        {
            return;
        }
        for site in &self.sites {
            let factory = match site.factory {
                Some(id) => {
                    let Some(linked) = lookup(id) else { continue };
                    Some(linked)
                }
                None => None,
            };
            let Some(conversion) = lookup(site.conversion) else {
                continue;
            };
            let Some(step) = lookup(site.step) else {
                continue;
            };
            let Some(code) = module.functions[index].instructions.as_deref() else {
                return;
            };
            let Some(end) = site.authorize(module, code, factory, conversion, step) else {
                continue;
            };
            site.publish(&mut module.functions[index], end);
        }
    }
}

impl CursorSite {
    fn publish(&self, function: &mut FunctionDescriptor, end: usize) {
        let outgoing = function.instructions.as_mut().expect("linked body");
        if self.factory.is_some() {
            // The conversion copies its one argument to its own frame
            // before publishing the result. Do not leave a second raw
            // address behind in a staging slot after the owner is freed.
            // Keep the ordinal and the instruction charge unchanged.
            let Instruction::Call { dst, args, .. } = &mut outgoing[self.entry - 2] else {
                unreachable!("sealed cursor conversion")
            };
            if args.start != *dst {
                let staging = args.start;
                args.start = *dst;
                outgoing[self.entry - 3] = Instruction::LoadUnit { dst: staging };
            }
        }
        for op in &mut outgoing[self.entry..end] {
            if matches!(op, Instruction::DropRef { src } if *src == self.owner) {
                *op = Instruction::DropTyped {
                    src: self.owner,
                    type_ref: self.cursor.clone(),
                };
            }
        }
    }
    fn authorize(
        &self,
        module: &VbcModule,
        code: &[Instruction],
        factory_id: Maybe<FunctionId>,
        conversion_id: FunctionId,
        step_id: FunctionId,
    ) -> Maybe<usize> {
        use Instruction::*;
        let cursor = &self.cursor;
        let [
            TryBegin { handler_offset },
            BindMethodReceiver { type_ref },
            CallM {
                dst,
                receiver,
                method_id,
                args,
            },
            ..,
        ] = code.get(self.entry..)?
        else {
            return None;
        };
        if *receiver != self.owner || dst == receiver || type_ref != cursor || args.count != 0 {
            return None;
        }
        let handler = self.entry.checked_add_signed(*handler_offset as isize)?;
        let [.., DropRef { src: normal }, TryEnd, Jmp { offset: 3 }] =
            code.get(self.entry..handler)?
        else {
            return None;
        };
        let [
            DropTyped {
                src: exceptional,
                type_ref,
            },
            RethrowException,
            ..,
        ] = code.get(handler..)?
        else {
            return None;
        };
        if *normal != self.owner || normal != exceptional || type_ref != cursor {
            return None;
        }

        let DropPlan::Record {
            owner,
            owner_args,
            fields,
            ..
        } = drop_plan::build(module, cursor).ok()?
        else {
            return None;
        };
        let record = module.get_type(owner)?;
        let carrier = module.declared_runtime_carrier(owner)?;
        if !carrier.retained_storage_parameters().is_empty()
            || carrier.runtime_copy_storage().is_some()
            || carrier.is_concurrency()
            || record.is_transparent_wrapper
            || record.clone_fn.is_some()
            || record.drop_fn.is_some()
        {
            return None;
        }
        // Deferred blocks can move before the caller is sealed. Check the
        // actual outgoing producer and both relocated targets, not just a
        // source offset or a numeric ID that could coincidentally be local.
        let producer = fresh_record(
            code.get(self.start..self.entry)?,
            self.owner,
            owner,
            record.fields.len(),
            conversion_id,
        )?;
        if self.factory.is_some() != factory_id.is_some()
            || producer.factory.map(|(id, _)| id) != factory_id
        {
            return None;
        }
        // Repeat the VM's qualified dispatch with the actual selector. Its
        // declaration tag can differ from the source ordinal. All applicable
        // rows must agree, including those linked after this caller.
        let (selected, arguments) = module
            .bound_protocol_method(
                cursor,
                StringId(*method_id),
                args.count,
                None,
                &[],
                &mut |head, qualifier, member, static_only| {
                    if head != owner
                        || static_only
                        || member != "next"
                        || !qualifier.is_some_and(|name| name.contains('.'))
                    {
                        return Ok(None);
                    }
                    Ok(module
                        .protocol_member_owner(head, qualifier, member, false)?
                        .filter(|(protocol, _)| protocol.0 == self.protocol.0))
                },
            )
            .ok()??;
        let conversion = module.get_function(conversion_id)?;
        let step = module.get_function(step_id)?;
        if conversion.id != conversion_id
            || module.resolved_function_id(conversion_id.0) != conversion_id
            || crate::record_call::source_cursor(module, conversion)? != owner
            || step.id != step_id
            || selected != step_id
        {
            return None;
        }
        // Native instance lowering looks up the selected body's linkage
        // again. A different same-named body cannot stand in for this
        // protocol slot. Specialization receipts do not exist yet, so a
        // pending generic application cannot authorize cleanup either.
        if !arguments.is_empty()
            || step.intrinsic_name.is_some()
            || module.source_instance_method(module.get_string(step.name)?, args.count)? != step_id
        {
            return None;
        }
        let substitution = TypeSubstitution::new(&record.type_params, &owner_args);
        if Some(owner) != cursor.base_type_id()
            || record.fields.len() != fields.len()
            || !fields.iter().all(|field| matches!(field, DropPlan::Ignore))
            || !record.fields.iter().all(|field| {
                field
                    .declaration_type
                    .as_ref()
                    .and_then(|ty| substitution.apply(ty).ok())
                    .is_some_and(|ty| scalar(&ty))
            })
        {
            return None;
        }

        if let Some((id, count)) = producer.factory {
            // On the first successful step the result replaces the last
            // temporary containing the cursor's address.
            if producer.root != *dst || module.resolved_function_id(id.0) != id {
                return None;
            }
            factory::verify(module, id, count, cursor, record, &substitution)?;
        }

        // The successful conversion must transfer this very parameter. No
        // side channel can retain it, and an exceptional return cannot enter
        // the caller's cleanup region.
        let [
            TryBegin { handler_offset: 4 },
            Mov { dst, src: Reg(0) },
            TryEnd,
            Ret { value },
            DropTyped {
                src: Reg(0),
                type_ref: parameter,
            },
            RethrowException,
        ] = conversion.instructions.as_deref()?
        else {
            return None;
        };
        if dst != value
            || *dst == Reg(0)
            || parameter != cursor
            || !method(conversion, cursor, ReceiverKind::SelfValue)
            || !method(step, cursor, ReceiverKind::SelfMut)
            || !step
                .instructions
                .as_deref()?
                .iter()
                .all(|op| isolated_step(op, fields.len()))
        {
            return None;
        }
        Some(handler)
    }
}

fn method(descriptor: &FunctionDescriptor, cursor: &TypeRef, kind: ReceiverKind) -> bool {
    descriptor
        .instructions
        .as_ref()
        .is_some_and(|body| !body.is_empty())
        && descriptor.has_source_body
        && descriptor.owned_value_parameters
        && descriptor.source_receiver.as_ref() == Some(cursor)
        && descriptor
            .source_signature
            .as_deref()
            .map(ReceiverKind::from_declaration)
            == Some(kind)
        && descriptor.params.len() == 1
        && descriptor.contexts.is_empty()
        && descriptor.closure_capture_count.is_none()
        && !descriptor.is_generator
}
