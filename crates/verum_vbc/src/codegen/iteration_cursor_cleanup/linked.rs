//! Recover only a factory handoff with separate staging. An archive
//! supplies the operation sequence, never the right to retire the cursor.
use super::{
    CursorSite, FunctionId, Instruction as I, StringId, TypeId, VbcCodegen, VbcModule, scalar,
};
use crate::types::{ProtocolApplication, ProtocolId, TypeKind};
use verum_common::{List, Maybe, well_known_types::WellKnownProtocol};

mod flow;

#[cfg(all(test, feature = "compression"))]
#[path = "../../../tests/iteration_cursor_cleanup/linked.rs"]
mod tests;

impl VbcCodegen {
    // Select all targets on one immutable image. Mutating a descriptor
    // invalidates the name index. Neither factory nor conversion nor an
    // isolated step can itself contain a candidate handoff.
    pub(in crate::codegen) fn lower_imported_cursors(
        &self,
        module: &mut VbcModule,
        lookup: impl Fn(FunctionId) -> Maybe<FunctionId>,
    ) {
        let mut changes = List::new();
        for (&id, group) in &self.cursor_sites {
            let Some(candidate) = &group.imported else {
                continue;
            };
            let Some(linked) = lookup(id) else { continue };
            let index = linked.0 as usize;
            let Some(original) = self.functions.get(index) else {
                continue;
            };
            if original.descriptor.id != id
                || self.temporary_loans.contains_key(&id)
                || group.body != super::ValueUsePlan::body_hash(&original.instructions)
            {
                continue;
            }
            if let Some((site, end)) = candidate.prove(module, linked, &lookup) {
                changes.push((index, site, end));
            }
        }
        for (index, site, end) in changes {
            site.publish(&mut module.functions[index], end);
        }
    }
}

// These IDs belong to the importing compilation. All lookups below use
// the final image, including its actual protocol slots and method tags.
pub(super) struct Candidate {
    entry: usize,
    factory: FunctionId,
    conversion: FunctionId,
}

impl Candidate {
    pub(super) fn find(code: &[I]) -> Maybe<Self> {
        if code.len() > 2048 {
            return None;
        }
        let mut result = None;
        for (pc, op) in code.iter().enumerate() {
            if !matches!(op, I::BindMethodReceiver { .. }) || pc < 5 {
                continue;
            }
            let [
                I::Call { func_id: make, .. },
                I::Mov { .. },
                I::Call {
                    func_id: convert, ..
                },
                I::Mov { .. },
                I::TryBegin { .. },
            ] = &code[pc - 5..pc]
            else {
                continue;
            };
            if result.is_some() {
                return None;
            }
            result = Some(Self {
                entry: pc - 1,
                factory: FunctionId(*make),
                conversion: FunctionId(*convert),
            });
        }
        result
    }

    fn prove(
        &self,
        module: &VbcModule,
        id: FunctionId,
        lookup: impl Fn(FunctionId) -> Maybe<FunctionId>,
    ) -> Maybe<(CursorSite, usize)> {
        let function = module.get_function(id)?;
        if function.id != id
            || function.func_id_base != 0
            || function.is_generator
            || function.closure_capture_count.is_some()
            || !function.contexts.is_empty()
            || !function.has_source_body
            || function.intrinsic_name.is_some()
            || function
                .source_signature
                .as_ref()
                .is_none_or(|s| s.is_async || s.extern_abi.is_some())
        {
            return None;
        }
        let code = function.instructions.as_deref()?;
        let site = self.select(module, code, lookup)?;
        let end = site.authorize(module, code, site.factory, site.conversion, site.step)?;
        if function.value_uses.as_ref().is_some_and(|plan| {
            plan.uses.iter().any(|receipt| {
                let at = receipt.instruction as usize;
                at == site.entry - 3 || at == site.entry - 2 || at == end - 3
            })
        }) {
            return None;
        }
        flow::private(module, function, &site, end)?;
        Some((site, end))
    }

    fn select(
        &self,
        module: &VbcModule,
        code: &[I],
        lookup: impl Fn(FunctionId) -> Maybe<FunctionId>,
    ) -> Maybe<CursorSite> {
        let [
            I::BindMethodReceiver { type_ref: cursor },
            I::CallM {
                receiver,
                method_id,
                ..
            },
            ..,
        ] = code.get(self.entry + 1..)?
        else {
            return None;
        };
        if !crate::mono::is_concrete_type(cursor) {
            return None;
        }
        let owner = cursor.base_type_id()?;
        let conversion = lookup(self.conversion)?;
        let (step, arguments) = module
            .try_applied_bound_method(cursor, StringId(*method_id), 0, None, &[])
            .ok()??;
        let protocol = implementation(module, owner, WellKnownProtocol::Iterator, "next", step)?;
        let into = implementation(
            module,
            owner,
            WellKnownProtocol::IntoIterator,
            "into_iter",
            conversion,
        )?;
        let projection = |protocol, member| {
            let application = ProtocolApplication {
                protocol,
                args: Default::default(),
            };
            crate::associated_types::resolve_projection(
                module,
                cursor,
                Some(&application),
                member,
                &[],
            )
            .ok()?
        };
        let item = projection(protocol, "Item")?;
        if !arguments.is_empty()
            || !scalar(&item)
            || projection(into, "Item")? != item
            || &projection(into, "IntoIter")? != cursor
        {
            return None;
        }
        Some(CursorSite {
            start: self.entry - 4,
            entry: self.entry,
            owner: *receiver,
            cursor: cursor.clone(),
            factory: Some(lookup(self.factory)?),
            conversion,
            step,
            protocol: TypeId(protocol.0),
        })
    }
}

fn implementation(
    module: &VbcModule,
    owner: TypeId,
    role: WellKnownProtocol,
    member: &str,
    target: FunctionId,
) -> Maybe<ProtocolId> {
    let name = crate::module::qualify_module_name(
        role.canonical_archive_modules().first()?,
        role.as_str(),
    );
    let (protocol, false) = module
        .protocol_member_owner(owner, Some(&name), member, false)
        .ok()??
    else {
        return None;
    };
    let declaration = module.get_type(TypeId(protocol.0))?;
    if declaration.kind != TypeKind::Protocol {
        return None;
    }
    let mut slots = declaration
        .variants
        .iter()
        .filter(|v| module.get_string(v.name) == Some(member));
    let slot = slots.next()?.tag as usize;
    if slots.next().is_some() {
        return None;
    }
    let method = module.get_function(target)?;
    let scope = method.source_definition?.implementation_scope?;
    let record = module.get_type(owner)?;
    record
        .protocols
        .iter()
        .any(|row| {
            row.protocol == protocol
                && row.methods.get(slot) == Some(&target.0)
                && row
                    .application
                    .as_ref()
                    .is_some_and(|a| a.arguments.is_empty() && a.scope == scope)
                && module.implementation_owns_method_receiver(record, row, method)
        })
        .then_some(protocol)
}
