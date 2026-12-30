//! Exact declaration lookup for the original CallM selector. This does not
//! select a runtime carrier or authorize a borrow. A miss (including ambiguous
//! overloads) only disables the declared-body route, never other dispatch.
use super::{Arc, BoundCache, FunctionId, Maybe, SLOTS, StringId, VbcModule};
use crate::module::FunctionDescriptor;
use verum_common::{List, Text};

const _: () = assert!(SLOTS >= 2 && SLOTS.is_power_of_two());

#[derive(Clone, Copy, Debug)]
pub(super) struct Instance {
    selector: StringId,
    arity: u8,
    target: Maybe<FunctionId>,
}

impl Instance {
    #[inline]
    fn slot(selector: StringId, arity: u8) -> usize {
        let key = selector.0.wrapping_mul(0x85eb_ca77) ^ u32::from(arity);
        (key ^ (key >> 16)) as usize & (SLOTS - 1)
    }

    #[inline]
    fn lookup<const PAIRED: bool>(
        slots: &[Maybe<Self>],
        selector: StringId,
        arity: u8,
    ) -> Maybe<Self> {
        let index = Self::slot(selector, arity);
        let exact = |hit: &Self| hit.selector == selector && hit.arity == arity;
        let primary = slots.get(index)?.filter(exact);
        if PAIRED && primary.is_none() {
            slots.get(index ^ 1)?.filter(exact)
        } else {
            primary
        }
    }

    fn record<const PAIRED: bool>(
        slots: &mut List<Maybe<Self>>,
        selector: StringId,
        arity: u8,
        target: Maybe<FunctionId>,
    ) {
        if slots.is_empty() {
            slots.resize(SLOTS, None);
        }
        let index = Self::slot(selector, arity);
        let displaced = slots[index].replace(Self {
            selector,
            arity,
            target,
        });
        // Two alternating declarations with the same hash must not force
        // both names to be resolved again on every turn. Keep a displaced
        // answer (including a confirmed miss) in the same adjacent pair.
        // Witness resolution has a separate, direct-mapped table.
        if PAIRED && displaced.is_some() {
            slots[index ^ 1] = displaced;
        }
    }
}

impl BoundCache {
    /// Only immutable declaration data is cached. Always dereference the
    /// physical function index against the image in which it was resolved.
    #[inline]
    pub(in crate::interpreter) fn declared_instance<'m>(
        &mut self,
        module: &'m Arc<VbcModule>,
        selector: StringId,
        arity: u8,
    ) -> Maybe<(FunctionId, &'m FunctionDescriptor)> {
        let target = if self.owner.as_ptr() == Arc::as_ptr(module)
            && let Some(hit) = Instance::lookup::<true>(self.instances.as_slice(), selector, arity)
        {
            hit.target
        } else {
            let target = find_instance(module, selector, arity);
            self.prepare(module);
            Instance::record::<true>(&mut self.instances, selector, arity, target);
            target
        }?;
        Some((target, module.get_function(target)?))
    }

    /// A qualified witness requires an exact source declaration. Its search
    /// cannot share answers with the instance route, which includes local
    /// aliases and resolves competing declarations differently. Cache clean
    /// misses but never convert an ambiguity into a miss. Actual type arguments
    /// and receiver admission remain properties of the current call.
    #[inline]
    pub(in crate::interpreter) fn witnessed_declaration<'m>(
        &mut self,
        module: &'m Arc<VbcModule>,
        selector: StringId,
        arity: u8,
    ) -> Result<Maybe<(FunctionId, &'m FunctionDescriptor)>, Text> {
        if self.owner.as_ptr() == Arc::as_ptr(module)
            && let Some(hit) = Instance::lookup::<false>(self.witnessed.as_slice(), selector, arity)
        {
            return Ok(hit
                .target
                .and_then(|id| module.get_function(id).map(|f| (id, f))));
        }
        #[cfg(test)]
        {
            self.witness_scans += 1;
        }
        let selected = module.witnessed_source_declaration(selector, arity)?;
        self.prepare(module);
        Instance::record::<false>(
            &mut self.witnessed,
            selector,
            arity,
            selected.map(|(id, _)| id),
        );
        Ok(selected)
    }
}

fn find_instance(module: &VbcModule, selector: StringId, argument_count: u8) -> Maybe<FunctionId> {
    let method = module.get_string(selector)?;
    // Source modules can retain the local name on disk and its owner in a
    // separate field. Both forms must identify the same declaration exactly.
    let (type_name, member) = method.rsplit_once('.')?;
    let local_name = type_name
        .rsplit_once('.')
        .map(|(_, leaf)| format!("{leaf}.{member}"));
    let mut candidates = module
        .functions_named(method)
        .chain(
            local_name
                .as_deref()
                .into_iter()
                .flat_map(|key| module.functions_named(key)),
        )
        .filter(|(_, function)| {
            let Some(stored) = module.get_string(function.name) else {
                return false;
            };
            let origin = function
                .origin_module
                .and_then(|id| module.get_string(id))
                .unwrap_or(&module.name);
            stored == method
                || verum_common::qualified_name::is_qualified_module_name(origin, stored, method)
        })
        .filter(|(_, function)| {
            function.has_source_body
                && function.bytecode_length > 0
                && function.params.len() == usize::from(argument_count) + 1
        });
    let (fid, function) = candidates.next()?;
    if candidates.any(|(other, _)| other != fid) {
        return None;
    }
    (module.get_string(function.params.first()?.name) == Some("self")).then_some(fid)
}

#[cfg(test)]
#[path = "../../../tests/interpreter/witnessed_source.rs"]
mod witnessed_source;

#[cfg(test)]
#[path = "../../../tests/interpreter/instance_cache.rs"]
mod instance_cache;

impl BoundCache {
    pub(in crate::interpreter) fn preview_instance<'m>(
        &self,
        module: &'m Arc<VbcModule>,
        selector: StringId,
    ) -> Maybe<(FunctionId, &'m FunctionDescriptor)> {
        if self.owner.as_ptr() != Arc::as_ptr(module) {
            return None;
        }
        let target = Instance::lookup::<true>(self.instances.as_slice(), selector, 0)?.target?;
        Some((target, module.get_function(target)?))
    }
}
