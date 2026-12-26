//! Exact declaration lookup for the original CallM selector. This does not
//! select a runtime carrier or authorize a borrow. A miss (including ambiguous
//! overloads) only disables the declared-body route, never other dispatch.
use super::{Arc, BoundCache, FunctionId, Maybe, SLOTS, StringId, VbcModule};
use crate::module::FunctionDescriptor;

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
        let index = Instance::slot(selector, arity);
        let target = if self.owner.as_ptr() == Arc::as_ptr(module)
            && let Some(Some(hit)) = self.instances.get(index)
            && hit.selector == selector
            && hit.arity == arity
        {
            hit.target
        } else {
            let target = find_instance(module, selector, arity);
            self.prepare(module);
            if self.instances.is_empty() {
                self.instances.resize(SLOTS, None);
            }
            self.instances[index] = Some(Instance {
                selector,
                arity,
                target,
            });
            target
        }?;
        Some((target, module.get_function(target)?))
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
