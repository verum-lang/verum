//! A direct Call chooses its implementation before any argument is read.
//! Every probe here uses the resolver that actually executes the operation.
//! A value-dependent decline is local to one invocation, never a body proof.

use crate::interpreter::env_flags::{self, Flag};
use crate::module::{FunctionDescriptor, FunctionId, VbcModule};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Route {
    Body,
    Wrapper,
    Runtime,
}

impl Route {
    pub(super) fn select(module: &VbcModule, f: &FunctionDescriptor, count: u8) -> Self {
        if f.bytecode_length != 0
            && f.params.len() == usize::from(count)
            && (crate::record_call::source_record(module, f).is_some()
                || crate::record_call::source_cursor(module, f).is_some()
                || crate::record_call::source_text(module, f))
        {
            return Self::Body;
        }
        let Some(name) = module.get_string(f.name).filter(|s| !s.is_empty()) else {
            // Missing names cannot certify a target. Preserve the ordinary
            // interpreter's fallthrough and its intrinsic diagnostics.
            return Self::Runtime;
        };
        // This diagnostic observes declined calls too, after source precedence.
        if env_flags::is_set(Flag::TraceProcess)
            || super::char_runtime::accepts_call(name, count)
            || super::shell_runtime::accepts_call(name, count)
            || super::file_runtime::resolve_call(module, f.id, name, count).is_some()
            || super::path_ops_runtime::accepts_call(name, count)
            || (super::text_static_runtime::accepts_call(name, count)
                && !f.source_mutates(module, crate::types::TypeId::TEXT))
            || super::env_runtime::accepts_call(name, count)
            || super::stdio_runtime::accepts_call(name, count)
            || super::process_runtime::accepts_call(name, count)
            || super::net_runtime::accepts_call(name, count)
            || super::runtime_bridge::accepts_call(name, count)
            || super::async_runtime::accepts_call(name, count)
            || legacy_backtrace(module, name, count)
            || super::panic_runtime::raises_panic(module, f, count)
            || super::panic_runtime::catches_unwind(module, f, count)
        {
            Self::Runtime
        } else if super::wrapper_runtime::wrapper_name_matches(name) {
            Self::Wrapper
        } else {
            Self::Body
        }
    }
}

pub(super) fn legacy_backtrace(module: &VbcModule, name: &str, count: u8) -> bool {
    module.header.version_minor < crate::format::BACKTRACE_FRAMES_VERSION
        && count == 0
        && name == super::backtrace_runtime::CAPTURE
}

/// An ordinary call has a complete, positional input window. The frame and
/// the native verifier both require this even for an unmarked declaration.
pub(super) fn ordinary_signature(f: &FunctionDescriptor, count: u8) -> bool {
    f.bytecode_length != 0
        && f.params.len() == usize::from(count)
        && f.register_count >= u16::from(count)
        && (f.intrinsic_name.is_none() || (f.has_source_body && !f.is_const))
        && f.type_params.is_empty()
        && f.contexts.is_empty()
        && f.closure_capture_count.is_none()
        && !f.is_generator
        && !f.is_generic
        && f.invocation_type_params == 0
}

/// The verifier checks each Call's actual arity against the callee fact and
/// that fact against the descriptor. No native edge can bypass tracing.
pub(crate) fn permits_native_body(module: &VbcModule, f: &FunctionDescriptor) -> bool {
    let Ok(count) = u8::try_from(f.params.len()) else {
        return false;
    };
    !env_flags::is_set(Flag::TraceCalls)
        && !env_flags::is_set(Flag::TraceProcess)
        && module
            .get_function(f.id)
            .is_some_and(|d| std::ptr::eq(d, f))
        && ordinary_signature(f, count)
        && Route::select(module, f, count) == Route::Body
}

/// Resolve only a fixed positional body. Neither a remapped symbolic
/// name nor an intrinsic's fallback source certifies a direct call.
pub(crate) fn positional_target(module: &VbcModule, raw: u32, count: u8) -> Option<FunctionId> {
    let target = module.resolved_function_id(raw);
    if target.0 != raw
        || crate::stub_ranges::is_stub_id(raw)
        || crate::stub_ranges::is_xmod_name_reference(raw)
        || crate::stub_ranges::is_remap_poison(raw)
    {
        return None;
    }
    let f = module.get_function(target)?;
    (f.id == target
        && f.params.len() == usize::from(count)
        && !f.requires_intrinsic_implementation()
        && permits_native_body(module, f))
    .then_some(target)
}

#[cfg(test)]
#[path = "../../../../tests/interpreter/call_routes.rs"]
mod tests;
