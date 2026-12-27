//! Interpreter admission owns the image and its derived facts together.
//! A plain module can still be supplied by the compiler. Only the strict
//! decoder and the validated interpreter constructor can attach context ids.

use super::{Interpreter, InterpreterConfig, InterpreterResult};
use crate::{
    deserialize::decode_interpreter_image,
    error::VbcResult,
    module::{ContextIds, VbcModule},
    validate::{ValidationOptions, validate_decoded_module},
};
use std::sync::Arc;

/// An invocation's immutable VBC image. Context operands collected by the
/// validator never authorize execution of a different or edited module.
pub struct InterpreterImage {
    module: Arc<VbcModule>,
    contexts: ContextIds,
    dispatch: Dispatch,
    /// Only original bytecode accepted by the strict decoder, excluding synthetic wrappers.
    verified_functions: usize,
}

enum Dispatch {
    Assembled,
    Decoded,
    Ready,
}

impl From<Arc<VbcModule>> for InterpreterImage {
    fn from(module: Arc<VbcModule>) -> Self {
        Self {
            module,
            contexts: ContextIds::default(),
            verified_functions: 0,
            dispatch: Dispatch::Assembled,
        }
    }
}

impl InterpreterImage {
    /// Verify both hashes, declarations and every instruction, including
    /// unused functions. Do not retain any metadata on failure.
    pub fn decode(data: &[u8]) -> VbcResult<Self> {
        let mut contexts = ContextIds::default();
        let module = validate_decoded_module(
            decode_interpreter_image(data)?,
            &ValidationOptions::strict(),
            Some(&mut contexts),
        )?;
        Ok(Self {
            verified_functions: module.functions.len(),
            module: Arc::new(module),
            contexts,
            dispatch: Dispatch::Decoded,
        })
    }

    /// Admit an interpreter cache entry. A valid general-purpose module
    /// cannot substitute for the schema selected by the disk cache key.
    pub fn decode_cache(data: &[u8]) -> VbcResult<Self> {
        let magic = data.first_chunk::<4>().ok_or_else(|| crate::VbcError::eof(0, 4))?;
        if *magic != crate::source_signature_codec::CACHE_MAGIC {
            return Err(crate::VbcError::InvalidMagic(*magic));
        }
        Self::decode(data)
    }

    pub(super) fn validated(module: Arc<VbcModule>, contexts: ContextIds) -> Self {
        Self {
            module,
            contexts,
            verified_functions: 0,
            dispatch: Dispatch::Assembled,
        }
    }

    /// Access the exact module owned by this invocation.
    pub fn module(&self) -> &Arc<VbcModule> {
        &self.module
    }

    /// Install the invocation path before any relative FFI resolution.
    pub fn set_source_dir(&mut self, origin: &str) {
        if self.module.source_dir.as_deref() != Some(origin) {
            Arc::make_mut(&mut self.module).source_dir = Some(origin.to_owned());
        }
    }

    /// Rebuild dispatch after cache admission. Synthesized functions are
    /// appended. Project their structured operands in the same numbering
    /// domain before assigning any slots.
    pub fn prepare_dispatch(&mut self) {
        if matches!(self.dispatch, Dispatch::Ready) {
            return;
        }
        let module = Arc::make_mut(&mut self.module);
        let start = module.functions.len();
        if matches!(self.dispatch, Dispatch::Decoded) {
            module.synthesize_import_wrappers(None);
        } else {
            module.synthesize_intrinsic_band_wrappers();
        }
        module.resolve_protocol_dispatch();
        self.dispatch = Dispatch::Ready;
        if !self.contexts.is_empty() {
            for wrapper in &module.functions[start..] {
                let Some(ops) = wrapper.instructions.as_deref() else {
                    // A future bytecode-only wrapper needs the ordinary lazy scan.
                    self.contexts = ContextIds::default();
                    break;
                };
                self.contexts.append(ops);
            }
        }
    }

    /// Install the checked projection only for programs that use contexts.
    pub fn instantiate(self, config: InterpreterConfig) -> InterpreterResult<Interpreter> {
        let mut vm = Interpreter::try_new_with_config(self.module, config)?;
        if !self.contexts.is_empty() {
            vm.state.install_context_slots(self.contexts.slots());
        }
        if self.verified_functions != 0 {
            vm.state.transient.admit(&vm.state.module, self.verified_functions);
        }
        Ok(vm)
    }
}
