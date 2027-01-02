//! Interpreter admission owns the image and its derived facts together.
//! An assembled module carries no optimization authority. Fresh and persisted
//! programs both need a single checked execution view before acquiring it.

use super::{Interpreter, InterpreterConfig, InterpreterResult};
use crate::{
    deserialize::decode_interpreter_image,
    error::{VbcError, VbcResult},
    module::{ContextIds, VbcModule},
    validate::{ValidationOptions, validate_decoded_module, validate_for_interpreter},
};
use std::sync::Arc;

/// An invocation's immutable VBC image. Context operands collected by the
/// validator never authorize execution of a different or edited module.
pub struct InterpreterImage {
    module: Arc<VbcModule>,
    contexts: ContextIds,
    dispatch: Dispatch,
    /// The checked prefix, excluding wrappers appended after admission.
    verified_functions: usize,
}

/// Only an admitted image can transfer its original prefix. Dispatch may
/// append wrappers and copy the Arc, but never edits the checked bodies.
pub(crate) struct AdmittedBodies<'a> {
    module: &'a Arc<VbcModule>,
    count: usize,
}

impl<'a> AdmittedBodies<'a> {
    pub(crate) fn into_parts(self) -> (&'a Arc<VbcModule>, usize) {
        (self.module, self.count)
    }
}

enum Dispatch {
    Assembled,
    Checked,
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
        Ok(Self::checked(Arc::new(module), contexts))
    }

    /// Admit a freshly linked execution assembly. The compiler normally
    /// transfers its sole Arc here. No serialization, hashing, deep copy or
    /// mutable invocation state is needed for this in-process handoff.
    pub fn from_linked(mut module: Arc<VbcModule>) -> VbcResult<Self> {
        if !module.header.is_version_compatible() {
            return Err(VbcError::UnsupportedVersion {
                major: module.header.version_major,
                minor: module.header.version_minor,
                supported_major: crate::format::VERSION_MAJOR,
                supported_minor: crate::format::VERSION_MINOR,
            });
        }
        let mut contexts = ContextIds::default();
        module.prepare_decoded_ids();
        crate::declaration_bindings_codec::validate_module(&module)
            .map_err(|message| VbcError::Deserialization(message.into_string()))?;
        validate_for_interpreter(&module, &mut contexts)?;
        let program = Arc::make_mut(&mut module);
        discard_matching_views(program)?;
        program.strip_compile_only_metadata();
        // Validate active calls *before* rebuilding derived bindings. Even an
        // unused import may otherwise keep a stale slot and skip its wrapper.
        program.bind_external_bands(|_, _, _| {});
        Ok(Self::checked(module, contexts))
    }

    fn checked(module: Arc<VbcModule>, contexts: ContextIds) -> Self {
        Self {
            verified_functions: module.functions.len(),
            module,
            contexts,
            dispatch: Dispatch::Checked,
        }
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

    /// Rebuild dispatch after admission. Synthesized functions are
    /// appended. Project their structured operands in the same numbering
    /// domain before assigning any slots.
    pub fn prepare_dispatch(&mut self) {
        if matches!(self.dispatch, Dispatch::Ready) {
            return;
        }
        let module = Arc::make_mut(&mut self.module);
        let start = module.functions.len();
        if matches!(self.dispatch, Dispatch::Checked) {
            module.synthesize_import_wrappers(None);
        } else {
            module.synthesize_intrinsic_band_wrappers();
        }
        module.resolve_protocol_dispatch();
        self.dispatch = Dispatch::Ready;
        if !self.contexts.is_empty() {
            for wrapper in &module.functions.as_slice()[start..] {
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
            if vm.state.config.jit_policy == crate::jit::JitPolicy::AllowNative
                && !vm.state.module.typed_facts.is_empty()
            {
                vm.state.baseline_jit = Some(Box::new(crate::jit::JitCache::from_image(
                    AdmittedBodies {
                        module: &vm.state.module,
                        count: self.verified_functions,
                    },
                )));
            }
        }
        Ok(vm)
    }
}

// The compiler stores instruction-relative branches. The interpreter uses
// byte-relative ones. Consume the redundant view in place, using the same
// relocation as code generation. Bitwise comparison also distinguishes signed
// zeroes and accepts matching NaN payloads. Reuse one buffer across functions.
fn discard_matching_views(module: &mut VbcModule) -> VbcResult<()> {
    let mut layout = crate::bytecode::RelocationLayout::default();
    let mut scratch = Default::default();
    for function in &mut module.functions {
        let Some(ops) = function.instructions.take() else { continue };
        let start = function.bytecode_offset as usize;
        let mismatch = || VbcError::InvalidInstructionEncoding {
            offset: start,
            reason: format!("fn#{} structured body differs from executable bytecode", function.id.0),
        };
        let wire = module.bytecode.as_slice().get(start..)
            .and_then(|tail| tail.get(..function.bytecode_length as usize))
            .ok_or_else(mismatch)?;
        if ops.len() > wire.len() || !layout.append(&ops, &mut scratch) {
            return Err(mismatch());
        }
        if scratch.as_slice() != wire {
            return Err(mismatch());
        }
        scratch.clear();
    }
    Ok(())
}
