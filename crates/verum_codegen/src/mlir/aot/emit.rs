//! Verify and emit a translated LLVM module without starting a JIT.
use super::{AotConfig, CompilationResult, OutputFormat};
use crate::llvm::target_settings::TargetSettings;
use crate::mlir::{
    MlirContext,
    error::{MlirError, Result},
};
use std::{
    io::{self, Write},
    mem::ManuallyDrop,
    path::Path,
};
use verum_llvm::{
    OptimizationLevel,
    module::Module as LlvmModule,
    passes::PassBuilderOptions,
    targets::{FileType, RelocMode, TargetMachine, TargetTriple},
};
use verum_mlir::{
    ir::{Module, operation::OperationLike},
    translation::{LlvmContextRef, LlvmModule as Translation},
};

fn translate<'ctx>(module: &Module<'_>, ctx: &'ctx LlvmContextRef) -> Result<LlvmModule<'ctx>> {
    if !module.as_operation().verify() {
        return Err(MlirError::verification(
            "MLIR verification failed before translation",
        ));
    }
    let translation = Translation::from_mlir(module, ctx).ok_or_else(|| {
        MlirError::aot(
            "cannot translate MLIR to LLVM IR. Lower unsupported dialects before emission",
        )
    })?;
    // SAFETY: mlirTranslateModuleToLLVMIR transfers a unique, non-null LLVM
    // module. The two bindings use the same pinned SDK and name the opaque
    // C pointer differently. Move disposal to the LLVM wrapper exactly once
    // and tie its lifetime to the originating LLVM context.
    Ok(unsafe { LlvmModule::new(ManuallyDrop::new(translation).as_raw().cast()) })
}

fn machine(
    module: &LlvmModule<'_>,
    config: &AotConfig,
    level: OptimizationLevel,
) -> Result<TargetMachine> {
    let declared = module.get_triple();
    let declared = declared
        .as_str()
        .to_str()
        .map_err(|_| MlirError::aot("invalid module target triple"))?;
    let triple = config
        .target_triple
        .as_deref()
        .or_else(|| (!declared.is_empty()).then_some(declared));
    if triple.is_some_and(|value| value.trim().is_empty()) {
        return Err(MlirError::aot("empty target triple"));
    }
    let cpu = if config.cpu.as_str() == "generic" {
        ""
    } else {
        config.cpu.as_str()
    };
    let features = (!config.features.is_empty()).then_some(config.features.as_str());
    let settings = TargetSettings::resolve(triple, Some(cpu), features)
        .map_err(|error| MlirError::aot(error.to_string()))?;
    let relocation = if config.enable_pic {
        RelocMode::PIC
    } else {
        RelocMode::Static
    };
    let machine = settings
        .machine_with_options(level, relocation)
        .map_err(|error| MlirError::aot(error.to_string()))?;
    let selected = TargetTriple::create(&settings.triple);
    if !declared.is_empty()
        && TargetMachine::normalize_triple(&TargetTriple::create(declared))
            != TargetMachine::normalize_triple(&selected)
    {
        return Err(MlirError::aot(format!(
            "module target {declared} conflicts with requested target {}",
            settings.triple
        )));
    }
    let layout = machine.get_target_data().get_data_layout();
    {
        let existing = module.get_data_layout();
        if !existing.as_str().to_bytes().is_empty() && existing.as_str() != layout.as_str() {
            return Err(MlirError::aot(format!(
                "module data layout conflicts with target {}",
                settings.triple
            )));
        }
    }
    module.set_triple(&selected);
    module.set_data_layout(&layout);
    Ok(machine)
}

fn publish(output: &Path, bytes: &[u8]) -> io::Result<()> {
    if bytes.is_empty() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "empty LLVM output",
        ));
    }
    match output.symlink_metadata() {
        Ok(info) if !info.is_file() => {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "output is not a regular file",
            ));
        }
        Err(error) if error.kind() != io::ErrorKind::NotFound => return Err(error),
        _ => {}
    }
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let mut pending = tempfile::NamedTempFile::new_in(parent)?;
    pending.write_all(bytes)?;
    pending.as_file().sync_data()?;
    pending.persist(output).map_err(|e| e.error)?;
    Ok(())
}

pub(super) fn compile(
    owner: &MlirContext,
    config: &AotConfig,
    module: &Module<'_>,
    output: &Path,
    format: OutputFormat,
) -> Result<CompilationResult> {
    if module.context() != *owner.context() {
        return Err(MlirError::aot("MLIR module belongs to another context"));
    }
    if config.enable_lto {
        return Err(MlirError::aot(
            "LTO requires a link step. Emit LLVM bitcode and run LTO at link time",
        ));
    }
    if config.debug_info {
        return Err(MlirError::aot(
            "cannot synthesize debug metadata after lowering. Supply it in the input module",
        ));
    }
    let (level, pipeline) = match config.optimization_level {
        0 => (OptimizationLevel::None, None),
        1 => (OptimizationLevel::Less, Some("default<O1>")),
        2 => (OptimizationLevel::Default, Some("default<O2>")),
        3 => (OptimizationLevel::Aggressive, Some("default<O3>")),
        n => {
            return Err(MlirError::aot(format!(
                "invalid optimization level {n}. Expected 0..=3"
            )));
        }
    };
    let context = LlvmContextRef::new();
    let translated = translate(module, &context)?;
    let machine = machine(&translated, config, level)?;
    translated.verify().map_err(|error| {
        MlirError::verification(format!(
            "invalid LLVM IR after MLIR translation for {}: {error}",
            translated.get_triple()
        ))
    })?;
    if let Some(pipeline) = pipeline {
        translated
            .run_passes(pipeline, &machine, PassBuilderOptions::create())
            .map_err(|error| {
                MlirError::aot(format!(
                    "LLVM pipeline {pipeline} failed for {} while preparing {format:?}: {error}. Inspect the input IR with optimization_level=0",
                    translated.get_triple()
                ))
            })?;
        translated.verify().map_err(|error| {
            MlirError::verification(format!(
                "invalid LLVM IR after {pipeline} for {}: {error}. Compare with the IR emitted at optimization_level=0",
                translated.get_triple()
            ))
        })?;
    }
    let write = |bytes: &[u8]| {
        publish(output, bytes).map_err(|err| {
            MlirError::aot(format!(
                "cannot write {format:?} to {}: {err}",
                output.display()
            ))
        })
    };
    match format {
        OutputFormat::LlvmIr => write(translated.print_to_string().to_bytes())?,
        OutputFormat::LlvmBitcode => write(translated.write_bitcode_to_memory().as_slice())?,
        OutputFormat::Object | OutputFormat::Assembly => {
            let file_type = if format == OutputFormat::Object {
                FileType::Object
            } else {
                FileType::Assembly
            };
            let buffer = machine
                .write_to_memory_buffer(&translated, file_type)
                .map_err(|error| MlirError::aot(format!("cannot emit {format:?}: {error}")))?;
            write(buffer.as_slice())?;
        }
    }
    if config.verbose {
        tracing::info!(?format, path = %output.display(), "Wrote verified LLVM artifact");
    }
    Ok(CompilationResult {
        output_path: output.to_path_buf(),
        format,
        success: true,
    })
}
