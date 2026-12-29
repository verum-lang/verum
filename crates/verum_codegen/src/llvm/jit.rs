//! Load a verified VBC lowering into MCJIT with explicit callable roots.
//!
//! MCJIT relocates the complete object. On an unresolved dependency the
//! requested entry address can be nonzero even though calls in it are not
//! relocated. Retain the dependency graph of the requested definitions with
//! LLVM's own GlobalDCE, then resolve the remaining imports before execution.

use super::{
    error::{LlvmLoweringError as Error, Result},
    target_settings::TargetSettings,
};
use verum_common::List;
use verum_llvm::{
    AddressSpace, OptimizationLevel,
    attributes::{Attribute, AttributeLoc},
    execution_engine::ExecutionEngine,
    module::{Linkage, Module},
    passes::PassBuilderOptions,
    support::{load_visible_symbols, search_for_address_of_symbol},
    targets::TargetMachine,
    types::FunctionType,
    values::{BasicValue, GlobalValue},
};

fn verify(module: &Module<'_>) -> Result<()> {
    module
        .verify()
        .map_err(|e| Error::VerificationFailed(e.to_string().into()))
}

fn require_entry(module: &Module<'_>, name: &str, signature: FunctionType<'_>) -> Result<()> {
    if name.is_empty()
        || name.as_bytes().contains(&0)
        || matches!(name, "_start" | "mainCRTStartup")
    {
        return Err(Error::unsupported(
            "JIT requires a callable entry, not a process start address",
        ));
    }
    let f = module
        .get_function(name)
        .ok_or_else(|| Error::MissingFunction(name.into()))?;
    if super::native_call::requires_closed_callers(f) {
        return Err(Error::type_lowering(format!(
            "JIT entry {name} requires a closed set of native callers"
        )));
    }
    let unsupported = ["naked", "noreturn"].iter().any(|attr| {
        let kind = Attribute::get_named_enum_kind_id(attr);
        (kind != 0 && f.get_enum_attribute(AttributeLoc::Function, kind).is_some())
            || f.get_string_attribute(AttributeLoc::Function, attr)
                .is_some()
    });
    if f.count_basic_blocks() == 0
        || f.get_linkage() == Linkage::AvailableExternally
        || f.get_call_conventions() != 0
        || f.get_type() != signature
        || signature.is_var_arg()
        || unsupported
        || f.count_attributes(AttributeLoc::Return) != 0
        || (0..f.count_params()).any(|i| f.count_attributes(AttributeLoc::Param(i)) != 0)
    {
        return Err(Error::type_lowering(format!(
            "missing definition or incompatible JIT ABI for {name}"
        )));
    }
    Ok(())
}

fn resolve_import(
    image: &Module<'_>,
    entries: &[(&str, FunctionType<'_>)],
    value: GlobalValue<'_>,
) -> Result<Option<usize>> {
    if value.as_pointer_value().get_first_use().is_none() {
        return Ok(None);
    }
    let name = value
        .get_name()
        .to_str()
        .map_err(|_| Error::unsupported("invalid JIT import name"))?;
    let unavailable = |reason: &str| {
        let roots: List<_> = entries.iter().map(|(root, _)| *root).collect();
        Error::unsupported(format!(
            "{reason} {name} in module {} before materialization (requested entries {roots:?})",
            image.get_name().to_string_lossy()
        ))
    };
    // A lost runtime provider cannot be supplied by an unrelated function
    // with the same spelling in the host compiler.
    if name.starts_with("verum_") || name.starts_with("__verum_") {
        return Err(unavailable("missing native JIT runtime definition"));
    }
    search_for_address_of_symbol(name)
        .map(Some)
        .ok_or_else(|| unavailable("unresolved JIT import"))
}

/// Link the native definitions called by these fixed-signature C ABI entries.
/// The engine owns the consumed module. No replacement bodies are synthesized.
pub fn prepare<'ctx>(
    image: Module<'ctx>,
    entries: &[(&str, FunctionType<'ctx>)],
) -> Result<ExecutionEngine<'ctx>> {
    if entries.is_empty() {
        return Err(Error::unsupported("a native JIT image requires an entry"));
    }
    verify(&image)?;
    let host = TargetMachine::get_default_triple();
    if TargetMachine::normalize_triple(&image.get_triple())
        != TargetMachine::normalize_triple(&host)
    {
        return Err(Error::unsupported(format!(
            "JIT target {} does not match host {host}",
            image.get_triple()
        )));
    }
    let machine = TargetSettings::resolve(None, None, None)?.machine()?;
    let layout = machine.get_target_data().get_data_layout();
    let existing = image.get_data_layout();
    if !existing.as_str().to_bytes().is_empty() && existing != layout {
        return Err(Error::unsupported(
            "JIT data layout does not match the host",
        ));
    }
    image.set_data_layout(&layout);
    for &(name, signature) in entries {
        require_entry(&image, name, signature)?;
    }
    // Keep the real VBC-generated functions and every reference in their
    // transitive closure, including globals, callbacks, allocators and cleanup.
    for f in image.get_functions() {
        if f.count_basic_blocks() == 0 || f.get_linkage() == Linkage::AvailableExternally {
            continue;
        }
        if entries
            .iter()
            .any(|(name, _)| name.as_bytes() == f.get_name().to_bytes())
        {
            f.set_linkage(Linkage::External);
        } else if f.get_linkage() != Linkage::Private
            // The machine backend can introduce these references after GlobalDCE.
            && !matches!(f.get_name().to_bytes(), b"memset" | b"memcpy" | b"memmove")
        {
            f.set_linkage(Linkage::Internal);
        }
    }
    verify(&image)?;
    image
        .run_passes("globaldce", &machine, PassBuilderOptions::create())
        .map_err(|error| Error::internal(error.to_string()))?;
    verify(&image)?;
    for &(name, signature) in entries {
        require_entry(&image, name, signature)?;
    }
    load_visible_symbols();
    let mut imports = List::new();
    for function in image.get_functions() {
        if function.get_intrinsic_id() == 0
            && (function.count_basic_blocks() == 0
                || function.get_linkage() == Linkage::AvailableExternally)
            && let Some(address) = resolve_import(&image, entries, function.as_global_value())?
        {
            imports.push((function.as_global_value(), address));
        }
    }
    for global in image.get_globals() {
        if global.is_thread_local() && global.as_pointer_value().get_first_use().is_some() {
            return Err(Error::unsupported(format!(
                "MCJIT cannot relocate thread-local global {}",
                global.get_name().to_string_lossy()
            )));
        }
        if (global.is_declaration() || global.get_linkage() == Linkage::AvailableExternally)
            && let Some(address) = resolve_import(&image, entries, global)?
        {
            imports.push((global, address));
        }
    }
    let engine = image
        .create_jit_execution_engine(OptimizationLevel::Default)
        .map_err(|error| Error::unsupported(error.to_string()))?;
    for (value, address) in imports {
        engine.add_global_mapping(&value, address);
    }
    for &(name, _) in entries {
        engine.get_function_address(name).map_err(|error| {
            Error::unsupported(format!("JIT could not finalize {name}: {error}"))
        })?;
    }
    Ok(engine)
}

/// Invoke the process-independent C main wrapper generated by platform_ir.
/// The VBC JIT pipeline supplies no user arguments or process environment.
///
/// # Safety
///
/// The caller must supply a trusted lowered Verum program suitable for
/// in-process execution. Native code and its imports must obey their declared
/// ABIs and must not retain pointers, threads or callbacks beyond main.
pub unsafe fn run_main(image: Module<'_>, path: &str) -> Result<i32> {
    let ctx = image.get_context();
    let int = ctx.i32_type();
    let ptr = ctx.ptr_type(AddressSpace::default());
    let signature = int.fn_type(&[int.into(), ptr.into()], false);
    let mut program = std::ffi::CString::new(path)
        .map_err(|_| Error::unsupported("NUL in JIT program name"))?
        .into_bytes_with_nul();
    // verum_store_args derives envp from the slot after argv's terminator.
    let mut argv = [
        program.as_mut_ptr(),
        std::ptr::null_mut(),
        std::ptr::null_mut(),
    ];
    let engine = prepare(image, &[("main", signature)])?;
    // SAFETY: prepare verified this exact defined C ABI and finalized all
    // relocations. The engine, argv, argv[0] and empty envp outlive the call.
    unsafe {
        let entry = engine
            .get_function::<unsafe extern "C" fn(i32, *mut *mut u8) -> i32>("main")
            .map_err(|error| Error::unsupported(format!("missing JIT main: {error}")))?;
        Ok(entry.call(1, argv.as_mut_ptr()))
    }
}
