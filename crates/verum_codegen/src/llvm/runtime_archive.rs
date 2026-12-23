//! Pre-compiled modular AOT runtime object cache (T5583 / M3B-2).
//!
//! Instead of re-emitting and optimizing ~43,000 LOC of LLVM runtime IR
//! (`runtime.rs`, `platform_ir.rs`, `tensor_ir.rs`, `metal_ir.rs`) inside every
//! user AOT compilation, this module builds and caches three cleanly isolated
//! runtime object files plus a tiny declaration-only bitcode header (`decls.bc`):
//!
//! - `rt_core.o`: core runtime, allocator, text/list/map helpers, I/O, sync,
//!   threading, channels, generators, pool, and platform syscalls.
//! - `rt_tensor.o`: tensor runtime (`TensorIR`) — linked only when user code
//!   references a `verum_tensor_*` symbol.
//! - `rt_metal.o`: Metal GPU runtime (`MetalIR`) — linked only when user code
//!   references a `verum_metal_*` symbol (zero Objective-C/Metal linkage on
//!   ordinary programs).
//! - `decls.bc`: declaration-only LLVM bitcode (~15 KB, parsed in ~1-2 ms)
//!   carrying exact `FunctionType` and `external global` declarations derived
//!   directly from the emitted runtime modules — zero hand-maintained signature
//!   tables and zero signature drift.
//!
//! Interposable overrides (`__verum_runtime_async_worker_threads`,
//! `__verum_runtime_task_stack_size`, `verum_tls_slot_address`, plus Linux
//! freestanding `memset`/`memcpy`/`memmove`) use `Linkage::WeakAny` in
//! `rt_core.o` so LLVM optimization passes never fold or inline them and the
//! user object can supply strong per-build definitions cleanly at link time.

use std::path::{Path, PathBuf};

use verum_llvm::attributes::AttributeLoc;
use verum_llvm::context::Context;
use verum_llvm::memory_buffer::MemoryBuffer;
use verum_llvm::module::{Linkage, Module};
use verum_llvm::passes::PassBuilderOptions;
use verum_llvm::targets::{
    CodeModel, FileType, InitializationConfig, RelocMode, Target, TargetMachine, TargetTriple,
};
use verum_llvm::types::BasicType;
use verum_llvm::{AddressSpace, OptimizationLevel};

use super::error::{LlvmLoweringError, Result};
use super::metal_ir::MetalIR;
use super::platform_ir::PlatformIR;
use super::retained_counter::RetainedCounters;
use super::runtime::RuntimeLowering;
use super::target_triple::target_is_linux;
use super::tensor_ir::TensorIR;
use super::vbc_lowering::{PanicStrategy, declare_posix_functions_on, sweep_module_orphan_blocks_on};

/// Bump whenever the cached runtime artifact layout or export contract changes.
const RUNTIME_ARCHIVE_FORMAT_VERSION: u32 = 8;

/// Paths to a validated set of pre-compiled modular runtime artifacts.
#[derive(Debug, Clone)]
pub struct PrebuiltRuntimeArtifacts {
    /// Directory owning the cached artifacts.
    pub dir: PathBuf,
    /// Declaration-only bitcode module (~15 KB) linked into user lowering.
    pub decls_bc: PathBuf,
    /// Core + text + collections + I/O + async runtime object.
    pub core_obj: PathBuf,
    /// Isolated tensor runtime object (linked only when `needs_tensor`).
    pub tensor_obj: PathBuf,
    /// Isolated Metal GPU runtime object (linked only when `needs_metal`).
    pub metal_obj: PathBuf,
}

/// Inputs that uniquely determine the compiled runtime objects and decls.
pub struct RuntimeArtifactSpec<'a> {
    /// Base cache directory (e.g. `<target_dir>/runtime-cache`).
    pub cache_dir: &'a Path,
    /// Content-based compiler executable identity digest.
    pub compiler_id: &'a str,
    /// LLVM target triple.
    pub target_triple: &'a str,
    /// LLVM target CPU string.
    pub target_cpu: &'a str,
    /// LLVM target feature string.
    pub target_features: &'a str,
    /// Optimization level (0-3).
    pub opt_level: u8,
    /// Panic strategy (`Unwind` or `Abort`).
    pub panic_strategy: PanicStrategy,
}

impl RuntimeArtifactSpec<'_> {
    /// Deterministic cache key hex string for this runtime artifact tuple.
    pub fn cache_key(&self) -> String {
        let mut hasher = blake3::Hasher::new();
        hasher.update(b"verum-prebuilt-runtime-v");
        hasher.update(&RUNTIME_ARCHIVE_FORMAT_VERSION.to_le_bytes());
        hasher.update(b"\0compiler=");
        hasher.update(self.compiler_id.as_bytes());
        hasher.update(b"\0triple=");
        hasher.update(self.target_triple.as_bytes());
        hasher.update(b"\0cpu=");
        hasher.update(self.target_cpu.as_bytes());
        hasher.update(b"\0features=");
        hasher.update(self.target_features.as_bytes());
        hasher.update(b"\0opt=");
        hasher.update(&[self.opt_level]);
        hasher.update(b"\0panic=");
        hasher.update(self.panic_strategy.as_str().as_bytes());
        let hex = hasher.finalize().to_hex();
        hex[..32].to_string()
    }
}

/// Return cached prebuilt modular runtime artifacts for `spec`, building all
/// three members (`rt_core.o`, `rt_tensor.o`, `rt_metal.o`) in parallel on a
/// cache miss and publishing atomically via a final `ready.marker` rename.
pub fn ensure_prebuilt_runtime(spec: &RuntimeArtifactSpec<'_>) -> Result<PrebuiltRuntimeArtifacts> {
    let key = spec.cache_key();
    let dir = spec.cache_dir.join(format!("rt-{key}"));
    let decls_bc = dir.join("decls.bc");
    let core_obj = dir.join("rt_core.o");
    let tensor_obj = dir.join("rt_tensor.o");
    let metal_obj = dir.join("rt_metal.o");
    let marker = dir.join("ready.marker");

    if marker.is_file()
        && decls_bc.is_file()
        && core_obj.is_file()
        && tensor_obj.is_file()
        && metal_obj.is_file()
    {
        return Ok(PrebuiltRuntimeArtifacts {
            dir,
            decls_bc,
            core_obj,
            tensor_obj,
            metal_obj,
        });
    }

    std::fs::create_dir_all(&dir).map_err(|e| {
        LlvmLoweringError::internal(format!(
            "create runtime cache directory {}: {e}",
            dir.display()
        ))
    })?;

    static LLVM_INIT: std::sync::Once = std::sync::Once::new();
    LLVM_INIT.call_once(|| Target::initialize_all(&InitializationConfig::default()));

    let pid = std::process::id();
    let tmp_core = dir.join(format!("rt_core.o.tmp.{pid}"));
    let tmp_tensor = dir.join(format!("rt_tensor.o.tmp.{pid}"));
    let tmp_metal = dir.join(format!("rt_metal.o.tmp.{pid}"));
    let tmp_decls = dir.join(format!("decls.bc.tmp.{pid}"));
    let tmp_marker = dir.join(format!("ready.marker.tmp.{pid}"));

    let (core_decls, tensor_decls, metal_decls) = std::thread::scope(|scope| {
        let h_core = scope.spawn(|| build_core_member(spec, &tmp_core));
        let h_tensor = scope.spawn(|| build_tensor_member(spec, &tmp_tensor));
        let h_metal = scope.spawn(|| build_metal_member(spec, &tmp_metal));
        let core_res = h_core
            .join()
            .map_err(|_| LlvmLoweringError::internal("rt_core builder thread panicked"))??;
        let tensor_res = h_tensor
            .join()
            .map_err(|_| LlvmLoweringError::internal("rt_tensor builder thread panicked"))??;
        let metal_res = h_metal
            .join()
            .map_err(|_| LlvmLoweringError::internal("rt_metal builder thread panicked"))??;
        Ok::<_, LlvmLoweringError>((core_res, tensor_res, metal_res))
    })?;

    merge_decls_bitcode(spec, &[&core_decls, &tensor_decls, &metal_decls], &tmp_decls)?;

    // Publish all artifacts atomically (marker renamed LAST).
    std::fs::rename(&tmp_core, &core_obj).map_err(|e| {
        LlvmLoweringError::internal(format!("publish {}: {e}", core_obj.display()))
    })?;
    std::fs::rename(&tmp_tensor, &tensor_obj).map_err(|e| {
        LlvmLoweringError::internal(format!("publish {}: {e}", tensor_obj.display()))
    })?;
    std::fs::rename(&tmp_metal, &metal_obj).map_err(|e| {
        LlvmLoweringError::internal(format!("publish {}: {e}", metal_obj.display()))
    })?;
    std::fs::rename(&tmp_decls, &decls_bc).map_err(|e| {
        LlvmLoweringError::internal(format!("publish {}: {e}", decls_bc.display()))
    })?;
    std::fs::write(&tmp_marker, format!("v{RUNTIME_ARCHIVE_FORMAT_VERSION}\n")).map_err(|e| {
        LlvmLoweringError::internal(format!("write marker {}: {e}", tmp_marker.display()))
    })?;
    std::fs::rename(&tmp_marker, &marker).map_err(|e| {
        LlvmLoweringError::internal(format!("publish marker {}: {e}", marker.display()))
    })?;

    Ok(PrebuiltRuntimeArtifacts {
        dir,
        decls_bc,
        core_obj,
        tensor_obj,
        metal_obj,
    })
}

fn create_member_target_machine(spec: &RuntimeArtifactSpec<'_>) -> Result<TargetMachine> {
    let triple = TargetTriple::create(spec.target_triple);
    let target = Target::from_triple(&triple)
        .map_err(|e| LlvmLoweringError::unsupported(format!("target triple {}: {e}", spec.target_triple)))?;
    let opt = match spec.opt_level {
        0 => OptimizationLevel::None,
        1 => OptimizationLevel::Less,
        2 => OptimizationLevel::Default,
        _ => OptimizationLevel::Aggressive,
    };
    target
        .create_target_machine(
            &triple,
            spec.target_cpu,
            spec.target_features,
            opt,
            RelocMode::Default,
            CodeModel::Default,
        )
        .ok_or_else(|| LlvmLoweringError::unsupported("target has no machine backend"))
}

fn configure_module_for_target(module: &Module<'_>, tm: &TargetMachine, triple_str: &str) {
    module.set_triple(&TargetTriple::create(triple_str));
    module.set_data_layout(&tm.get_target_data().get_data_layout());
}

fn build_core_member(spec: &RuntimeArtifactSpec<'_>, out_obj: &Path) -> Result<Vec<u8>> {
    let tm = create_member_target_machine(spec)?;
    let ctx = Context::create();
    let module = ctx.create_module("verum_rt_core");
    configure_module_for_target(&module, &tm, spec.target_triple);

    super::syscall_registry::predeclare_all(&module, &ctx)?;
    super::runtime::define_text_ir_helpers(&ctx, &module)?;
    super::runtime::define_list_ir_helpers(&ctx, &module)?;
    super::runtime::define_map_set_ir_helpers(&ctx, &module)?;
    declare_posix_functions_on(&ctx, &module);

    let runtime = RuntimeLowering::new(&ctx);
    runtime.emit_text_ir_functions(&module)?;
    runtime.emit_misc_ir_functions(&module)?;

    let platform = PlatformIR::with_panic_strategy(&ctx, spec.panic_strategy);
    let _intrinsics = platform.emit_platform_functions_with_intrinsics(&module)?;

    promote_runtime_exports(&module, true);
    let decls_bytes = extract_decls_bitcode(&ctx, &module, &tm, spec.target_triple);
    optimize_and_emit_member(&ctx, module, &tm, spec.opt_level, out_obj)?;
    Ok(decls_bytes)
}

fn build_tensor_member(spec: &RuntimeArtifactSpec<'_>, out_obj: &Path) -> Result<Vec<u8>> {
    let tm = create_member_target_machine(spec)?;
    let ctx = Context::create();
    let module = ctx.create_module("verum_rt_tensor");
    configure_module_for_target(&module, &tm, spec.target_triple);

    let counters = RetainedCounters::new(&module);
    TensorIR::new(&ctx).emit_with_counters(&module, &counters)?;

    promote_runtime_exports(&module, false);
    let decls_bytes = extract_decls_bitcode(&ctx, &module, &tm, spec.target_triple);
    optimize_and_emit_member(&ctx, module, &tm, spec.opt_level, out_obj)?;
    Ok(decls_bytes)
}

fn build_metal_member(spec: &RuntimeArtifactSpec<'_>, out_obj: &Path) -> Result<Vec<u8>> {
    let tm = create_member_target_machine(spec)?;
    let ctx = Context::create();
    let module = ctx.create_module("verum_rt_metal");
    configure_module_for_target(&module, &tm, spec.target_triple);

    MetalIR::new(&ctx).emit_metal_functions(&module)?;

    promote_runtime_exports(&module, false);
    let decls_bytes = extract_decls_bitcode(&ctx, &module, &tm, spec.target_triple);
    optimize_and_emit_member(&ctx, module, &tm, spec.opt_level, out_obj)?;
    Ok(decls_bytes)
}

/// Promote runtime definitions to `External` (or `WeakAny` for interposable
/// per-build overrides) so the user object can link against them, and place
/// functions into per-function `.text.<name>` sections on Linux ELF targets so
/// `ld.lld --gc-sections` strips unused helpers cleanly.
fn promote_runtime_exports(module: &Module<'_>, is_core: bool) {
    let linux = target_is_linux(module);
    let mut func = module.get_first_function();
    while let Some(f) = func {
        let next = f.get_next_function();
        if f.count_basic_blocks() > 0 {
            let name = f.get_name().to_string_lossy().into_owned();
            if matches!(
                name.as_str(),
                // Module-private atomic ownership helpers emitted locally by
                // `RetainedCounters` in both `rt_tensor.o` and user objects,
                // plus tiny `alwaysinline` hot text helpers emitted locally in
                // every user module (`emit_hot_inline_text_helpers`) so LLVM
                // inlines and constant-folds `__rodata` Text literals across
                // the prebuilt-runtime boundary (T5635 / M3B).
                // Must stay `Internal` and never enter `decls.bc`.
                "verum_retain_u32_checked"
                    | "verum_release_local_retain_u32"
                    | "verum_release_owner_u32"
                    | "verum_retain_units_u32_checked"
                    | "verum_release_local_units_u32"
                    | "verum_text_get_ptr"
                    | "verum_is_text_object"
            ) {
                // Keep Linkage::Internal.
            } else if is_core
                && matches!(
                    name.as_str(),
                    "verum_tls_slot_address"
                        | "verum_tls_get"
                        | "verum_tls_set"
                        | "memset"
                        | "memcpy"
                        | "memmove"
                )
            {
                f.set_linkage(Linkage::WeakAny);
            } else if name.starts_with("verum_")
                || name.starts_with("__verum_")
                || name.starts_with("vbc_")
                || name.starts_with("cbgr_")
                || (is_core && name == super::heap_slot_registry::NAME)
            {
                f.set_linkage(Linkage::External);
            }
            if linux && !name.is_empty() && !name.starts_with("llvm.") {
                f.set_section(Some(&format!(".text.{name}")));
            }
        }
        func = next;
    }

    for g in module.get_globals() {
        let name = g.get_name().to_string_lossy().into_owned();
        if g.get_initializer().is_none() || name.is_empty() || name.starts_with("llvm.") {
            continue;
        }
        if is_core
            && matches!(
                name.as_str(),
                "__verum_runtime_async_worker_threads" | "__verum_runtime_task_stack_size"
            )
        {
            g.set_linkage(Linkage::WeakAny);
        } else if name == "global_epoch" || name.starts_with("__verum_") {
            g.set_linkage(Linkage::External);
        }
    }
}

    /// Copy all exported function and global declarations (plus ABI attributes)
    /// from `src` into `dst`. Unlike `Module::link_in_module` (LLVM's `IRMover`),
    /// this preserves every bodyless declaration even when it has zero uses in `src`.
    pub(super) fn copy_decls_between<'ctx>(
        ctx: &'ctx Context,
        src: &Module<'ctx>,
        dst: &Module<'ctx>,
    ) {
        let linux = target_is_linux(dst);
        let noreturn_kind = verum_llvm::attributes::Attribute::get_named_enum_kind_id("noreturn");
        let returns_twice_kind =
            verum_llvm::attributes::Attribute::get_named_enum_kind_id("returns_twice");

        let mut func = src.get_first_function();
        while let Some(f) = func {
            let next = f.get_next_function();
            let name = f.get_name().to_string_lossy().into_owned();
            let exported = matches!(
                f.get_linkage(),
                Linkage::External | Linkage::WeakAny | Linkage::ExternalWeak | Linkage::LinkOnceAny
            );
            if exported && !name.is_empty() && !name.starts_with("llvm.") {
                if dst.get_function(&name).is_none() {
                    let decl = dst.add_function(&name, f.get_type(), None);
                    if noreturn_kind != 0
                        && f.get_enum_attribute(AttributeLoc::Function, noreturn_kind)
                            .is_some()
                    {
                        decl.add_attribute(
                            AttributeLoc::Function,
                            ctx.create_enum_attribute(noreturn_kind, 0),
                        );
                    }
                    if returns_twice_kind != 0
                        && f.get_enum_attribute(AttributeLoc::Function, returns_twice_kind)
                            .is_some()
                    {
                        decl.add_attribute(
                            AttributeLoc::Function,
                            ctx.create_enum_attribute(returns_twice_kind, 0),
                        );
                    }
                }
            }
            func = next;
        }

        for g in src.get_globals() {
            let name = g.get_name().to_string_lossy().into_owned();
            let exported = matches!(
                g.get_linkage(),
                Linkage::External | Linkage::WeakAny | Linkage::ExternalWeak | Linkage::LinkOnceAny
            );
            if !exported
                || name.is_empty()
                || name.starts_with("llvm.")
                || name.starts_with('.')
                || matches!(
                    name.as_str(),
                    "__verum_runtime_async_worker_threads" | "__verum_runtime_task_stack_size"
                )
            {
                continue;
            }
            if dst.get_global(&name).is_none() {
                let ty = g.get_value_type();
                let basic_ty = match ty {
                    verum_llvm::types::AnyTypeEnum::ArrayType(t) => t.as_basic_type_enum(),
                    verum_llvm::types::AnyTypeEnum::FloatType(t) => t.as_basic_type_enum(),
                    verum_llvm::types::AnyTypeEnum::IntType(t) => t.as_basic_type_enum(),
                    verum_llvm::types::AnyTypeEnum::PointerType(t) => t.as_basic_type_enum(),
                    verum_llvm::types::AnyTypeEnum::StructType(t) => t.as_basic_type_enum(),
                    verum_llvm::types::AnyTypeEnum::VectorType(t) => t.as_basic_type_enum(),
                    _ => continue,
                };
                let decl_g = dst.add_global(basic_ty, Some(AddressSpace::default()), &name);
                decl_g.set_linkage(Linkage::External);
                if g.is_thread_local() {
                    decl_g.set_thread_local(true);
                    if linux {
                        decl_g.set_thread_local_mode(Some(
                            verum_llvm::ThreadLocalMode::InitialExecTLSModel,
                        ));
                    }
                }
            }
        }
    }

/// Extract a declaration-only LLVM bitcode module carrying every external
/// function prototype and external global declaration from `src`.
fn extract_decls_bitcode<'ctx>(
    ctx: &'ctx Context,
    src: &Module<'ctx>,
    tm: &TargetMachine,
    triple_str: &str,
) -> Vec<u8> {
    let decls = ctx.create_module("verum_rt_decls");
    configure_module_for_target(&decls, tm, triple_str);
    copy_decls_between(ctx, src, &decls);
    decls.write_bitcode_to_memory().as_slice().to_vec()
}

fn merge_decls_bitcode(
    spec: &RuntimeArtifactSpec<'_>,
    parts: &[&[u8]],
    out_path: &Path,
) -> Result<()> {
    let tm = create_member_target_machine(spec)?;
    let ctx = Context::create();
    let merged = ctx.create_module("verum_rt_decls");
    configure_module_for_target(&merged, &tm, spec.target_triple);

    for (i, bytes) in parts.iter().enumerate() {
        let buf = MemoryBuffer::create_from_memory_range_copy(bytes, &format!("decls_{i}"));
        let part = Module::parse_bitcode_from_buffer(&buf, &ctx).map_err(|e| {
            LlvmLoweringError::internal(format!("parse runtime decls part {i}: {e}"))
        })?;
        copy_decls_between(&ctx, &part, &merged);
    }

    if !merged.write_bitcode_to_path(out_path) {
        return Err(LlvmLoweringError::internal(format!(
            "failed to write runtime decls bitcode to {}",
            out_path.display()
        )));
    }
    Ok(())
}

fn optimize_and_emit_member<'ctx>(
    ctx: &'ctx Context,
    module: Module<'ctx>,
    tm: &TargetMachine,
    opt_level: u8,
    out_obj: &Path,
) -> Result<()> {
    let _ = sweep_module_orphan_blocks_on(ctx, &module);
    super::native_verify::verify(&module)?;
    let bc = module.write_bitcode_to_memory();
    let fresh = Module::parse_bitcode_from_buffer(&bc, ctx).map_err(|e| {
        LlvmLoweringError::internal(format!("runtime member bitcode roundtrip failed: {e}"))
    })?;
    drop(module);

    let passes = match opt_level {
        0 => "always-inline",
        1 => "default<O1>",
        2 => "default<O2>",
        _ => "default<O3>",
    };
    let pass_opts = PassBuilderOptions::create();
    if let Err(e) = fresh.run_passes(passes, tm, pass_opts) {
        tracing::warn!(
            "runtime member pass pipeline '{}' failed ({e}); continuing unoptimized",
            passes
        );
    }

    super::native_verify::verify(&fresh)?;
    tm.write_to_file(&fresh, FileType::Object, out_obj)
        .map_err(|e| {
            LlvmLoweringError::internal(format!(
                "write runtime member object {}: {e}",
                out_obj.display()
            ))
        })?;
    Ok(())
}
