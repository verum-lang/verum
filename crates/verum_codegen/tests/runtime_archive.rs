//! Pre-compiled modular AOT runtime cache contract (T5583 / M3B-2).
//!
//! Verifies:
//! 1. `ensure_prebuilt_runtime` builds `rt_core.o`, `rt_tensor.o`, `rt_metal.o`,
//!    and declaration-only `decls.bc` atomically and hits the cache on the
//!    second call with identical paths.
//! 2. `LoweringConfig::with_external_runtime_decls_bc` lowers a minimal `main`
//!    VBC module without re-emitting inline runtime bodies (`verum_runtime_init`
//!    stays a bodyless declaration), emits strong overrides for
//!    `__verum_runtime_async_worker_threads` / `__verum_runtime_task_stack_size`,
//!    verifies cleanly with LLVM, and reports zero Metal/tensor references.
//! 3. Cache keys distinguish target triple, opt level, compiler ID, and panic
//!    strategy.

use verum_codegen::llvm::runtime_archive::{RuntimeArtifactSpec, ensure_prebuilt_runtime};
use verum_codegen::llvm::{LoweringConfig, PanicStrategy, VbcToLlvmLowering};
use verum_llvm::context::Context;
use verum_llvm::targets::TargetMachine;
use verum_llvm::values::BasicValue;
use verum_vbc::instruction::{Instruction, Reg};
use verum_vbc::module::{FunctionDescriptor, VbcModule};
use verum_vbc::types::{TypeId, TypeRef};

fn minimal_main_module() -> VbcModule {
    let mut module = VbcModule::new("rt_archive_smoke".to_string());
    let main_id = module.intern_string("main");
    let mut main_desc = FunctionDescriptor::new(main_id);
    main_desc.register_count = 2;
    main_desc.return_type = TypeRef::concrete(TypeId::INT);
    main_desc.instructions = Some(vec![
        Instruction::LoadI {
            dst: Reg(0),
            value: 0,
        },
        Instruction::Ret { value: Reg(0) },
    ]);
    module.add_function(main_desc);
    module
}

#[test]
fn cache_key_distinguishes_all_runtime_axes() {
    let dir = tempfile::tempdir().unwrap();
    let base = RuntimeArtifactSpec {
        cache_dir: dir.path(),
        compiler_id: "compiler-a",
        target_triple: "aarch64-apple-darwin",
        target_cpu: "generic",
        target_features: "",
        opt_level: 2,
        panic_strategy: PanicStrategy::Unwind,
    };
    let k0 = base.cache_key();

    let diff_compiler = RuntimeArtifactSpec {
        compiler_id: "compiler-b",
        ..base
    };
    let diff_triple = RuntimeArtifactSpec {
        target_triple: "x86_64-unknown-linux-gnu",
        ..base
    };
    let diff_opt = RuntimeArtifactSpec {
        opt_level: 0,
        ..base
    };
    let diff_panic = RuntimeArtifactSpec {
        panic_strategy: PanicStrategy::Abort,
        ..base
    };
    assert_ne!(k0, diff_compiler.cache_key());
    assert_ne!(k0, diff_triple.cache_key());
    assert_ne!(k0, diff_opt.cache_key());
    assert_ne!(k0, diff_panic.cache_key());
}

#[test]
fn prebuilt_runtime_builds_caches_and_lowers_user_module_without_inline_runtime() {
    let dir = tempfile::tempdir().unwrap();
    let triple = TargetMachine::get_default_triple()
        .as_str()
        .to_string_lossy()
        .into_owned();
    let spec = RuntimeArtifactSpec {
        cache_dir: dir.path(),
        compiler_id: "test-compiler-v1",
        target_triple: &triple,
        target_cpu: "generic",
        target_features: "",
        opt_level: 0,
        panic_strategy: PanicStrategy::Unwind,
    };

    let first = ensure_prebuilt_runtime(&spec).expect("first prebuilt runtime build must succeed");
    assert!(first.decls_bc.is_file(), "decls.bc must exist");
    assert!(first.core_obj.is_file(), "rt_core.o must exist");
    assert!(first.tensor_obj.is_file(), "rt_tensor.o must exist");
    assert!(first.metal_obj.is_file(), "rt_metal.o must exist");
    assert!(
        std::fs::metadata(&first.core_obj).unwrap().len() > 1024,
        "rt_core.o must contain compiled runtime code"
    );
    assert!(
        std::fs::metadata(&first.decls_bc).unwrap().len() > 256,
        "decls.bc must contain runtime declarations"
    );

    // Second call must hit the cache immediately with identical artifact paths.
    let second = ensure_prebuilt_runtime(&spec).expect("cache hit must succeed");
    assert_eq!(first.dir, second.dir);
    assert_eq!(first.core_obj, second.core_obj);
    assert_eq!(first.decls_bc, second.decls_bc);

    // Lower a minimal user VBC module against `decls.bc`.
    let vbc = minimal_main_module();
    let ctx = Context::create();
    let config = LoweringConfig::new("rt_archive_smoke")
        .with_opt_level(0)
        .with_target(triple)
        .with_external_runtime_decls_bc(&first.decls_bc);
    let mut lowering = VbcToLlvmLowering::new(&ctx, config);
    lowering
        .lower_module(&vbc)
        .expect("lowering user module against prebuilt decls.bc must succeed");
    lowering
        .verify()
        .expect("lowered user module against decls.bc must pass LLVM verification");

    let module = lowering.module();
    // Module-private RetainedCounters helpers must NOT leak out of rt_tensor.o into decls.bc.
    for private_counter in [
        "verum_retain_u32_checked",
        "verum_release_local_retain_u32",
        "verum_release_owner_u32",
        "verum_retain_units_u32_checked",
        "verum_release_local_units_u32",
    ] {
        assert!(
            module.get_function(private_counter).is_none(),
            "module-private retained counter {private_counter} must not enter decls.bc"
        );
    }
    let counters = verum_codegen::llvm::retained_counter::RetainedCounters::new(module);
    counters
        .get()
        .expect("user module seeded by decls.bc must emit local RetainedCounters without collision");
    // T5635 / M3B: hot pure text helpers stay module-private `Internal` +
    // `alwaysinline` (never exported in `decls.bc`, defined locally in the user
    // module so LLVM folds `__rodata` Text literals across the runtime boundary).
    let decls_only_mod =
        verum_llvm::module::Module::parse_bitcode_from_path(&first.decls_bc, &ctx)
            .expect("decls.bc must parse");
    let alwaysinline_kind =
        verum_llvm::attributes::Attribute::get_named_enum_kind_id("alwaysinline");
    for hot_helper in ["verum_text_get_ptr", "verum_is_text_object"] {
        assert!(
            decls_only_mod.get_function(hot_helper).is_none(),
            "hot inline helper {hot_helper} must stay Internal and not enter decls.bc"
        );
        let local_fn = module
            .get_function(hot_helper)
            .unwrap_or_else(|| panic!("user module must define hot inline helper {hot_helper}"));
        assert!(
            local_fn.count_basic_blocks() > 0,
            "{hot_helper} must carry an inlineable body in external-runtime mode"
        );
        assert_eq!(
            local_fn.get_linkage(),
            verum_llvm::module::Linkage::Internal,
            "{hot_helper} must have Internal linkage in user modules"
        );
        assert!(
            local_fn
                .get_enum_attribute(
                    verum_llvm::attributes::AttributeLoc::Function,
                    alwaysinline_kind,
                )
                .is_some(),
            "{hot_helper} must carry the LLVM alwaysinline attribute"
        );
    }
    for expected in [
        "verum_runtime_init",
        "verum_alloc",
        "verum_text_concat",
        "verum_metal_ensure_init",
        "verum.heap.slot.transition",
    ] {
        let decl = module
            .get_function(expected)
            .unwrap_or_else(|| panic!("{expected} declaration must be present from decls.bc"));
        assert_eq!(
            decl.count_basic_blocks(),
            0,
            "{expected} must stay an external declaration in external-runtime mode"
        );
    }
    assert!(
        module
            .get_function("main")
            .is_some_and(|f| f.count_basic_blocks() > 0),
        "program entry main must be defined in the user object"
    );
    assert!(
        module
            .get_global("__verum_runtime_async_worker_threads")
            .is_some_and(|g| g.get_initializer().is_some()),
        "runtime bridge global must be strongly defined in the user object"
    );

    // Minimal `fn main() -> Int { 0 }` must not reference Metal or Tensor runtime symbols.
    let mut probe = module.get_first_function();
    while let Some(f) = probe {
        let name = f.get_name().to_string_lossy();
        let used = f.count_basic_blocks() > 0
            || f.as_global_value()
                .as_pointer_value()
                .get_first_use()
                .is_some();
        if used {
            assert!(
                !name.starts_with("verum_metal_"),
                "minimal main must not reference Metal symbol {name}"
            );
            assert!(
                !name.starts_with("verum_tensor_"),
                "minimal main must not reference Tensor symbol {name}"
            );
        }
        probe = f.get_next_function();
    }
}
