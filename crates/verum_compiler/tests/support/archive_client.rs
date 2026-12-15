use std::borrow::Cow;
use verum_compiler::archive_ctx_loader::ArchiveCtxCache;
use verum_fast_parser::Parser;
use verum_vbc::{
    archive::{VbcArchive, read_archive_from_file},
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
};

/// Honor an explicit artifact even when it is invalid. Only an absent
/// override selects the same verified pair used by the distributed CLI.
pub fn selected_archive() -> Cow<'static, VbcArchive> {
    match std::env::var_os("VERUM_TEST_FROZEN_STDLIB") {
        Some(path) => Cow::Owned(read_archive_from_file(path).expect("read selected .vbca")),
        None => Cow::Borrowed(
            verum_compiler::embedded_stdlib_vbc::get_runtime_archive()
                .expect("missing embedded stdlib archive"),
        ),
    }
}

pub fn compile_from_archive(source: &str) -> verum_vbc::module::VbcModule {
    let archive = selected_archive();
    let app = Parser::new(source).parse_module().unwrap();
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("app"));
    let cache = ArchiveCtxCache::new(&archive);
    cache
        .apply_lazy_with_types(&mut codegen, &app, &[])
        .expect("valid archive");
    codegen.collect_unit_declarations(&[&app]).unwrap();
    codegen.resolve_pending_imports();
    codegen
        .compile_unit_items(&[&app], ItemFailurePolicy::Strict)
        .unwrap();
    // Finish a client as the compiler does. The library producer defers
    // cross-module references until a consumer selects the corresponding bodies.
    let dispatch = codegen.collect_post_codegen_dispatch_names();
    if !dispatch.is_empty() {
        cache
            .apply_lazy_supplemental(&mut codegen, dispatch)
            .unwrap();
    }
    let mut module = codegen.finalize_module().unwrap();
    module.synthesize_intrinsic_band_wrappers();
    module.resolve_protocol_dispatch();
    module
}
