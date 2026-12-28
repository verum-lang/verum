#[path = "../support/checked_stdlib.rs"]
mod checked_stdlib;
use super::stdlib_client::selected_stdlib;

pub fn program(probe: &str) -> verum_vbc::VbcModule {
    use verum_ast::{FileId, cfg::TargetConfig};
    use verum_fast_parser::FastParser;
    use verum_vbc::codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen};

    let sources = [
        ("base/maybe.vr", "Maybe Maybe<T>.as_ref"),
        ("base/protocols.vr", "Drop Drop.drop Clone Clone.clone"),
        ("base/result.vr", "Result"),
        ("base/panic.vr", "PanicHandler PANIC_HANDLER PANIC_HANDLER_LOCK lock_panic_handler unlock_panic_handler replace_panic_handler clear_panic_handler_with_flag SysInitPanicInfo set_panic_handler notify_panic_handler default_panic_handler panic panic_at resume_unwind catch_unwind catch_unwind_async PanicInfo PanicInfo.message PanicInfo.location Location"),
        ("sys/init.vr", "INIT_PANIC_HANDLER_INITIALIZED shutdown_panic_handler panic_impl"),
        ("intrinsics/control.vr", "panic_impl"),
        ("intrinsics/runtime/os.vr", "exit_process"),
        ("io/stdio.vr", "eprint"),
        ("sys/common.vr", "FileDesc FileDesc.as_raw OSError OSError.new"),
        ("sys/darwin/libsystem.vr", "write __error errno errno_to_message safe_write"),
        ("sys/darwin/errno.vr", "*const errno_name"),
        ("text/text.vr", "Text Text.len Text.as_bytes"),
        ("collections/slice.vr", "[T].len [T].as_ptr"),
        ("intrinsics/mod.vr", ""),
        ("intrinsics/memory.vr", "slice_len slice_as_ptr forget"),
        ("base/memory.vr", "drop replace swap Shared SharedInner Shared<T>.new Shared<T>.borrow Clone@Shared<T>.clone Drop@Shared<T>.drop release_shared_allocation AllocError AllocError.message"),
        ("mem/allocator.vr", "cbgr_alloc cbgr_dealloc"),
        ("mem/hazard.vr", "HAZARD_POINTERS_PER_THREAD MAX_THREADS WORD_BYTES ROW_BYTES TABLE RETIRED_HEAD RETIRED_COUNT current_table hazard_domain_active is_hazard_protected noop_retired_drop RetiredNode enqueue retire_cbgr_raw retire_cbgr_with_drop"),
        ("mem/header.vr", "HEADER_SIZE GEN_OFFSET EPOCH_CAPS_OFFSET"),
        ("intrinsics/atomic.vr", "atomic_load_u32 atomic_store_u32 atomic_fetch_add_u32 atomic_fetch_sub_u32 atomic_load_u64 atomic_cas_u64 atomic_fetch_add_u64 fence_order ORDERING_ACQ_REL ORDERING_SEQ_CST atomic_fence MemoryOrder ORDERING_RELAXED ORDERING_ACQUIRE ORDERING_RELEASE"),
        ("intrinsics/runtime/cbgr.vr", "cbgr_allocate cbgr_deallocate cbgr_invalidate"),
        ("intrinsics/runtime/text.vr", "text_byte_len text_as_bytes text_copy text_capacity"),
        ("sys/error.vr", "OSErrorKind native_error_kind native_error_message"),
    ];
    let mut units: verum_common::List<_> = sources.iter().enumerate().map(|(i, (p, names))|
        selected_stdlib::source_unit(p, names, i)).collect();
    let client = FastParser::new().parse_module_str(probe, FileId::new(100)).unwrap();
    units.push(client);
    // Exercise the actual private lifecycle entry without starting another OS heap.
    units.push(FastParser::new().parse_module_str(
        "module core.sys.init; public fn clear_hook_for_test() { shutdown_panic_handler(); }",
        FileId::new(101)).unwrap());
    // The public location accessor lends the private source coordinates.
    units.push(FastParser::new().parse_module_str(
        r#"module core.base.panic;
        public fn matches_site_for_test(info: &PanicInfo, file: Text, line: Int, column: Int) -> Bool {
            match info.location() {
                Maybe.Some(site) => site.file == file && site.line == line && site.column == column,
                Maybe.None => false,
            }
        }"#,
        FileId::new(102)).unwrap());
    // The selected Text and slice methods must carry their own checked
    // source evidence before either backend serializes this image.
    checked_stdlib::check_pure_declarations(&mut units);
    let units: verum_common::List<_> = units.iter().collect();
    let mut compiler = VbcCodegen::with_config(CodegenConfig::default().with_target(TargetConfig::macos_aarch64()));
    compiler.initialize();
    compiler.collect_unit_declarations(&units).unwrap();
    compiler.resolve_pending_imports();
    compiler.compile_unit_items(&units, ItemFailurePolicy::Strict).unwrap();
    let mut module = compiler.finalize_module().unwrap();
    module.resolve_protocol_dispatch();
    module
}
