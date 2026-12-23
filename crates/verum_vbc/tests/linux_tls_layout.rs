//! Compile both Linux bootstrap paths. Execute only the checked size calculation,
//! never the host thread-pointer stores or the Linux syscalls.
#![cfg(feature = "codegen")]

#[path = "support/selected_stdlib.rs"]
mod selected_stdlib;

use verum_ast::{FileId, cfg::TargetConfig};
use verum_common::List;
use verum_fast_parser::FastParser;
use verum_vbc::{
    Instruction, Value, VbcModule,
    bytecode::decode_instructions,
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    interpreter::Interpreter,
};

fn linux_tls_image(target: &str) -> VbcModule {
    let selections = [
        ("base/maybe.vr", "Maybe"),
        ("base/result.vr", "Result"),
        ("intrinsics/memory.vr", "null_ptr"),
        ("intrinsics/runtime/syscall.vr", "syscall6"),
        ("intrinsics/runtime/tls.vr", "tls_read_ptr"),
        ("intrinsics/lowlevel/aarch64.vr", "write_tpidr_el0"),
        ("intrinsics/mod.vr", "tls_read_ptr syscall6"),
        (
            "sys/common.vr",
            "MemProt MemProt.to_unix_flags MapFlags MapFlags.to_unix_flags",
        ),
        (
            "sys/linux/arch.vr",
            "SYS_MMAP SYS_MUNMAP SYS_GETTID SYS_SET_TID_ADDRESS SYS_ARCH_PRCTL",
        ),
        (
            "sys/linux/syscall.vr",
            concat!(
                "syscall_raw mount:syscall6 mount:SYS_MMAP mount:SYS_MUNMAP ",
                "mount:SYS_GETTID mount:SYS_SET_TID_ADDRESS mount:SYS_ARCH_PRCTL",
            ),
        ),
        (
            "sys/linux/tls.vr",
            concat!(
                "ThreadControlBlock ThreadLocalError RawContextSlots TLS_ALIGN DEFAULT_TLS_SIZE ",
                "STACK_GUARD_MAGIC ARCH_SET_FS checked_tls_payload_size init_main_thread_tls ",
                "init_thread_tls_with_size create_thread_tls get_current_tcb mount:syscall_raw ",
                "mount:SYS_MMAP mount:SYS_MUNMAP mount:SYS_GETTID mount:SYS_SET_TID_ADDRESS ",
                "mount:SYS_ARCH_PRCTL mount:set_tpidr_el0 mount:tls_read_ptr mount:null_ptr ",
                "mount:MemProt mount:MapFlags",
            ),
        ),
    ];
    let mut modules: List<_> = selections
        .iter()
        .enumerate()
        .map(|(index, (path, symbols))| {
            if path.starts_with("base/") {
                selected_stdlib::nominal_declaration(path, symbols, index)
            } else {
                selected_stdlib::source_unit(path, symbols, index)
            }
        })
        .collect();
    let probe = FastParser::new()
        .parse_module_str(
            r#"
            fn probe_tls_size(size: USize, fixed: USize) -> Int {
                match checked_tls_payload_size(size, fixed) {
                    Result.Ok(bytes) if bytes <= (Int.MAX as USize) => bytes as Int,
                    Result.Err(ThreadLocalError.InvalidSize { size: n }) if n == size => -1,
                    _ => -2,
                }
            }
            "#,
            FileId::new(1000),
        )
        .unwrap();
    modules.last_mut().unwrap().items.extend(probe.items);
    let units: List<_> = modules.iter().collect();
    let mut codegen = VbcCodegen::with_config(
        CodegenConfig::new("")
            .with_target(TargetConfig::for_target(target))
            .with_validation(),
    );
    codegen.initialize();
    codegen.collect_unit_declarations(&units).unwrap();
    codegen.resolve_pending_imports();
    codegen
        .compile_unit_items(&units, ItemFailurePolicy::Strict)
        .unwrap();
    codegen.finalize_module().unwrap()
}

#[test]
fn linux_tls_payload_and_mapping_must_fit_signed_offsets() {
    for target in ["aarch64-unknown-linux-gnu", "x86_64-unknown-linux-gnu"] {
        let module = linux_tls_image(target);
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let wire = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
        for image in [module, wire] {
            let entry = |name: &str| {
                image
                    .find_function_by_name(&format!("core.sys.linux.tls.{name}"))
                    .unwrap()
            };
            for (caller, callee) in [
                ("init_main_thread_tls", "init_thread_tls_with_size"),
                ("create_thread_tls", "init_thread_tls_with_size"),
                ("init_thread_tls_with_size", "checked_tls_payload_size"),
            ] {
                let body = image.get_function(entry(caller)).unwrap();
                let start = body.bytecode_offset as usize;
                let end = start + body.bytecode_length as usize;
                let code = decode_instructions(&image.bytecode[start..end]).unwrap();
                assert!(
                    code.iter().any(|op| matches!(op,
                        Instruction::Call { func_id, .. } | Instruction::TailCall { func_id, .. }
                        if image.resolved_function_id(*func_id) == entry(callee)
                    )),
                    "{target}: {caller} must call {callee}"
                );
            }
            let id = entry("probe_tls_size");
            let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
            vm.run_global_ctors().unwrap();
            let limit = i64::MAX as u64;
            for fixed in [0, 63, 64, 65, 2176, limit, limit + 1, u64::MAX] {
                let last = limit.saturating_sub(fixed) & !63;
                for size in [
                    0,
                    1,
                    63,
                    64,
                    65,
                    4096,
                    last.saturating_sub(1),
                    last,
                    last + 1,
                    limit,
                    limit + 1,
                    u64::MAX,
                ] {
                    let aligned = (u128::from(size) + 63) & !63;
                    let expected = if aligned + u128::from(fixed) <= u128::from(limit) {
                        aligned as i64
                    } else {
                        -1
                    };
                    let args = [Value::from_i64(size as i64), Value::from_i64(fixed as i64)];
                    let actual = vm.execute_function_with_args(id, &args).unwrap();
                    assert_eq!(
                        actual.try_as_i64(),
                        Some(expected),
                        "{target} {size} + {fixed}"
                    );
                }
            }
        }
    }
}
