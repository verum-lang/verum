//! OS entropy seeding for `core.mem.heap.init_encoding_keys` and
//! `verum_sys_getentropy` across Tier 0, Tier 1 native AOT, and all target triples (T0807).

#[allow(dead_code)]
#[path = "../../verum_vbc/tests/fixtures/joined_task.rs"]
mod joined_task;
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_fast_parser::Parser;
use verum_llvm::context::Context;
use verum_llvm::values::AnyValue;
use verum_vbc::codegen::VbcCodegen;

#[test]
fn verum_sys_getentropy_ir_matches_target_triple_without_memset_stub() {
    let ast = Parser::new("fn main() -> Int { 0 }").parse_module().unwrap();
    let vbc = VbcCodegen::new().compile_module(&ast).unwrap();

    for (triple, required, forbidden) in [
        (
            "aarch64-apple-darwin",
            &["@getentropy(", "@__error("][..],
            &["@memset(", "llvm.memset", "syscall", "@ProcessPrng("][..],
        ),
        (
            "x86_64-unknown-linux-gnu",
            &["syscall", "318"][..],
            &["@memset(", "llvm.memset", "@getentropy(", "@ProcessPrng("][..],
        ),
        (
            "aarch64-unknown-linux-gnu",
            &["svc #0", "278"][..],
            &["@memset(", "llvm.memset", "@getentropy(", "@ProcessPrng("][..],
        ),
        (
            "x86_64-pc-windows-msvc",
            &["@ProcessPrng("][..],
            &["@memset(", "llvm.memset", "@getentropy(", "syscall"][..],
        ),
        (
            "wasm32-unknown-unknown",
            &["ret i64 -38"][..],
            &["@memset(", "llvm.memset", "@getentropy(", "@ProcessPrng("][..],
        ),
    ] {
        let ctx = Context::create();
        let cfg = LoweringConfig::debug("entropy_probe")
            .with_debug_info(false)
            .with_target(triple);
        let mut lowering = VbcToLlvmLowering::new(&ctx, cfg);
        lowering
            .lower_module(&vbc)
            .unwrap_or_else(|e| panic!("lower for {triple}: {e}"));
        let module = lowering.into_module();
        let func = module
            .get_function("verum_sys_getentropy")
            .unwrap_or_else(|| panic!("{triple}: missing verum_sys_getentropy"));
        let ir = func.print_to_string().to_string();
        for needle in required {
            assert!(
                ir.contains(needle),
                "{triple}: verum_sys_getentropy IR must contain `{needle}`:\n{ir}"
            );
        }
        for banned in forbidden {
            assert!(
                !ir.contains(banned),
                "{triple}: verum_sys_getentropy IR must NOT contain `{banned}`:\n{ir}"
            );
        }
    }
}

#[cfg(target_os = "macos")]
#[test]
fn heap_encoding_keys_seed_from_os_entropy_in_both_tiers() {
    const MANIFEST: &str = concat!(
        "base/protocols.vr Drop Copy Clone PartialEq Eq\n",
        "base/result.vr Result Result<T,E>.is_ok Result<T,E>.is_err\n",
        "base/maybe.vr Maybe\n",
        "base/mod.vr Maybe Result\n",
        "intrinsics/atomic.vr ORDERING_ACQUIRE ORDERING_ACQ_REL atomic_load_u64 atomic_compare_exchange_u64\n",
        "sys/darwin/libsystem.vr safe_getentropy\n",
        "sys/darwin/errno.vr errno_name EINTR EINPROGRESS ETIMEDOUT EBADF EINVAL EPERM ENOENT ESRCH EIO ENXIO E2BIG ENOEXEC ECHILD EDEADLK ENOMEM EACCES EFAULT ENOTBLK EBUSY EEXIST EXDEV ENODEV ENOTDIR EISDIR ENFILE EMFILE ENOTTY ETXTBSY EFBIG ENOSPC ESPIPE EROFS EMLINK EPIPE EDOM ERANGE EAGAIN EWOULDBLOCK EALREADY ENOTSOCK EDESTADDRREQ EMSGSIZE EPROTOTYPE ENOPROTOOPT EPROTONOSUPPORT ESOCKTNOSUPPORT ENOTSUP EPFNOSUPPORT EAFNOSUPPORT EADDRINUSE EADDRNOTAVAIL ENETDOWN ENETUNREACH ENETRESET ECONNABORTED ECONNRESET ENOBUFS EISCONN ENOTCONN ESHUTDOWN ETOOMANYREFS ECONNREFUSED ELOOP ENAMETOOLONG EHOSTDOWN EHOSTUNREACH ENOTEMPTY EPROCLIM EUSERS EDQUOT ESTALE EREMOTE EBADRPC ERPCMISMATCH EPROGUNAVAIL EPROGMISMATCH EPROCUNAVAIL ENOLCK ENOSYS EFTYPE EAUTH ENEEDAUTH EPWROFF EDEVERR EOVERFLOW EBADEXEC EBADARCH ESHLIBVERS EBADMACHO ECANCELED EIDRM ENOMSG EILSEQ ENOATTR EBADMSG EMULTIHOP ENODATA ENOLINK ENOSR ENOSTR EPROTO ETIME EOPNOTSUPP ENOPOLICY ENOTRECOVERABLE EOWNERDEAD EQFULL ELAST\n",
        "sys/error.vr OSErrorKind native_error_kind native_error_message\n",
        "sys/common.vr OSError OSError.new random_bytes\n",
        "mem/heap.vr ENCODE_KEY init_encoding_keys encoding_keys_are_seeded\n",
        "mod.vr\n"
    );
    let client = r#"
        module t0807_entropy_seeding;
        mount core.mem.heap.{encoding_keys_are_seeded, init_encoding_keys};
        mount core.sys.common.{OSError, random_bytes};
        mount core.sys.darwin.libsystem.safe_getentropy;

        fn main() -> Int {
            // 1. Before seeding, key must report unseeded.
            if encoding_keys_are_seeded() { return 1; }

            // 2. Two consecutive random_bytes draws must succeed, be non-zero, and differ.
            let mut a: [Byte; 16] = [0_u8; 16];
            let mut b: [Byte; 16] = [0_u8; 16];
            match random_bytes(&mut a[..]) {
                Result.Ok(()) => {}
                Result.Err(_) => return 2,
            }
            match random_bytes(&mut b[..]) {
                Result.Ok(()) => {}
                Result.Err(_) => return 3,
            }
            let mut a_nonzero = 0;
            let mut b_nonzero = 0;
            let mut diff = 0;
            let mut i = 0;
            while i < 16 {
                if a[i] != 0_u8 { a_nonzero = a_nonzero + 1; }
                if b[i] != 0_u8 { b_nonzero = b_nonzero + 1; }
                if a[i] != b[i] { diff = diff + 1; }
                i = i + 1;
            }
            if a_nonzero == 0 { return 4; }
            if b_nonzero == 0 { return 5; }
            if diff == 0 { return 6; }

            // 3. init_encoding_keys must seed ENCODE_KEY from OS entropy (idempotently).
            init_encoding_keys();
            if !encoding_keys_are_seeded() { return 7; }
            init_encoding_keys();
            if !encoding_keys_are_seeded() { return 8; }

            // 4. Negative controls: out-of-range length (>256, <0) and null buffer with len > 0
            //    must return Result.Err(OSError) cleanly without panicking; len == 0 succeeds.
            let raw_a = (&mut a[..]).as_mut_ptr() as &unsafe Byte;
            match safe_getentropy(raw_a, 257) {
                Result.Ok(()) => return 9,
                Result.Err(err) => {
                    if err.code != 5 { return 10; }
                }
            }
            match safe_getentropy(raw_a, -1) {
                Result.Ok(()) => return 11,
                Result.Err(err) => {
                    if err.code != 5 { return 12; }
                }
            }
            match safe_getentropy(0 as &unsafe Byte, 8) {
                Result.Ok(()) => return 13,
                Result.Err(err) => {
                    if err.code != 14 { return 14; }
                }
            }
            match safe_getentropy(0 as &unsafe Byte, 0) {
                Result.Ok(()) => {}
                Result.Err(_) => return 15,
            }

            73
        }
    "#;
    let module = joined_task::module_with_source_clients(MANIFEST, &[], &[], &[client]);
    // Tier 0: source and serialized wire VBC execution.
    joined_task::check_both_images(module.clone(), "t0807_entropy_seeding.main", 73);
    // Tier 1: native Darwin ARM64 AOT execution.
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    source_image::run_module(wire, |_| {});
}
