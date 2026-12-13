//! Descriptor readiness is selected by the wire operation. Neither probing
//! nor waiting is a socket read, a write, or a timeout-setting operation.
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_llvm::{context::Context, values::AnyValue};
use verum_vbc::{Instruction, VbcModule, instruction::SysSubOpcode};

const WAIT: &str = r#"
    @intrinsic("io_wait_readable")
    fn observe_input(fd: Int, timeout_ms: Int) -> Int;
    @intrinsic("io_wait_writable")
    fn observe_output(fd: Int, timeout_ms: Int) -> Int;
"#;

fn image() -> VbcModule {
    source_image::specialize(source_image::module(&format!(
        r#"{WAIT}
        fn main() -> Int {{ observe_input(0, 0) + observe_output(1, 3) }}
    "#
    )))
}

fn backend<'ctx>(context: &'ctx Context, target: &str) -> VbcToLlvmLowering<'ctx> {
    VbcToLlvmLowering::new(
        context,
        LoweringConfig::debug("readiness")
            .with_debug_info(false)
            .with_target(target),
    )
}

#[test]
fn the_output_target_owns_the_poll_abi() {
    let wire = image();
    for (target, number) in [
        ("aarch64-apple-darwin", None),
        ("x86_64-apple-darwin", None),
        ("x86_64-unknown-linux-gnu", Some(271)),
        ("aarch64-unknown-linux-gnu", Some(73)),
    ] {
        let context = Context::create();
        let mut lowering = backend(&context, target);
        lowering.lower_module(&wire).unwrap();
        let module = lowering.module();
        module.verify().unwrap();
        let helper = module.get_function("__verum_descriptor_readiness").unwrap();
        let ir = helper.print_to_string().to_string();
        assert!(
            !ir.contains("@recv(") && !ir.contains("@send(") && !ir.contains("@setsockopt("),
            "{ir}"
        );
        if let Some(number) = number {
            let asm = ir
                .lines()
                .find(|line| line.contains("asm sideeffect"))
                .expect("direct ppoll");
            assert!(asm.contains(&format!("i64 {number},")), "{asm}");
            assert!(
                asm.contains(if number == 271 { "syscall" } else { "svc #0" }),
                "{asm}"
            );
            assert!(!ir.contains("@poll(") && !ir.contains("@ppoll("));
        } else {
            let poll = module.get_function("poll").expect("Darwin poll import");
            assert_eq!(poll.count_basic_blocks(), 0);
            let abi = poll.get_type();
            assert_eq!(abi.get_return_type(), Some(context.i32_type().into()));
            let parameters = abi.get_param_types();
            assert_eq!(parameters.len(), 3);
            assert!(parameters[0].is_pointer_type());
            assert_eq!(parameters[1], context.i32_type().into());
            assert_eq!(parameters[2], context.i32_type().into());
            assert!(ir.contains("call i32 @poll("), "{ir}");
        }
    }
}

#[test]
fn malformed_registers_and_old_wire_are_rejected_before_calling_poll() {
    let context = Context::create();
    let target = "aarch64-apple-darwin";
    let mut old = image();
    old.header.version_minor = verum_vbc::format::IO_READINESS_VERSION - 1;
    let error = backend(&context, target).lower_module(&old).unwrap_err();
    assert!(
        error.to_string().contains("descriptor readiness"),
        "{error}"
    );
    for malformed in [
        &[0, 1][..],
        &[0, 1, 2, 3],
        &[0, 1, 0x80],
        &[0, 0x80, 1, 2],
        &[0, 1, 127],
    ] {
        let mut bad = image();
        let operands = bad
            .functions
            .iter_mut()
            .flat_map(|f| f.instructions.iter_mut().flatten())
            .find_map(|op| match op {
                Instruction::SysExtended { sub_op, operands }
                    if *sub_op == SysSubOpcode::IoWaitReadable as u8 =>
                {
                    Some(operands)
                }
                _ => None,
            })
            .expect("wire input wait");
        *operands = malformed.into();
        let error = backend(&context, target).lower_module(&bad).unwrap_err();
        assert!(
            error.to_string().to_lowercase().contains("register"),
            "{error}"
        );
    }
}

#[test]
fn an_unrelated_client_does_not_require_an_unsupported_descriptor_abi() {
    let plain = source_image::specialize(source_image::module(
        "fn io_wait_readable_near(fd: Int, ms: Int) -> Int { fd + ms }
         fn main() -> Int { io_wait_readable_near(64, 9) }",
    ));
    let context = Context::create();
    for target in ["x86_64-pc-windows-msvc", "x86_64-unknown-freebsd"] {
        let mut lowering = backend(&context, target);
        lowering.lower_module(&plain).unwrap();
        assert!(
            lowering
                .module()
                .get_function("__verum_descriptor_readiness")
                .is_none()
        );
        let error = backend(&context, target)
            .lower_module(&image())
            .unwrap_err();
        assert!(
            error.to_string().contains("descriptor readiness requires"),
            "{error}"
        );
    }
}

#[cfg(target_os = "macos")]
#[test]
fn native_probe_observes_idle_buffered_and_closed_pipes_without_consuming() {
    use std::io::Write;
    for (queued, close, ready) in [(false, false, 0), (true, false, 1), (false, true, 1)] {
        let (reader, mut writer) = std::io::pipe().unwrap();
        if queued {
            writer.write_all(b"x").unwrap();
        }
        let keep_open = (!close).then_some(writer);
        let wire = source_image::module(&format!(
            r#"{WAIT}
            fn main() -> Int {{
                if observe_input(-1, 0) != -1 {{ return 1; }}
                if observe_output(2147483647, 0) != -1 {{ return 2; }}
                if observe_input(4294967296, 1) != -1 {{ return 3; }}
                if observe_input(0, 0) != {ready} {{ return 4; }}
                if observe_input(0, -1) != {ready} {{ return 5; }}
                if observe_input(0, 3) != {ready} {{ return 6; }}
                if observe_output(1, 9223372036854775807) != 1 {{ return 7; }}
                73
            }}
        "#
        ));
        let result = source_image::execute_with_command(
            wire,
            |_| {},
            |command| {
                command.stdin(reader);
            },
        );
        drop(keep_open);
        assert_eq!(
            result.status.code(),
            Some(73),
            "queued={queued} close={close}: {result:?}"
        );
    }
}

#[cfg(target_os = "macos")]
#[test]
fn full_socket_has_no_write_capacity() {
    use std::{
        io::{ErrorKind, Write},
        os::{fd::OwnedFd, unix::net::UnixStream},
        process::Stdio,
    };
    let (mut writer, reader) = UnixStream::pair().unwrap();
    writer.set_nonblocking(true).unwrap();
    loop {
        match writer.write(&[0; 16384]) {
            Ok(n) => assert!(n > 0),
            Err(error) if error.kind() == ErrorKind::WouldBlock => break,
            Err(error) => panic!("{error}"),
        }
    }
    let wire = source_image::module(&format!(
        r#"{WAIT}
        fn main() -> Int {{ if observe_output(0, 0) == 0 {{ 73 }} else {{ 1 }} }}
    "#
    ));
    let result = source_image::execute_with_command(
        wire,
        |_| {},
        |command| {
            command.stdin(Stdio::from(OwnedFd::from(writer)));
        },
    );
    drop(reader);
    assert_eq!(result.status.code(), Some(73), "{result:?}");
}
