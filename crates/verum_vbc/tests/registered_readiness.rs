//! Test the declared descriptor waits through codegen, validation and execution.
#![cfg(all(feature = "codegen", any(target_os = "macos", target_os = "linux")))]

use std::io::Write;
use std::net::{TcpListener, TcpStream};
use std::os::fd::AsRawFd;
use std::time::{Duration, Instant};
use verum_fast_parser::Parser;
use verum_vbc::{
    Value, VbcModule,
    bytecode::{decode_instructions, encode_instructions},
    codegen::{CodegenConfig, VbcCodegen},
    instruction::{Instruction, Reg, SysSubOpcode},
    interpreter::Interpreter,
};

fn build(source: &str) -> Result<VbcModule, verum_common::Text> {
    let ast = Parser::new(source).parse_module().unwrap();
    VbcCodegen::with_config(CodegenConfig::new("waits").with_strict_codegen())
        .compile_module(&ast)
        .map_err(|e| e.to_string().into())
}

const SOURCE: &str = r#"
    module waits;
    @intrinsic("io_wait_readable")
    fn readable(fd: Int, ms: Int) -> Int;
    @intrinsic("io_wait_writable")
    fn writable(fd: Int, ms: Int) -> Int;
    fn read_probe(fd: Int, ms: Int) -> Int { readable(fd, ms) }
    fn write_probe(fd: Int, ms: Int) -> Int { writable(fd, ms) }
    fn __io_wait_readable_raw(fd: Int, ms: Int) -> Int { fd + ms }
    fn other() -> Int { __io_wait_readable_raw(37, 5) }
"#;

#[test]
fn registered_waits_round_trip_and_poll_without_consuming_data() {
    let source = build(SOURCE).unwrap();
    let wire = verum_vbc::serialize::serialize_module(&source).unwrap();
    let checked = verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap();
    for image in [source, checked] {
        let code = decode_instructions(&image.bytecode).unwrap();
        for op in [SysSubOpcode::IoWaitReadable, SysSubOpcode::IoWaitWritable] {
            assert!(code.iter().any(|instruction| matches!(instruction, Instruction::SysExtended {sub_op,operands}
                if *sub_op==op.to_byte() && verum_vbc::encoding::decode_io_wait_operands(operands).is_ok())));
        }
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let mut client = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        let (peer, _) = listener.accept().unwrap();
        let fd = i64::from(peer.as_raw_fd());
        let read = image.find_function_by_name("waits.read_probe").unwrap();
        let write = image.find_function_by_name("waits.write_probe").unwrap();
        let other = image.find_function_by_name("waits.other").unwrap();
        let mut vm = Interpreter::new(image.into());
        assert_eq!(
            vm.execute_function_with_args(other, &[]).unwrap().as_i64(),
            42
        );
        let mut wait = |entry, fd, ms| {
            vm.execute_function_with_args(entry, &[Value::from_i64(fd), Value::from_i64(ms)])
                .unwrap()
                .as_i64()
        };
        assert_eq!(wait(write, fd, 0), 1);
        assert_eq!(wait(read, fd, 0), 0);
        let start = Instant::now();
        assert_eq!(wait(read, fd, 12), 0);
        assert!(start.elapsed() >= Duration::from_millis(11));
        for entry in [read, write] {
            for bad in [-1, fd + (1_i64 << 32)] {
                for ms in [-1, 0, 1] {
                    assert_eq!(wait(entry, bad, ms), -1);
                }
            }
        }
        // A successful send only means the local stack accepted the byte.
        // Wait for it to arrive without consuming it before testing a zero-time poll.
        peer.set_read_timeout(Some(Duration::from_secs(3))).unwrap();
        client.write_all(b"v").unwrap();
        let mut queued = [0];
        assert_eq!(peer.peek(&mut queued).unwrap(), 1);
        assert_eq!(queued, *b"v");
        for ms in [0, -1, 50, i64::MAX] {
            assert_eq!(wait(read, fd, ms), 1, "timeout={ms}");
        }
        use std::io::Read;
        let mut first = [0];
        (&peer).read_exact(&mut first).unwrap();
        assert_eq!(first, *b"v");
        assert_eq!(wait(read, fd, 0), 0);
        drop(client);
        assert_eq!(wait(read, fd, 300), 1);
    }
}

#[test]
fn wrong_readiness_contract_is_not_a_registered_call() {
    for source in [
        SOURCE.replace("fn readable(fd: Int", "fn readable(fd: Bool"),
        SOURCE.replace(
            "fn writable(fd: Int, ms: Int) -> Int",
            "fn writable(fd: Int, ms: Int) -> Bool",
        ),
    ] {
        assert!(build(&source).is_err(), "invalid wait declaration compiled");
    }
}

#[test]
fn noncanonical_registers_version_and_bounds_are_rejected() {
    let bytes = [0, 0x80, 128, 1];
    assert_eq!(
        verum_vbc::encoding::decode_io_wait_operands(&bytes).unwrap(),
        [Reg(0), Reg(128), Reg(1)]
    );
    for op in [SysSubOpcode::IoWaitReadable, SysSubOpcode::IoWaitWritable] {
        let src = build("module waits; fn probe(fd: Int, ms: Int) -> Int { fd + ms }").unwrap();
        for (bytes, minor) in [
            (&[0, 1][..], 146),
            (&[0, 1, 2, 3], 146),
            (&[0, 1, 0x80, 2], 146),
            (&[0, 1, 127], 146),
            (&[0, 1, 2], 145),
        ] {
            let mut m = src.clone();
            m.header.version_minor = minor;
            let id = m.find_function_by_name("waits.probe").unwrap();
            let function = m.get_function_mut(id).unwrap();
            let body = vec![
                Instruction::SysExtended {
                    sub_op: op.to_byte(),
                    operands: bytes.to_vec(),
                },
                Instruction::Ret { value: Reg(0) },
            ];
            let mut encoded = vec![];
            encode_instructions(&body, &mut encoded);
            function.bytecode_offset = 0;
            function.register_count = 3;
            function.instructions = Some(body);
            function.bytecode_length = encoded.len() as u32;
            m.bytecode = encoded;
            assert!(
                verum_vbc::validate::validate_module(&m).is_err(),
                "{bytes:?} {minor}"
            );
            let mut wire = verum_vbc::serialize::serialize_module(&m).unwrap();
            // The writer always emits its current minor. Exercise the actual reader gate.
            wire[6..8].copy_from_slice(&minor.to_le_bytes());
            let error = verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap_err();
            if minor < verum_vbc::format::IO_READINESS_VERSION {
                assert!(
                    error.to_string().contains("descriptor waits require VBC"),
                    "{error}"
                );
            }
            let mut vm = Interpreter::new(m.into());
            let arg = Value::from_i64(0);
            assert!(
                vm.execute_function_with_args(id, &[arg, arg]).is_err(),
                "{bytes:?} {minor}"
            );
        }
    }
}
