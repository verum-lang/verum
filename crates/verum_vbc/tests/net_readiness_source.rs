//! Execute the shared network future, preserving its actual stdlib bodies and
//! declaration owners. The host sockets are fixtures, never readiness oracles.
#![cfg(all(feature = "codegen", any(target_os = "macos", target_os = "linux")))]

use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::os::fd::AsRawFd;
use std::time::Duration;
use verum_ast::{
    ItemKind, Module, TypeKind,
    decl::{ImplItemKind, ImplKind},
};
use verum_common::List;
use verum_fast_parser::Parser;
use verum_vbc::{
    Value, VbcModule,
    codegen::{CodegenConfig, CodegenErrorKind, CodegenResult, ItemFailurePolicy, VbcCodegen},
    interpreter::Interpreter,
};

fn parse(source: &str) -> Module {
    Parser::new(source).parse_module().expect("source grammar")
}

// Select dependencies by declaration, without replacing signatures or bodies.
// Readiness itself is always compiled in full, including all of its mounts.
fn declarations(source: &str, names: &[&str], methods: &[(&str, &[&str])]) -> Module {
    let mut module = parse(source);
    module.items.retain_mut(|item| match &mut item.kind {
        ItemKind::Module(decl) => decl.items.is_none(),
        ItemKind::Type(decl) => names.contains(&decl.name.as_str()),
        ItemKind::Protocol(decl) => names.contains(&decl.name.as_str()),
        ItemKind::Function(decl) => names.contains(&decl.name.as_str()),
        ItemKind::Impl(decl) => {
            let ImplKind::Inherent(ty) = &decl.kind else {
                return false;
            };
            let TypeKind::Path(path) = &ty.kind else {
                return false;
            };
            let Some(name) = path.as_ident() else {
                return false;
            };
            let Some((_, selected)) = methods.iter().find(|(owner, _)| *owner == name.as_str())
            else {
                return false;
            };
            decl.items.retain(|item| {
                matches!(&item.kind, ImplItemKind::Function(function)
                if selected.contains(&function.name.as_str()))
            });
            true
        }
        _ => false,
    });
    module
}

fn sources() -> List<Module> {
    let mut future = declarations(
        include_str!("../../../core/async/future.vr"),
        &["Future"],
        &[],
    );
    future
        .items
        .extend(parse("mount core.async.poll.Poll; mount core.async.waker.Context;").items);
    List::from_iter([
        declarations(include_str!("../../../core/async/poll.vr"), &["Poll"], &[]),
        future,
        declarations(
            include_str!("../../../core/async/waker.vr"),
            &["RawWakerVTable", "RawWaker", "Waker", "Context"],
            &[
                ("RawWakerVTable", &["new"]),
                ("RawWaker", &["new"]),
                ("Waker", &["from_raw", "wake_by_ref"]),
                ("Context", &["from_waker", "waker"]),
            ],
        ),
        declarations(
            include_str!("../../../core/sys/common.vr"),
            &["FileDesc"],
            &[("FileDesc", &["as_raw"])],
        ),
        declarations(
            include_str!("../../../core/sys/io_engine.vr"),
            &["IOInterest"],
            &[],
        ),
        declarations(
            include_str!("../../../core/intrinsics/runtime/os.vr"),
            &["__io_wait_readable_raw", "__io_wait_writable_raw"],
            &[],
        ),
        parse(include_str!("../../../core/net/readiness.vr")),
    ])
}

fn compile(consumer: &str) -> CodegenResult<VbcModule> {
    let mut modules = sources();
    modules.push(parse(consumer));
    let units: List<_> = modules.iter().collect();
    let mut codegen =
        VbcCodegen::with_config(CodegenConfig::new("readiness_fixture").with_validation());
    codegen.collect_unit_declarations(&units)?;
    codegen.resolve_pending_imports();
    codegen.compile_unit_items(&units, ItemFailurePolicy::Strict)?;
    let mut module = codegen.finalize_module_from_state()?;
    assert!(module.resolve_external_bands().is_empty());
    module.resolve_protocol_dispatch();
    Ok(module)
}

const PROBE: &str = r#"
    mount core.net.readiness.AsyncIoReady;
    mount core.sys.common.FileDesc;
    mount core.async.future.Future;
    mount core.async.poll.Poll;
    mount core.async.waker.{RawWakerVTable, RawWaker, Waker, Context};

    fn count_wake(data: &unsafe Byte) {
        // The caller retains this live counter until poll returns.
        unsafe {
            let counter = data as &unsafe mut Int;
            *counter = *counter + 1;
        }
    }
    fn discard(_data: &unsafe Byte) {}
    fn clone_waker(data: &unsafe Byte) -> RawWaker {
        RawWaker.new(data, RawWakerVTable.new(clone_waker, count_wake, count_wake, discard))
    }
    fn probe(fd: Int, write_ready: Bool) -> Int {
        let mut wakes = 0;
        let waker = unsafe { Waker.from_raw(clone_waker((&mut wakes) as &unsafe Byte)) };
        let mut context = Context.from_waker(&waker);
        let mut ready = if write_ready { AsyncIoReady.writable(FileDesc(fd)) }
            else { AsyncIoReady.readable(FileDesc(fd)) };
        let result = match ready.poll(&mut context) { Poll.Ready(()) => 1, Poll.Pending => 0 };
        result + 10 * wakes
    }
"#;

fn compiled_and_archived(owner: &str) -> [VbcModule; 2] {
    let module = compile(&format!("module {owner};\n{PROBE}")).expect("shared readiness source");
    let wire = verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(&module).unwrap(),
    )
    .unwrap();
    verum_vbc::validate::validate_module(&wire).unwrap();
    [module, wire]
}

fn pair() -> (TcpStream, TcpStream) {
    let listener = TcpListener::bind("127.0.0.1:0").expect("fixture bind");
    let client = TcpStream::connect(listener.local_addr().unwrap()).expect("fixture connect");
    let (server, _) = listener.accept().expect("fixture accept");
    (client, server)
}

#[test]
fn network_siblings_share_real_readiness_and_wake_only_pending_polls() {
    for owner in ["core.net.tcp", "core.net.unix"] {
        for module in compiled_and_archived(owner) {
            let probe = module
                .find_function_by_name(&format!("{owner}.probe"))
                .unwrap();
            let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
            let (mut client, mut server) = pair();
            let mut args = [
                Value::from_i64(server.as_raw_fd() as i64),
                Value::from_bool(false),
            ];
            assert_eq!(
                vm.execute_function_with_args(probe, &args)
                    .unwrap()
                    .try_as_i64(),
                Some(10),
                "an idle socket must be Pending and wake the driver once"
            );
            args[1] = Value::from_bool(true);
            assert_eq!(
                vm.execute_function_with_args(probe, &args)
                    .unwrap()
                    .try_as_i64(),
                Some(1),
                "a writable socket must complete without a wake"
            );
            args[1] = Value::from_bool(false);
            client.write_all(b"ready").expect("fixture send");
            server
                .set_read_timeout(Some(Duration::from_secs(1)))
                .unwrap();
            let mut bytes = [0; 5];
            assert!(server.peek(&mut bytes).expect("fixture arrival") > 0);
            assert_eq!(
                vm.execute_function_with_args(probe, &args)
                    .unwrap()
                    .try_as_i64(),
                Some(1),
                "queued data must be ready through the source future"
            );
            server.read_exact(&mut bytes).expect("fixture drain");
            assert_eq!(&bytes, b"ready");
            drop(client);
            assert_eq!(server.peek(&mut bytes).expect("fixture EOF"), 0);
            assert_eq!(
                vm.execute_function_with_args(probe, &args)
                    .unwrap()
                    .try_as_i64(),
                Some(1),
                "EOF must be ready so the transport can observe termination"
            );
        }
    }
}

#[test]
fn invalid_descriptors_fail_instead_of_reporting_pending_or_ready() {
    for module in compiled_and_archived("core.net.tcp") {
        let probe = module.find_function_by_name("core.net.tcp.probe").unwrap();
        for fd in [-1, i64::MAX] {
            for write_ready in [false, true] {
                let mut vm = Interpreter::try_new_validated(module.clone().into()).unwrap();
                let error = vm
                    .execute_function_with_args(
                        probe,
                        &[Value::from_i64(fd), Value::from_bool(write_ready)],
                    )
                    .unwrap_err();
                assert!(
                    error.to_string().contains("I/O readiness probe failed"),
                    "{error}"
                );
            }
        }
    }
}

#[test]
fn shared_readiness_does_not_become_a_public_or_cog_wide_api() {
    for owner in ["application", "core.io", "core.network", "other.net.tcp"] {
        let error = compile(&format!("module {owner};\n{PROBE}")).unwrap_err();
        let CodegenErrorKind::InvalidSourceMount(messages) = error.kind else {
            panic!("wrong refusal for {owner}: {error}");
        };
        assert!(
            messages.iter().any(
                |message| message.contains("core.net.readiness.AsyncIoReady")
                    && message.contains("inaccessible")
                    && message.contains(owner)
            ),
            "{messages:?}"
        );
    }
}

// Run the target-selected pure parts of the transport. No host WinSock or
// foreign DLL is needed to reject a bad path or a failed completion.
#[allow(dead_code)]
#[path = "support/checked_stdlib.rs"]
mod checked_stdlib;
#[allow(dead_code)]
#[path = "support/selected_stdlib.rs"]
mod selected_stdlib;

fn windows_unix_image(triple: &str) -> VbcModule {
    use verum_ast::{FileId, cfg::TargetConfig};
    use verum_fast_parser::FastParser;

    let specs = [
        ("base/mod.vr", "Maybe Result Text"),
        ("base/maybe.vr", "Maybe mount:Result"),
        ("base/result.vr", "Result mount:Maybe"),
        ("intrinsics/runtime/text.vr", "text_as_bytes"),
        ("text/text.vr", "Text Text.as_bytes mount:text_as_bytes"),
        ("sys/windows/winerror.vr", "*const"),
        ("sys/windows/winsock2.vr", "AF_UNIX MSG_DONTWAIT"),
        (
            "sys/error.vr",
            "native_error_kind native_error_message OSErrorKind",
        ),
        (
            "sys/common.vr",
            "OSError OSError.from_code OSError.kind mount:OSErrorKind mount:native_error_kind mount:native_error_message",
        ),
        (
            "net/unix.vr",
            "UnixError UnixError.from_os_error serialize_unix_addr SUN_PATH_MAX check_connect_result MSG_NOSIGNAL mount:OSErrorKind mount:OSError mount:CONNECT_PENDING mount:AF_UNIX mount:MSG_DONTWAIT",
        ),
    ];
    let target = TargetConfig::for_target(triple);
    let mut units: List<_> = specs
        .iter()
        .enumerate()
        .map(|(index, (file, names))| {
            let mut unit = selected_stdlib::source_unit(file, names, index);
            if *file == "sys/windows/winsock2.vr" {
                // These address and flag constants have no imports.
                unit.items.retain(|i| !matches!(i.kind, ItemKind::Mount(_)));
            }
            if *file == "net/unix.vr" {
                let probe = FastParser::new()
                    .parse_module_str(WINDOWS_UNIX_PROBE, FileId::new(200))
                    .unwrap();
                unit.items.extend(probe.items);
            }
            unit
        })
        .collect();
    checked_stdlib::check_pure_declarations_for_target(&mut units, target.clone());
    let refs: List<_> = units.iter().collect();
    let mut generator =
        VbcCodegen::with_config(CodegenConfig::new("").with_target(target).with_validation());
    generator.initialize();
    generator.collect_unit_declarations(&refs).unwrap();
    generator.resolve_pending_imports();
    generator
        .compile_unit_items(&refs, ItemFailurePolicy::Strict)
        .unwrap();
    let mut image = generator.finalize_module().unwrap();
    image.resolve_protocol_dispatch();
    image
}

const WINDOWS_UNIX_PROBE: &str = r#"
    fn probe_windows_unix() -> Int {
        let mut bytes: [Byte; 110] = [255_u8; 110];
        let path = "C:\\é";
        match serialize_unix_addr(&path, &mut bytes) {
            Result.Ok(110) => {},
            _ => return 1,
        }
        if bytes[0] != 1 || bytes[1] != 0 || bytes[2] != 67 || bytes[3] != 58 ||
           bytes[4] != 92 || bytes[5] != 195 || bytes[6] != 169 { return 2; }
        let mut i = 7;
        while i < 110 {
            if bytes[i] != 0 { return 3; }
            i += 1;
        }
        let invalid = "a\0b";
        match serialize_unix_addr(&invalid, &mut bytes) {
            Result.Err(UnixError.InvalidPath(_)) => {},
            _ => return 4,
        }
        let long = "01234567890123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456é";
        match serialize_unix_addr(&long, &mut bytes) {
            Result.Err(UnixError.PathTooLong { limit, actual }) if limit == 108 && actual == 109 => {},
            _ => return 5,
        }
        if CONNECT_PENDING != 10035 || MSG_NOSIGNAL != 0 || MSG_DONTWAIT != 0 { return 6; }
        match check_connect_result(Result.Ok(0)) {
            Result.Ok(()) => {},
            _ => return 7,
        }
        // SO_ERROR reports WSAECONNRESET despite a successful getsockopt.
        match check_connect_result(Result.Ok(10054)) {
            Result.Err(UnixError.PeerClosed) => {},
            _ => return 8,
        }
        // The query itself failed with WSAEACCES.
        match check_connect_result(Result.Err(OSError.from_code(10013))) {
            Result.Err(UnixError.PermissionDenied) => {},
            _ => return 9,
        }
        73
    }
"#;

#[test]
fn windows_unix_address_and_pending_connect_use_the_selected_abi() {
    for target in ["x86_64-pc-windows-msvc", "aarch64-pc-windows-msvc"] {
        let direct = windows_unix_image(target);
        let bytes = verum_vbc::serialize::serialize_module(&direct).unwrap();
        let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        for (stage, image) in [("direct", direct), ("wire", wire)] {
            let probe = image
                .find_function_by_name("core.net.unix.probe_windows_unix")
                .unwrap();
            let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
            vm.run_global_ctors().unwrap();
            let actual = vm.execute_function(probe).unwrap();
            assert_eq!(actual.try_as_i64(), Some(73), "{stage}: {target}");
        }
    }
}

#[test]
fn windows_unix_mounts_preserve_even_same_signature_operations() {
    use verum_ast::{
        cfg::{CfgEvaluator, TargetConfig},
        decl::MountTreeKind,
    };
    let module = parse(include_str!("../../../core/net/unix.vr"));
    let expected = [
        ("socket", "winsock_socket"),
        ("connect", "winsock_connect"),
        ("bind", "winsock_bind"),
        ("listen", "winsock_listen"),
        ("accept4", "winsock_accept4"),
        ("send", "winsock_send"),
        ("recv", "winsock_recv"),
        ("shutdown", "winsock_shutdown"),
        ("close", "winsock_close"),
        ("set_nonblocking", "set_nonblocking"),
        ("getsockopt_error", "getsockopt_error"),
        ("AF_UNIX", "AF_UNIX"),
        ("MSG_DONTWAIT", "MSG_DONTWAIT"),
        ("SOCK_STREAM", "SOCK_STREAM"),
        ("SOCK_NONBLOCK", "SOCK_NONBLOCK"),
        ("SOCK_CLOEXEC", "SOCK_CLOEXEC"),
    ];
    for target in ["x86_64-pc-windows-msvc", "aarch64-pc-windows-msvc"] {
        let selected =
            CfgEvaluator::with_config(TargetConfig::for_target(target)).filter_items(&module.items);
        let mut actual = verum_common::Set::new();
        for item in &selected {
            let ItemKind::Mount(import) = &item.kind else {
                continue;
            };
            let MountTreeKind::Nested { prefix, trees } = &import.tree.kind else {
                continue;
            };
            for entry in trees {
                let MountTreeKind::Path(path) = &entry.kind else {
                    continue;
                };
                let name = path.last_segment_name();
                let local = entry.alias.as_ref().map_or(name, |alias| alias.as_str());
                if let Some(&(_, provider)) =
                    expected.iter().find(|&&(binding, _)| binding == local)
                {
                    assert_eq!(
                        prefix.to_string(),
                        "core::sys::windows::winsock2",
                        "{target}: {local}"
                    );
                    assert_eq!(name, provider, "{target}: {local}");
                    assert!(actual.insert(local), "duplicate binding {local}");
                }
            }
        }
        assert_eq!(actual.len(), expected.len(), "{target}: {actual:?}");
    }
}
