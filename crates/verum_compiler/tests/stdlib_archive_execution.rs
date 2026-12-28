//! Release-gate checks against the chosen serialized stdlib and its bytecode.
#[path = "support/archive_client.rs"]
mod archive_client;
use archive_client::{compile_from_archive, selected_archive};
use std::sync::Arc;
use verum_compiler::archive_ctx_loader::ArchiveCtxCache;
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    interpreter::Interpreter,
};

#[test]
fn theory_rpc_preserves_claims_mappings_and_rejected_state() {
    let program = concat!(
        "module app;\n",
        include_str!("../../../vcs/specs/L3-extended/theory_interop/004_theory_interop_protocol.vr"),
    );
    let module = compile_from_archive(program);
    let main = module.find_function_by_name("app.main").unwrap();
    let mut vm = Interpreter::try_new_validated(Arc::new(module)).unwrap();
    vm.run_global_ctors().unwrap();
    vm.execute_function(main).unwrap();
}

#[test]
fn inferred_factory_result_keeps_the_selected_owner_after_slice_temporaries_expire() {
    // The temporary operands have no lexical type at the later call to get.
    // Each instantiation must retain its own element, including after shadowing.
    let module = compile_from_archive(r#"
        module app;
        mount core.math.gpu.{ComputeDevice, CPUDevice};
        mount core.math.tensor.DynTensor;
        public fn main() -> Int {
            provide ComputeDevice = CPUDevice;
            let a = DynTensor<Float>.from_slice(&[2.5, -1.25], &[2]);
            assert(a.get(&[1]) == -1.25);
            let a = DynTensor<Float32>.from_slice(&[3.5 as Float32], &[1]);
            assert(a.get(&[0]) == 3.5 as Float32);
            73
        }
    "#);
    assert_eq!(execute_main(module), 73);
}

#[test]
fn a_list_method_does_not_mount_a_same_named_transitive_module() {
    // T5814: as_slice reaches an auxiliary owner whose submodule is
    // named push. A bare method seed must not declare that module's
    // constants in the client or force their bodies into the executable.
    let list = compile_from_archive(r#"
        module app;
        fn main() -> Int {
            let mut values: List<Float> = List.new();
            values.push(7.0);
            values.as_slice().len() as Int
        }
    "#);
    assert!(list.find_function_by_name("core.net.h3.push.PUSH_STREAM_TYPE").is_none());
    assert_eq!(execute_main(list), 1);

    // A real import must still select and execute the declaration.
    let explicit = r#"
        module app;
        mount core.net.h3.push.PUSH_STREAM_TYPE;
        fn main() -> Int { PUSH_STREAM_TYPE as Int }
    "#;
    assert_eq!(execute_from_archive(explicit), 1);
}

#[test]
fn a_list_owns_its_transferred_cancellation_registration() {
    let source = r#"
        module app;
        mount core.async.cancellation.{CancellationToken, Registration};
        mount core.sync.atomic.{AtomicInt, MemoryOrdering};
        static OBSERVED: AtomicInt = AtomicInt.new(0);
        fn retain(regs: &mut List<Registration>, token: &CancellationToken) {
            let reg = token.register(|| { let _ = OBSERVED.fetch_add(1, MemoryOrdering.AcqRel); });
            regs.push(reg);
        }
        fn main() -> Int {
            let token = CancellationToken.new();
            let mut regs: List<Registration> = [];
            retain(&mut regs, &token);
            token.cancel();
            token.cancel();
            assert_eq(OBSERVED.load(MemoryOrdering.Acquire), 1);
            73
        }
    "#;
    assert_eq!(execute_from_archive(source), 73);
}

#[test]
fn bounded_channel_preserves_payloads_and_destroys_generic_endpoints() {
    let source = r#"
        module app;
        mount core.async.channel.{Sender, Receiver, bounded};
        mount core.time.duration.Duration;
        fn main() -> Int {
            let (sender, mut receiver): (Sender<Int>, Receiver<Int>) = bounded<Int>(1);
            if sender.send_timeout(13, Duration.zero()).is_err() { return 1; }
            let full = match sender.send_timeout(17, Duration.from_millis(3)) {
                Result.Err(e) => e.0,
                Result.Ok(()) => {return 2;}
            };
            let first = receiver.try_recv().unwrap();
            receiver.close();
            let closed = match sender.send_timeout(19, Duration.zero()) {
                Result.Err(e) => e.0,
                Result.Ok(()) => {return 3;}
            };
            assert(first == 13, "queue payload lost");
            assert(full == 17, "timed-out payload lost");
            assert(closed == 19, "disconnected payload lost");
            first * 10000 + full * 100 + closed
        }
    "#;
    assert_eq!(execute_from_archive(source), 13 * 10000 + 17 * 100 + 19);
}

#[test]
fn returning_a_lock_guard_holds_and_releases_one_acquisition() {
    let source = r#"
        module app;
        mount core.sync.rwlock.{RwLock, RwLockReadGuard, RwLockWriteGuard};
        mount core.sync.mutex.{Mutex, MutexGuard, LockResult, TryLockResult};
        mount core.base.result.Result;
        fn main() -> Int {
            let lock = RwLock.new(17);
            {
                let held = lock.read().unwrap();
                if lock.try_write().is_ok() { return 1; }
                if *held != 17 { return 2; }
            }
            {
                let held = lock.try_write().unwrap();
                if lock.try_read().is_ok() { return 3; }
                if *held != 17 { return 4; }
            }
            let mutex = Mutex.new(25);
            {
                let held = mutex.lock().unwrap();
                if mutex.try_lock().is_ok() { return 5; }
                if *held != 25 { return 6; }
            }
            let read = lock.try_read().unwrap();
            let exclusive = mutex.try_lock().unwrap();
            *read + *exclusive
        }
    "#;
    assert_eq!(execute_from_archive(source), 42);
}

#[test]
fn explicit_and_propagated_returns_release_inferred_lock_guards() {
    let source = r#"
        module app;
        mount core.sync.rwlock.RwLock;
        mount core.sync.mutex.Mutex;
        fn early(lock: &RwLock<Int>, active: Bool) -> Bool {
            let guard = lock.write().unwrap();
            if !active { return false; }
            true
        }
        fn require_active(active: Bool) -> Result<Int, Int> {
            if active { Result.Ok(17) } else { Result.Err(7) }
        }
        fn guarded(lock: &Mutex<Int>, active: Bool) -> Result<Int, Int> {
            let guard = lock.lock().unwrap();
            let value = require_active(active)?;
            Result.Ok(value)
        }
        fn main() -> Int {
            let write = RwLock.new(17);
            let mutex = Mutex.new(25);
            assert(!early(&write, false), "expected early return");
            {
                let read = write.try_read().unwrap();
                assert_eq(*read, 17);
            }
            assert(guarded(&mutex, false).is_err(), "expected residual return");
            {
                let exclusive = mutex.try_lock().unwrap();
                assert_eq(*exclusive, 25);
            }
            guarded(&mutex, true).unwrap()
        }
    "#;
    assert_eq!(execute_from_archive(source), 17);
}

#[test]
fn weft_overload_sends_the_complete_http_response() {
    use verum_common::runtime_diagnostics::AsyncTaskStatus;

    let source = concat!("module app;\n", include_str!("fixtures/weft_overload.vr"));
    let module = compile_from_archive(source);
    let main = module.find_function_by_name("app.main").unwrap();
    let mut vm = Interpreter::try_new_validated(Arc::new(module)).unwrap();
    vm.run_global_ctors().unwrap();
    vm.state.tasks.enable_diagnostics(8).unwrap();
    let result = vm.execute_function(main);
    // A detached fault may leave the client waiting. Report the writer's
    // actual failure before the enclosing read's budget exhaustion.
    let tasks = vm.state.tasks.diagnostics_report().unwrap();
    assert_eq!(tasks.omitted_tasks, 0, "{tasks:?}");
    assert!(!tasks.rows.is_empty(), "expected a detached response");
    for task in &tasks.rows {
        assert!(task.entered, "{task:?}");
        assert_eq!(task.status, AsyncTaskStatus::Completed, "{task:?}");
    }
    assert!(result.unwrap().is_unit());
}

#[test]
fn websocket_bind_shares_one_non_clone_handler_across_sessions() {
    use std::io::{BufRead, BufReader, Read, Write};
    use std::net::{TcpListener, TcpStream};
    use std::time::{Duration, Instant};

    let reservation = TcpListener::bind(("127.0.0.1", 0)).unwrap();
    let address = reservation.local_addr().unwrap();
    let source = include_str!("fixtures/weft_shared_handler.vr")
        .replace("TEST_PORT", &address.port().to_string());
    let module = compile_from_archive(&source);
    drop(reservation);
    let (done, result) = std::sync::mpsc::channel();
    let server = std::thread::spawn(move || {
        done.send(execute_main(module)).unwrap();
    });

    for sequence in [1, 2] {
        let deadline = Instant::now() + Duration::from_secs(10);
        let mut peer = loop {
            match TcpStream::connect(address) {
                Ok(peer) => break peer,
                Err(err) if err.kind() == std::io::ErrorKind::ConnectionRefused
                    && Instant::now() < deadline && !server.is_finished() =>
                {
                    std::thread::sleep(Duration::from_millis(10));
                }
                Err(err) => panic!("connection {sequence} failed: {err}"),
            }
        };
        peer.set_read_timeout(Some(Duration::from_secs(10))).unwrap();
        peer.write_all(b"GET /session HTTP/1.1\r\nHost: localhost\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Version: 13\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\n\r\n").unwrap();
        let mut response = BufReader::new(peer);
        let mut headers = String::new();
        loop {
            let n = response.read_line(&mut headers).unwrap();
            assert!(n > 0 && headers.len() < 16_384, "incomplete handshake");
            if headers.ends_with("\r\n\r\n") { break; }
        }
        assert!(headers.starts_with("HTTP/1.1 101 Switching Protocols\r\n"));
        assert!(headers.contains("\r\nSec-WebSocket-Accept: s3pPLMBiTxaQ9kYGzzhZRbK+xOo=\r\n"));
        let mut frame = [0; 3];
        response.read_exact(&mut frame).unwrap();
        assert_eq!(frame, [0x82, 1, sequence]);
    }
    assert_eq!(result.recv_timeout(Duration::from_secs(10)).unwrap(), 1);
    server.join().unwrap();
}

#[test]
fn rwlock_methods_preserve_the_declared_lock_result() {
    let source = r#"
        module app;
        mount core.sync.rwlock.{RwLock, RwLockReadGuard, RwLockWriteGuard};
        mount core.sync.mutex.LockResult;
        mount core.base.result.Result;
        fn main() -> Int {
            let first = RwLock.new(17);
            let second = RwLock.new(25);
            let read = match first.read() {
                Result.Ok(guard) => *guard, Result.Err(_) => -100,
            };
            let write = match second.write() {
                Result.Ok(guard) => *guard, Result.Err(_) => -100,
            };
            read + write
        }
    "#;
    assert_eq!(execute_from_archive(source), 42);
}

#[test]
fn supervisor_constructors_use_declared_ownership() {
    let source = r#"
        module app;
        mount core.runtime.supervisor.{SupervisorHandle, SupervisorConfig};
        fn main() -> Int {
            let root = SupervisorHandle.root(SupervisorConfig.one_for_one("root"));
            let child = SupervisorHandle.new(SupervisorConfig.rest_for_one("child"));
            if root.id().raw() != 0 { return 1; }
            if child.id().raw() == 0 { return 2; }
            87
        }
    "#;
    assert_eq!(execute_from_archive(source), 87);
}

#[test]
fn imported_future_constructor_retains_its_hidden_poll_signature() {
    use verum_vbc::{bytecode::decode_instructions, instruction::Instruction};

    // No source reference to the type, poll method, driver or protocol.
    let source = r#"
        module app;
        mount core.async.task.yield_now;
        async fn main() -> Int { yield_now().await; 23 }
    "#;
    let module = compile_from_archive(source);
    let main = module
        .get_function(module.find_function_by_name("app.main").unwrap())
        .unwrap();
    let poll = module
        .find_function_by_name("core.async.task.YieldNow.poll")
        .unwrap();
    let start = main.bytecode_offset as usize;
    let code = decode_instructions(&module.bytecode[start..start + main.bytecode_length as usize])
        .unwrap();
    assert!(code.iter().any(|op| match op {
        Instruction::Call { func_id, args, .. } => {
            module.resolved_function_id(*func_id) == poll && args.count == 2
        }
        _ => false,
    }));
    assert_eq!(execute_main(module), 23);

    // Model a hidden method and remove its remapped context witness.
    // Slot, body and ABI parameters alone must not authorize dispatch.
    let archive = selected_archive();
    let app = Parser::new(source).parse_module().unwrap();
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("app"));
    ArchiveCtxCache::new(&archive)
        .apply_lazy_with_types(&mut codegen, &app, &[])
        .unwrap();
    codegen.collect_unit_declarations(&[&app]).unwrap();
    codegen.resolve_pending_imports();
    let id = codegen
        .lookup_archive_function_name("core.async.task.YieldNow.poll")
        .unwrap();
    let ctx = codegen.ctx_mut();
    ctx.functions.retain(|_, info| info.id != id);
    let parameters = ctx.semantic_fn_params.get_mut(&id).unwrap();
    assert!(parameters[1].take().is_some());
    let error = codegen
        .compile_unit_items(&[&app], ItemFailurePolicy::Strict)
        .unwrap_err();
    assert!(
        error
            .to_string()
            .contains("has no callable poll declaration"),
        "{error}"
    );
}

#[test]
fn supervisor_acknowledges_each_child_generation_before_shutdown() {
    let source = r#"
        module app;
        mount core.runtime.supervisor.{SupervisorHandle, SupervisorConfig, ChildSpec, SupervisorError};
        mount core.async.future.Future;
        mount core.async.poll.Poll;
        mount core.async.task.yield_now;
        mount core.async.waker.Context;

        mount core.sync.atomic.{AtomicInt, MemoryOrdering};
        static POLLS: AtomicInt = AtomicInt.new(0);
        type Worker is { pending: Bool };
        implement Future for Worker {
            type Output = Int;
            fn poll(&mut self, cx: &mut Context) -> Poll<Int> {
                POLLS.fetch_add(1, MemoryOrdering.SeqCst);
                if self.pending {
                    self.pending = false;
                    cx.waker().wake_by_ref();
                    return Poll.Pending;
                }
                Poll.Ready(17)
            }
        }
        fn make_worker() -> Worker { Worker { pending: true } }

        // A yield lets another task run. It does not join that task or
        // guarantee that child_exited has already published the final state.
        async fn acknowledged(handle: &SupervisorHandle, expected: Int, budget: Int) -> Bool {
            let mut attempts = 0;
            while attempts < budget {
                yield_now().await;
                let status = handle.status();
                if status.child_count != 1 { return false; }
                if status.running_count == 0 {
                    return POLLS.load(MemoryOrdering.SeqCst) == expected;
                }
                attempts = attempts + 1;
            }
            false
        }

        type Blocked is { token: Int };
        implement Future for Blocked {
            type Output = Int;
            fn poll(&mut self, _cx: &mut Context) -> Poll<Int> { Poll.Pending }
        }
        fn make_blocked() -> Blocked { Blocked { token: 0 } }

        async fn main() -> Int {
            let supervisor = SupervisorHandle.new(SupervisorConfig.one_for_one("workers"));
            let child = supervisor.supervise<Worker, Int>(make_worker, ChildSpec.temporary("test")).await.unwrap();
            assert(acknowledged(&supervisor, 2, 64).await, "first generation did not finish");
            assert_eq(POLLS.load(MemoryOrdering.SeqCst), 2);
            let status = supervisor.status();
            assert_eq(status.child_count, 1);
            assert_eq(status.running_count, 0);
            assert(!acknowledged(&supervisor, 4, 2).await, "stale completion satisfied the restart");
            supervisor.restart(child).await.unwrap();
            assert(acknowledged(&supervisor, 4, 64).await, "second generation did not finish");
            assert_eq(supervisor.status().running_count, 0);
            assert_eq(POLLS.load(MemoryOrdering.SeqCst), 4);
            supervisor.terminate(child).await.unwrap();
            supervisor.terminate(child).await.unwrap();
            assert_eq(supervisor.status().running_count, 0);

            let other = SupervisorHandle.new(SupervisorConfig.one_for_one("blocked"));
            let pending = other.supervise<Blocked, Int>(make_blocked, ChildSpec.temporary("pending")).await.unwrap();
            assert(!acknowledged(&other, 4, 4).await, "a pending generation appeared complete");
            assert_eq(other.status().running_count, 1);
            other.terminate(pending).await.unwrap();
            assert_eq(other.status().running_count, 0);
            other.shutdown().await.unwrap();

            supervisor.shutdown().await.unwrap();
            supervisor.shutdown().await.unwrap();
            assert(!supervisor.status().is_running, "shutdown must close admission");
            match supervisor.supervise<Worker, Int>(make_worker, ChildSpec.temporary("late")).await {
                Result.Err(SupervisorError.ShuttingDown) => supervisor.status().child_count,
                _ => -1,
            }
        }
    "#;
    assert_eq!(execute_from_archive(source), 1);
}

#[test]
fn owned_and_borrowed_smart_pointers_reach_their_payload() {
    let source = r#"
        module app;
        mount core.base.memory.{Heap, Shared};
        type Pair is { first: Int, second: Int };
        fn borrowed(owner: &Shared<Pair>) -> Int { owner.first * 100 + owner.second }
        fn owned(owner: Shared<Pair>) -> Int { owner.first * 100 + owner.second }
        fn borrowed_heap(owner: &Heap<Pair>) -> Int { owner.first * 100 + owner.second }
        fn owned_heap(owner: Heap<Pair>) -> Int { owner.first * 100 + owner.second }
        fn main() -> Int {
            let owner: Shared<Pair> = Shared.new(Pair { first: 13, second: 17 });
            assert_eq(borrowed(&owner), 1317);
            assert_eq(owned(owner), 1317);
            let heap: Heap<Pair> = Heap.new(Pair { first: 13, second: 17 });
            assert_eq(borrowed_heap(&heap), 1317);
            owned_heap(heap)
        }
    "#;
    assert_eq!(execute_from_archive(source), 1317);
}

#[cfg(unix)]
#[test]
fn cancelled_accept_preserves_the_pending_unix_connection() {
    let directory = tempfile::tempdir_in("/tmp").unwrap();
    let socket = directory.path().join("server.sock");
    let source = r#"
        module app;
        mount core.net.unix.{UnixListener, UnixStream};
        mount core.async.cancellation.CancellationToken;
        async fn main() -> Int {
            let path: Text = "__SOCKET_PATH__".into();
            let listener = match UnixListener.bind(&path) { Result.Ok(v) => v, Result.Err(_) => {return 1;} };
            let client = match UnixStream.connect(&path) { Result.Ok(v) => v, Result.Err(_) => {return 2;} };
            let token = CancellationToken.new();
            token.cancel();
            if listener.accept_cancellable(&token).await.is_ok() { return 3; }
            let (server, peer) = match listener.accept_async().await { Result.Ok(v) => v, Result.Err(_) => {return 4;} };
            if peer.is_some() || client.peer_addr().is_none() || server.peer_addr().is_some() { return 5; }
            85
        }
    "#;
    assert_eq!(execute_from_archive(&source.replace("__SOCKET_PATH__", socket.to_str().unwrap())), 85);
}

#[test]
fn cancellation_observers_see_publication_and_linked_children() {
    let source = r#"
        module app;
        mount core.async.cancellation.{CancellationToken, CancelReason};
        fn main() -> Int {
            let parent = CancellationToken.new();
            let before = parent.child_source();
            let observed_parent = parent.clone();
            let mark = CancellationToken.new();
            let callback_mark = mark.clone();
            let registration = parent.register(move || {
                if observed_parent.is_cancelled() { callback_mark.cancel(); }
            });
            parent.cancel();
            if !mark.is_cancelled() || !before.is_cancelled() { return 1; }
            let after = parent.child_source();
            if !after.is_cancelled() { return 2; }
            match before.token().reason() {
                Maybe.Some(CancelReason.ParentCancelled) => 81,
                _ => 3,
            }
        }
    "#;
    assert_eq!(execute_from_archive(source), 81);
}

#[test]
fn cancelled_accept_preserves_the_pending_tcp_connection() {
    let source = r#"
        module app;
        mount core.net.tcp.{TcpListener, TcpStream};
        mount core.net.addr.{Ipv4Addr, SocketAddrV4, SocketAddr};
        mount core.async.cancellation.CancellationToken;
        async fn main() -> Int {
            let listener = TcpListener.bind(SocketAddr.V4(SocketAddrV4.new(Ipv4Addr.localhost(), 0))).unwrap();
            let bound = listener.local_addr().unwrap();
            let client = TcpStream.connect(bound).unwrap();
            let token = CancellationToken.new();
            token.cancel();
            let refused = listener.accept_cancellable(&token).await;
            if refused.is_ok() { return 1; }
            let (server, _) = listener.accept_async().await.unwrap();
            if client.peer_addr().unwrap().port() != bound.port() { return 2; }
            if server.peer_addr().unwrap().port() != client.local_addr().unwrap().port() { return 3; }
            83
        }
    "#;
    assert_eq!(execute_from_archive(source), 83);
}

#[test]
fn an_empty_tcp_accept_can_be_polled_and_then_selected() {
    let source = r#"
        module app;
        mount core.net.tcp.{TcpListener, TcpStream};
        mount core.net.addr.{Ipv4Addr, SocketAddrV4, SocketAddr};
        mount core.async.cancellation.CancellationToken;
        mount core.async.future.Future;
        mount core.async.waker.{Context, noop_waker};

        async fn main() -> Int {
            let listener = TcpListener.bind(SocketAddr.V4(SocketAddrV4.new(Ipv4Addr.localhost(), 0))).unwrap();
            let bound = listener.local_addr().unwrap();
            let token = CancellationToken.new();
            let mut accepting = listener.accept_future();
            let mut cancelling = token.cancelled();
            let waker = noop_waker();
            let mut cx = Context.from_waker(&waker);
            assert(accepting.poll(&mut cx).is_pending(), "empty listener must yield");
            assert(cancelling.poll(&mut cx).is_pending(), "uncancelled token must yield");
            let client = TcpStream.connect(bound).unwrap();
            let accepted = select biased {
                result = accepting.await => result.unwrap(),
                _ = cancelling.await => panic("unexpected cancellation"),
            };
            assert(accepted.1.port() == client.local_addr().unwrap().port());
            token.cancel();
            assert(listener.accept_cancellable(&token).await.is_err());
            73
        }
    "#;
    assert_eq!(execute_from_archive(source), 73);
}

#[test]
fn sqlite_snapshot_checks_execute_from_the_published_archive() {
    let source = r#"
        module app;
        mount core.database.sqlite.native.l1_pager.snapshot.{SnapshotError, snapshot_new, ensure_fresh};
        fn main() -> Int {
            let snapshot = snapshot_new(11, 0, 0);
            let fresh = match ensure_fresh(&snapshot, 11) {
                Result.Ok(_) => 5,
                Result.Err(_) => 0,
            };
            let stale = match ensure_fresh(&snapshot, 19) {
                Result.Err(error) => match error {
                    SnapshotError.Stale(now, old) => now - old,
                    _ => 0,
                },
                Result.Ok(_) => 0,
            };
            fresh + stale
        }
    "#;
    assert_eq!(execute_from_archive(source), 13);
}

#[cfg(unix)]
#[test]
fn shell_child_polls_both_pipes_and_consumes_its_exit_status() {
    let source = r#"
        module app;
        mount core.io.process.{Command, Child, ExitStatus, Stdio};
        fn main() -> Int {
            let mut command = Command.new(Text.from("/bin/sh"));
            command.arg(Text.from("-c"));
            command.arg(Text.from("printf A; printf B >&2; exit 7"));
            command.stdout(Stdio.Piped);
            command.stderr(Stdio.Piped);
            let mut child = command.spawn().unwrap();
            let mut output = 0;
            let mut errors = 0;
            let mut code = -1;
            let mut polls = 0;
            while polls < 100000 {
                polls = polls + 1;
                if code < 0 {
                    if let Maybe.Some(status) = child.try_wait().unwrap() { code = status.code(); }
                }
                if let Maybe.Some(bytes) = child.read_stdout_ready(16).unwrap() {
                    for byte in bytes { output = output * 256 + byte as Int; }
                }
                if let Maybe.Some(bytes) = child.read_stderr_ready(16).unwrap() {
                    for byte in bytes { errors = errors * 256 + byte as Int; }
                }
                if code >= 0 && child.output_is_closed() {
                    return code * 65536 + output * 256 + errors;
                }
            }
            child.close_output();
            if code < 0 { let _ = child.kill(); let _ = child.wait(); }
            -1
        }
    "#;
    assert_eq!(execute_from_archive(source), 7 * 65536 + 65 * 256 + 66);
}

fn execute_from_archive(source: &str) -> i64 {
    execute_main(compile_from_archive(source))
}

fn execute_main(module: verum_vbc::module::VbcModule) -> i64 {
    let main = module.find_function_by_name("app.main").unwrap();
    let mut vm = Interpreter::try_new_validated(Arc::new(module)).unwrap();
    vm.run_global_ctors().unwrap();
    vm.execute_function(main).unwrap().try_as_i64().expect("integer result")
}

#[test]
fn imported_hasher_defaults_preserve_user_dispatch_before_and_after_serialization() {
    // T6624. Leave both write and write_int inherited. Hashing the UTF-8
    // bytes c3 a9 00 7a e9 9b aa twice must reach the user's write_byte,
    // including through a generic caller and a protocol-typed sink.
    let source = r#"
        module app;
        mount core.base.protocols.{Hash, Hasher};

        type DefaultHasher is { state: Int };
        implement Hasher for DefaultHasher {
            fn write_byte(&mut self, byte: Byte) {
                self.state = (self.state * 257 + (byte as Int)) % 65521;
            }
            fn finish(&self) -> Int { self.state + 73 }
        }

        fn feed<T: Hash>(input: &T, sink: &mut Hasher) { input.hash(sink); }
        fn main() -> Int {
            let mut h = DefaultHasher { state: 17 };
            let input: Text = "é\0z雪";
            input.hash(&mut h);
            let first = h.state;
            let finished = h.finish();
            feed(&input, &mut h);
            if first != 27748 { return -1; }
            if finished != 27821 { return -2; }
            if h.state != 58782 { return -3; }
            h.finish()
        }
    "#;
    // Like CompilationPipeline::seed_codegen_sources, register executable
    // defaults from the SDK after loading its archive and before the local
    // declarations. A frozen run can select the matching SDK source root.
    let companion = match std::env::var_os("VERUM_TEST_SOURCE_ROOT") {
        Some(root) => std::fs::read_to_string(
            std::path::PathBuf::from(root).join("base/protocols.vr"),
        )
        .expect("read the frozen SDK protocol source"),
        None => verum_compiler::embedded_stdlib::get_embedded_stdlib()
            .and_then(|sdk| sdk.get_file("base/protocols.vr"))
            .expect("embedded SDK source or VERUM_TEST_SOURCE_ROOT")
            .to_owned(),
    };
    for name in ["DefaultHasher", "ProbeHasher"] {
        let module = archive_client::compile_from_archive_with_seed(
            &source.replace("DefaultHasher", name),
            |codegen| {
                let file = codegen
                    .selected_protocol_source_file("core.base.protocols.Hasher")
                    .expect("selected archived protocol declaration");
                let protocols = verum_fast_parser::FastParser::new()
                    .parse_module_str(&companion, file)
                    .expect("parse SDK protocol definitions");
                codegen.collect_protocol_definitions(&protocols);
            },
        );
        let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
        assert_eq!(execute_main(module), 58_855, "direct {name}");
        let decoded = verum_vbc::deserialize::deserialize_module(&wire).unwrap();
        assert_eq!(execute_main(decoded), 58_855, "deserialized {name}");
    }

    // A signature-only archive cannot supply an executable default. In
    // particular, the unrelated stdlib namesake cannot fill the missing slot.
    let module = compile_from_archive(source);
    let main = module.find_function_by_name("app.main").unwrap();
    let mut vm = Interpreter::try_new_validated(Arc::new(module)).unwrap();
    vm.run_global_ctors().unwrap();
    let error = vm.execute_function(main).expect_err("missing protocol default");
    assert!(
        matches!(&error, verum_vbc::interpreter::InterpreterError::InvalidBytecode { message, .. }
            if message.contains("no implementation of declared protocol member `core.base.protocols.Hasher.write`")),
        "{error:?}"
    );
}

#[test]
fn composed_simplex_actions_execute_from_the_published_archive() {
    let source = r#"
        module app;
        mount core.math.simplicial.Simplex;
        mount core.math.infinity_category.{FunctorAction, compose_functors, identity_functor, functor_action};
        mount core.math.examples.{PointSimplicialSet, IdentityInfinityFunctor};

        fn main() -> Int {
            // A simplex in the point has only vertex zero at every dimension.
            let s = Simplex.at_vertex(2, 0);
            assert(s.is_at_vertex(0));
            let add: FunctorAction<PointSimplicialSet, PointSimplicialSet> =
                FunctorAction.from_map(|x: &Simplex| Simplex.at_vertex(x.dimension() + 1, 0));
            let twice: FunctorAction<PointSimplicialSet, PointSimplicialSet> =
                FunctorAction.from_map(|x: &Simplex| Simplex.at_vertex(x.dimension() * 2, 0));
            let lifted = functor_action<PointSimplicialSet, PointSimplicialSet, IdentityInfinityFunctor>();
            assert(lifted.preserves_faces(&s, 0));
            assert(lifted.preserves_degeneracies(&s, 0));
            // At a point, adding one commutes with both dimension shifts.
            // Doubling does not. Both maps stay inside the chosen point.
            assert(add.preserves_faces(&s, 0));
            assert(add.preserves_degeneracies(&s, 0));
            assert(!twice.preserves_faces(&s, 0));
            assert(!twice.preserves_degeneracies(&s, 0));
            let identity = identity_functor<PointSimplicialSet>();
            assert_eq(identity.apply(&s).dimension(), 2);
            compose_functors(twice, add).apply(&s).dimension()
        }
    "#;
    assert_eq!(execute_from_archive(source), 6);
}

#[test]
fn archived_function_ids_are_unique_within_each_module() {
    let archive = selected_archive();
    assert!(!archive.index.is_empty());
    for (index, entry) in archive.index.iter().enumerate() {
        let module = archive.load_module_by_index(index).unwrap();
        let mut owners = std::collections::HashMap::with_capacity(module.functions.len());
        for function in &module.functions {
            let name = module.get_string(function.name).expect("function name");
            if let Some(previous) = owners.insert(function.id, name) {
                panic!("{} assigns {:?} to both {previous} and {name}", entry.name, function.id);
            }
            let end = u64::from(function.bytecode_offset) + u64::from(function.bytecode_length);
            assert!(end <= module.bytecode.len() as u64, "{} has an invalid body range for {name}", entry.name);
        }
    }
}

#[cfg(target_os = "macos")]
#[test]
fn darwin_path_slices_refuse_truncation_before_opening_a_file() {
    let source = r#"
        module app;
        mount core.sys.darwin.libsystem.{safe_open, safe_close, O_RDONLY};
        fn main() -> Int {
            let embedded: [Byte; 3] = [47, 0, 97];
            let overlong: [Byte; 4096] = [97 as Byte; 4096];
            let nul_terminated: [Byte; 2] = [47, 0];
            assert_eq(safe_open(&embedded[..], O_RDONLY, 0).unwrap_err().code, 22);
            assert_eq(safe_open(&overlong[..], O_RDONLY, 0).unwrap_err().code, 63);
            safe_close(safe_open(&nul_terminated[..], O_RDONLY, 0).unwrap()).unwrap();
            1
        }
    "#;
    assert_eq!(execute_from_archive(source), 1);
}

#[cfg(target_os = "macos")]
#[test]
fn watcher_reports_the_registered_file_and_removes_it() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("observed file");
    std::fs::write(&file, []).unwrap();
    let source = r#"
        module app;
        mount core.sys.fs_watch.{FsWatcher, FsEventKind};
        mount core.sys.darwin.libsystem.{safe_open, safe_close, safe_ftruncate, O_RDWR};
        fn main() -> Int {
            let path: Text = FILE_NAME;
            let mut watcher = FsWatcher.new().unwrap();
            watcher.add(&path).unwrap();
            assert_eq(watcher.wait(0).unwrap().len(), 0);
            let writer = safe_open(path.as_bytes(), O_RDWR, 0).unwrap();
            safe_ftruncate(writer, 7).unwrap();
            let events = watcher.wait(1000).unwrap();
            assert_eq(events.len(), 1);
            assert_eq(events[0].path, path);
            match events[0].kind { FsEventKind.Modified => {}, _ => panic("expected modification") }
            watcher.remove(&path).unwrap();
            safe_ftruncate(writer, 15).unwrap();
            safe_close(writer).unwrap();
            watcher.wait(0).unwrap().len()
        }
    "#.replace("FILE_NAME", &format!("{:?}", file.to_str().unwrap()));
    assert_eq!(execute_from_archive(&source), 0);
    assert_eq!(std::fs::metadata(file).unwrap().len(), 15);
}

#[test]
fn archived_select_preserves_both_channel_receiver_witnesses() {
    let source = r#"
        module app;
        mount core.async.channel.{Sender, Receiver, RecvFut, bounded};
        mount core.async.select.{Either, select_either};

        async fn choose(ready_left: Bool) -> Int {
            let (left_tx, mut left_rx): (Sender<Byte>, Receiver<Byte>) = bounded<Byte>(1);
            let (right_tx, mut right_rx): (Sender<Int>, Receiver<Int>) = bounded<Int>(1);
            if ready_left {
                left_tx.try_send(31 as Byte).unwrap();
            } else {
                right_tx.try_send(73).unwrap();
            }
            match select_either<Maybe<Byte>, Maybe<Int>, RecvFut<Byte>, RecvFut<Int>>(
                left_rx.recv_fut(), right_rx.recv_fut()
            ).await {
                Either.Left(Maybe.Some(value)) => value as Int,
                Either.Right(Maybe.Some(value)) => value,
                _ => -1,
            }
        }

        async fn main() -> Int {
            let first = choose(true).await;
            let second = choose(false).await;
            first * 100 + second
        }
    "#;
    assert_eq!(execute_from_archive(source), 3173);
}

#[test]
fn pool_methods_pass_the_session_declaration_to_the_error_mapping_call() {
    use verum_vbc::{
        bytecode::decode_instructions,
        instruction::Instruction,
        types::{TypeId, TypeRef},
    };

    let source = r#"
        module app;
        mount core.database.common.error.DbError;
        mount core.database.common.pool_impl.{ConnectionPool, PoolConfig};
        type Failure is Database(DbError);
        type Reader is { pool: ConnectionPool<Int> };
        implement Reader {
            fn open(limits: PoolConfig) -> Result<Reader, Failure> {
                let factory = || -> Result<Int, DbError> { Result.Ok(17) };
                let pool = ConnectionPool.launch(limits, factory).map_err(|error| Failure.Database(error))?;
                Result.Ok(Reader { pool })
            }
            fn checkout(&self) -> Result<Int, Failure> {
                let mut loan = self.pool.acquire().map_err(|error| Failure.Database(error))?;
                Result.Ok(*loan.conn_mut())
            }
        }
    "#;
    let module = compile_from_archive(source);

    const MAPPER: &str = "core.base.result.Result.map_err";
    let declared_name = |id| {
        let ty = module.get_type(id).expect("declared witness");
        let owner = verum_vbc::module::declaration_origin(&module.name, ty.origin_module, |name| {
            module.get_string(name)
        })
        .unwrap();
        verum_vbc::module::qualify_module_name(owner, module.get_string(ty.name).unwrap())
    };
    for (caller, container) in [
        (
            "app.Reader.checkout",
            "core.database.common.pool_impl.PooledConnection",
        ),
        (
            "app.Reader.open",
            "core.database.common.pool_impl.ConnectionPool",
        ),
    ] {
        let function = module
            .get_function(module.find_function_by_name(caller).expect(caller))
            .unwrap();
        let start = function.bytecode_offset as usize;
        let code =
            decode_instructions(&module.bytecode[start..start + function.bytecode_length as usize])
                .unwrap();
        let mut calls = 0;
        for (pc, op) in code.iter().enumerate() {
            let Instruction::CallM {
                method_id, args, ..
            } = op
            else {
                continue;
            };
            let selector = verum_vbc::types::StringId(*method_id);
            let name = module.get_string(selector).expect("method selector");
            if name.rsplit('.').next() != Some("map_err") {
                continue;
            }
            assert_eq!(name, MAPPER, "{caller}");
            calls += 1;
            let Some(Instruction::SetCallWitness { type_args }) =
                pc.checked_sub(1).map(|prev| &code[prev])
            else {
                panic!("{caller}: missing witnesses immediately before {name}")
            };
            assert_eq!(args.count, 1, "{caller}: Result.map_err takes one closure");
            let [
                TypeRef::Instantiated { base, args },
                TypeRef::Concrete(error),
                TypeRef::Concrete(failure),
                TypeRef::Function {
                    is_async: false,
                    params,
                    return_type,
                    contexts,
                },
            ] = type_args.as_slice()
            else {
                panic!("{caller}: incomplete mapping witnesses: {type_args:?}");
            };
            assert_eq!(declared_name(*base), container);
            assert_eq!(args.as_slice(), &[TypeRef::Concrete(TypeId::INT)]);
            assert_eq!(declared_name(*error), "core.database.common.error.DbError");
            assert_eq!(declared_name(*failure), "app.Failure");
            assert_eq!(params.as_slice(), &[TypeRef::Concrete(*error)]);
            assert_eq!(**return_type, TypeRef::Concrete(*failure));
            assert!(contexts.is_empty());
        }
        assert_eq!(calls, 1, "{caller} must map its one database result");
    }
}

#[test]
fn a_generic_guard_extracted_by_match_is_destroyed_on_early_return() {
    let source = r#"
        module app;
        mount core.sync.mutex.Mutex;
        type Payload<T> is { item: T };
        type Slot<Marker, T> is { marker: Marker, gate: Mutex<Payload<T>> };
        implement<Marker, T> Slot<Marker, T> {
            fn checkout(&self) -> Bool {
                loop {
                    let guard = match self.gate.lock() {
                        Result.Ok(held) => held,
                        Result.Err(_) => { return false; }
                    };
                    return true;
                }
            }
        }
        fn main() -> Int {
            let slot: Slot<Bool, Int> = Slot { marker: false, gate: Mutex.new(Payload { item: 17 }) };
            if slot.checkout() && slot.gate.try_lock().is_ok() { 17 } else { 0 }
        }
    "#;
    assert_eq!(execute_from_archive(source), 17);
}

fn scalar_conversion_targets<'a>(
    module: &'a verum_vbc::VbcModule,
    caller: &str,
) -> verum_common::List<&'a str> {
    use verum_vbc::{FunctionId, Instruction, StringId};

    let id = module
        .find_function_by_name(&format!("app.{caller}"))
        .unwrap();
    let function = module.get_function(id).unwrap();
    let start = function.bytecode_offset as usize;
    let end = start + function.bytecode_length as usize;
    verum_vbc::bytecode::decode_instructions(&module.bytecode[start..end])
        .unwrap()
        .iter()
        .filter_map(|op| match op {
            Instruction::CallM { method_id, .. } => module.get_string(StringId(*method_id)),
            Instruction::Call { func_id, .. } | Instruction::CallG { func_id, .. } => module
                .get_function(FunctionId(*func_id))
                .and_then(|f| module.get_string(f.name)),
            _ => None,
        })
        .filter(|name| name.ends_with("to_be_bytes") || name.ends_with("from_be_bytes"))
        .collect()
}

#[test]
fn numeric_archive_methods_preserve_their_declared_return_storage() {
    let module = compile_from_archive(
        r#"
        module app;
        mount core.collections.list.List;

        fn signed(value: ISize) -> List<Byte> { value.to_be_bytes() }
        fn unsigned(value: USize) -> List<Byte> { value.to_be_bytes() }
        fn fixed(value: Int64) -> [Byte; 8] { value.to_be_bytes() }

        fn main() -> Int {
            let mut first = signed(-2 as ISize);
            let mut second = unsigned(1 as USize);
            let third = fixed(-2 as Int64);
            assert(first.len() == 8 && second.len() == 8 && third.len() == 8);
            assert((first[0] as Int) == 255 && (first[7] as Int) == 254);
            assert((second[0] as Int) == 0 && (second[7] as Int) == 1);
            assert((third[0] as Int) == 255 && (third[7] as Int) == 254);
            first.push(99);
            second.push(42);
            assert(first.len() == 9 && second.len() == 9);
            (first[8] as Int) + (second[8] as Int)
        }
    "#,
    );
    for (caller, owner) in [
        ("signed", "ISize"),
        ("unsigned", "USize"),
        ("fixed", "Int64"),
    ] {
        let expected = format!("core.base.primitives.{owner}.to_be_bytes");
        assert_eq!(
            scalar_conversion_targets(&module, caller).as_slice(),
            &[expected.as_str()]
        );
    }
    let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
    assert_eq!(execute_main(module), 141);
    let decoded = verum_vbc::deserialize::deserialize_module(&wire).unwrap();
    assert_eq!(execute_main(decoded), 141);
}

#[test]
fn scalar_static_calls_keep_their_archive_method_owners() {
    let source = r#"
        module app;
        mount core.collections.list.List;

        fn main() -> Int {
            let first: List<Byte> = ISize.to_be_bytes(-2 as ISize);
            let second: List<Byte> = USize.to_be_bytes(1 as USize);
            let third: [Byte; 8] = Int.to_be_bytes(-2);
            let fourth: [Byte; 8] = UInt64.to_be_bytes(1 as UInt64);
            assert((ISize.from_be_bytes(first) as Int) == -2);
            assert((USize.from_be_bytes(second) as Int) == 1);
            assert(Int.from_be_bytes(third) == -2);
            assert((UInt64.from_be_bytes(fourth) as Int) == 1);
            42
        }
    "#;
    let module = compile_from_archive(source);
    // A fixed array and a List can expose the same eight bytes. Check which
    // decoder the compiler actually selected as well as the returned values.
    assert_eq!(
        scalar_conversion_targets(&module, "main").as_slice(),
        &[
            "core.base.primitives.ISize.to_be_bytes",
            "core.base.primitives.USize.to_be_bytes",
            "core.base.primitives.Int.to_be_bytes",
            "core.base.primitives.UInt64.to_be_bytes",
            "core.base.primitives.ISize.from_be_bytes",
            "core.base.primitives.USize.from_be_bytes",
            "core.base.primitives.Int.from_be_bytes",
            "core.base.primitives.UInt64.from_be_bytes",
        ]
    );
    assert_eq!(execute_main(module), 42);
}

#[test]
fn write_future_handles_tcp_await_direct_poll_short_writes_empty_and_write_zero() {
    let source = r#"
        module app;
        mount core.async.future.Future;
        mount core.async.io_protocols.{AsyncWrite, WriteFuture};
        mount core.async.poll.Poll;
        mount core.async.waker.{Context, noop_waker};
        mount core.collections.list.List;
        mount core.io.protocols.{IoErrorKind, IoResult};
        mount core.net.addr.{Ipv4Addr, SocketAddr, SocketAddrV4};
        mount core.net.tcp.{TcpListener, TcpStream};

        type ChunkWriter is {
            max_chunk: Int,
            received: List<Byte>,
            calls: Int,
        };

        implement AsyncWrite for ChunkWriter {
            fn poll_write(&mut self, _cx: &mut Context, buf: List<Byte>) -> Poll<IoResult<Int>> {
                self.calls = self.calls + 1;
                let n = if buf.len() > self.max_chunk { self.max_chunk } else { buf.len() };
                let mut i = 0;
                while i < n {
                    self.received.push(buf[i]);
                    i = i + 1;
                }
                Poll.Ready(Result.Ok(n))
            }
            fn poll_flush(&mut self, _cx: &mut Context) -> Poll<IoResult<()>> { Poll.Ready(Result.Ok(())) }
            fn poll_shutdown(&mut self, _cx: &mut Context) -> Poll<IoResult<()>> { Poll.Ready(Result.Ok(())) }
        }

        type ZeroWriter is {};
        implement AsyncWrite for ZeroWriter {
            fn poll_write(&mut self, _cx: &mut Context, _buf: List<Byte>) -> Poll<IoResult<Int>> {
                Poll.Ready(Result.Ok(0))
            }
            fn poll_flush(&mut self, _cx: &mut Context) -> Poll<IoResult<()>> { Poll.Ready(Result.Ok(())) }
            fn poll_shutdown(&mut self, _cx: &mut Context) -> Poll<IoResult<()>> { Poll.Ready(Result.Ok(())) }
        }

        async fn run_checks() -> Int {
            // 1. Direct polls: empty buffer resolves immediately to Ok(0).
            let waker = noop_waker();
            let mut cx = Context.from_waker(&waker);
            let mut empty_wf = WriteFuture.new(
                ChunkWriter { max_chunk: 2, received: [], calls: 0 },
                [],
            );
            let empty_res = match empty_wf.poll(&mut cx) {
                Poll.Ready(Result.Ok(n)) => n,
                _ => return -1,
            };
            if empty_res != 0 { return -2; }

            // 2. Direct polls: short writes (2 bytes/poll for 6 bytes -> Pending, Pending, Ready(6)).
            let mut short_wf = WriteFuture.new(
                ChunkWriter { max_chunk: 2, received: [], calls: 0 },
                "abcdef".into_bytes(),
            );
            if !(short_wf.poll(&mut cx) is Poll.Pending) { return -3; }
            if !(short_wf.poll(&mut cx) is Poll.Pending) { return -4; }
            let short_total = match short_wf.poll(&mut cx) {
                Poll.Ready(Result.Ok(n)) => n,
                _ => return -5,
            };
            if short_total != 6 { return -6; }

            // 3. Direct poll: zero write on non-empty buffer returns IoErrorKind.WriteZero.
            let mut zero_wf = WriteFuture.new(ZeroWriter {}, "x".into_bytes());
            let got_write_zero = match zero_wf.poll(&mut cx) {
                Poll.Ready(Result.Err(err)) => err.kind() is IoErrorKind.WriteZero,
                _ => false,
            };
            if !got_write_zero { return -7; }

            // 4. Awaited short-write WriteFuture drives to completion.
            let awaited_short = WriteFuture.new(
                ChunkWriter { max_chunk: 2, received: [], calls: 0 },
                "abcdef".into_bytes(),
            ).await.unwrap();
            if awaited_short != 6 { return -8; }

            // 5. Public TCP loopback awaiting WriteFuture<TcpStream> and verifying exact peer bytes.
            let listener = TcpListener.bind(SocketAddr.V4(SocketAddrV4.new(Ipv4Addr.localhost(), 0))).unwrap();
            let mut client = TcpStream.connect(listener.local_addr().unwrap()).unwrap();
            let (server, _) = listener.accept_async().await.unwrap();
            let msg = "abcdef";
            let write: WriteFuture<TcpStream> = WriteFuture.new(server, msg.into_bytes());
            let count = write.await.unwrap();
            if count != 6 { return -9; }
            let expected = "abcdef".into_bytes();
            let mut got: List<Byte> = [];
            while got.len() < 6 {
                let mut chunk: List<Byte> = List.with_capacity(16);
                let n = client.read_async(&mut chunk).await.unwrap();
                if n <= 0 { return -10; }
                for b in chunk { got.push(b); }
            }
            if got.len() != 6 { return -11; }
            let mut idx = 0;
            while idx < 6 {
                if got[idx] != expected[idx] { return -12; }
                idx = idx + 1;
            }
            73
        }

        async fn main() -> Int { run_checks().await }
    "#;
    assert_eq!(execute_from_archive(source), 73);
}

#[test]
fn inline_allocation_uses_the_relocated_result_without_mounting_the_intrinsic() {
    use verum_vbc::allocation_result::{AllocatingOperation, AllocationFailure, error_variant};
    use verum_vbc::{TypeId, TypeRef};
    // Mount only the *caller*. A direct import of cbgr_alloc could hide
    // a missing edge between the retained body and its error declaration.
    let module = compile_from_archive(r#"
        module app;
        mount core.base.memory.{AllocError, try_alloc};
        mount core.base.result.Result;
        fn main() -> Int {
            let invalid = match try_alloc(-13, 8) {
                Result.Err(AllocError.InvalidSize { size }) => size,
                _ => 0,
            };
            let refused = match try_alloc(19, 8) {
                Result.Err(AllocError.OutOfMemory { requested }) => requested,
                _ => 0,
            };
            if invalid == -13 && refused == 19 { 73 } else { 0 }
        }
    "#);
    let caller = module.functions.iter().find(|desc|
        module.get_string(desc.name) == Some("core.base.memory.try_alloc")
    ).expect("retained caller");
    let TypeRef::Instantiated { base: TypeId::RESULT, args } = &caller.return_type else {
        panic!("missing Result return signature")
    };
    let op = AllocatingOperation::Intrinsic("cbgr_alloc");
    for failure in [AllocationFailure::InvalidSize, AllocationFailure::OutOfMemory] {
        let (id, _) = error_variant(&module, op, failure).unwrap();
        assert_eq!(args.get(1), Some(&TypeRef::Concrete(id)));
    }
    let main = module.find_function_by_name("app.main").unwrap();
    let mut vm = Interpreter::try_new_validated(Arc::new(module)).unwrap();
    vm.run_global_ctors().unwrap();
    vm.state.cbgr_generation_counter = u64::from(verum_common::cbgr::GEN_MAX);
    assert_eq!(vm.execute_function(main).unwrap().try_as_i64(), Some(73));
}
