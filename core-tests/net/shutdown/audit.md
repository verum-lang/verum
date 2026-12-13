# `net/shutdown` audit

Module: `core/net/shutdown.vr` — Graceful-shutdown
primitives for any accept-loop service:

* `GracefulShutdown` controller — owns CancellationTokenSource +
  AtomicU64 in-flight counter + initiation Instant.
* `ConnectionGuard` — RAII counter (fetch_add on acquire,
  fetch_sub on drop via Drop impl).
* `tcp_listener_from_raw_fd` / `unix_listener_from_raw_fd` —
  adopt a listener fd (zero-downtime restart).
* `listen_fds` / `listen_fd` — systemd socket-activation
  protocol.

Tests cover the algebraic data-surface:

* `ShutdownError.DrainTimeout { remaining }` Eq + payload
  preservation.
* `ListenFdsError` variant identity, payloads and disjointness.
* `GracefulShutdown.new()` controller construction smoke test.

## Listener ownership and activation

Both listener types are affine. The two unsafe raw-fd entry points
transfer ownership only on success. A descriptor returned by
`listen_fd` is a number. The caller must acquire exclusive ownership
before adoption. Close-on-exec is per descriptor and does not change
the blocking mode of a shared socket. The supervisor must finish
passing descriptors before the application starts other threads.

The unit suite exercises a duplicate of a live loopback listener,
verifies the address, checks that a mismatched family retains ownership,
and probes both descriptors after the adopted owner goes out of scope.
The VCS fixtures in `vcs/specs/L2-standard/net/shutdown/` also reject
copying either owner and calling either raw constructor outside an
unsafe context.

The separate process fixture uses the actual inherited descriptor
numbers, PID and environment. Run it at the repository root with the
candidate interpreter or a separately compiled fixture executable.

```sh
python3 scripts/ci/check_listener_activation.py verum run --interp scripts/ci/fixtures/listener_activation.vr
python3 scripts/ci/check_listener_activation.py /path/to/compiled-listener-activation
```

The supervisor queues IPv4, IPv6 and Unix connections before exec.
These tests need loopback and permission to bind a temporary Unix
socket. They check the activation count and range, PID and pidfd
identity, invalid and overflowing decimal fields, non-listeners,
wrong families, the actual local addresses, acceptance, CLOEXEC and
closure on drop. The tests use inherited descriptors. The separate
SCM_RIGHTS send/receive APIs remain unimplemented.

The signal and multi-threaded drain paths require their own harness.
