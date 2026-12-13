#!/usr/bin/env python3
"""Run the listener fixture as the process receiving the supervisor's fds.

python3 scripts/ci/check_listener_activation.py verum run --interp scripts/ci/fixtures/listener_activation.vr
python3 scripts/ci/check_listener_activation.py /path/to/compiled-listener-activation
"""
import fcntl
import os
from pathlib import Path
import socket
import subprocess
import sys
import tempfile


def listen(family, address):
    server = socket.socket(family, socket.SOCK_STREAM)
    server.bind(address)
    server.listen(4)
    server.setblocking(False)
    client = socket.socket(family, socket.SOCK_STREAM)
    client.connect(server.getsockname())
    return server, client


def launch(case, directory, command):
    for key in ("LISTEN_PID", "LISTEN_PIDFDID", "LISTEN_FDS", "LISTEN_FDNAMES"):
        os.environ.pop(key, None)
    os.environ["ACTIVATION_CASE"] = case
    root = Path(directory)
    # This child execs the exact command under test. Setting LISTEN_PID in
    # the parent or asking a shell to spawn another process breaks the test.
    pid = str(os.getpid())
    os.environ.update(LISTEN_PID=pid, LISTEN_FDS="2")
    if case == "absent":
        del os.environ["LISTEN_PID"], os.environ["LISTEN_FDS"]
    elif case == "partial":
        del os.environ["LISTEN_PID"]
    elif case == "wrong-pid":
        os.environ["LISTEN_PID"] = str(os.getpid() + 1)
    elif case == "bad-pid":
        os.environ["LISTEN_PID"] = "2147483648"
    elif case == "wrong-identity":
        os.environ["LISTEN_PIDFDID"] = "0"
    elif case.startswith("count="):
        os.environ["LISTEN_FDS"] = case[len("count="):]
    elif case in ("sockets", "pidfd"):
        if case == "pidfd":
            proc = os.pidfd_open(os.getpid())
            os.environ["LISTEN_PIDFDID"] = str(os.fstat(proc).st_ino)
            os.close(proc)
        tcp, client = listen(socket.AF_INET, ("127.0.0.1", 0))
        local, peer = listen(socket.AF_UNIX, str(root / "live.sock"))
        ipv6, v6client = listen(socket.AF_INET6, ("::1", 0))
        bound = socket.socket()
        bound.bind(("127.0.0.1", 0))
        named = socket.socket(socket.AF_UNIX)
        named.bind(str(root / "bound.sock"))
        udp = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        udp.bind(("127.0.0.1", 0))
        regular = (root / "plain").open("wb")
        os.environ.update(TCP4_PORT=str(tcp.getsockname()[1]), TCP6_PORT=str(ipv6.getsockname()[1]),
                          UNIX_PATH=local.getsockname())
        # Save every source above the destination range before remapping.
        # Only fds 3 and 4 are advertised. fd 5 exercises direct handoff.
        objects = [tcp, local, ipv6, bound, named, udp, regular, client, peer, v6client]
        copies = [fcntl.fcntl(obj.fileno(), fcntl.F_DUPFD_CLOEXEC, 32) for obj in objects]
        for obj in objects:
            obj.close()
        for target, saved in enumerate(copies, 3):
            os.dup2(saved, target, inheritable=True)
            os.close(saved)
    else:
        raise ValueError(case)
    os.execvp(command[0], command)


def run(command):
    if not command:
        raise SystemExit(__doc__)
    cases = ["absent", "partial", "wrong-pid", "bad-pid", "wrong-identity",
             "count=", "count=0", "count=-1", "count=+2", "count=2 ",
             "count=2147483645", "count=18446744073709551618", "sockets"]
    # Pidfds acquired a unique inode on pidfs in Linux 6.9. Only advertise
    # this extension if the kernel actually supplies distinct identities.
    if sys.platform == "linux" and hasattr(os, "pidfd_open"):
        proc = os.pidfd_open(os.getpid())
        parent = os.pidfd_open(os.getppid())
        if os.fstat(proc).st_ino != os.fstat(parent).st_ino:
            cases.append("pidfd")
        os.close(parent)
        os.close(proc)
    for case in cases:
        with tempfile.TemporaryDirectory(dir="/tmp") as tmp:
            child = subprocess.run(
                [sys.executable, __file__, "--child", case, tmp, *command],
                capture_output=True, text=True, timeout=90,
            )
        if child.returncode != 0 or "listener-activation-ok" not in child.stdout.splitlines():
            raise SystemExit(f"{case!r}: status {child.returncode}\n{child.stdout}\n{child.stderr}")
        print(f"passed {case!r}")


if __name__ == "__main__":
    if sys.argv[1:2] == ["--child"]:
        launch(sys.argv[2], sys.argv[3], sys.argv[4:])
    else:
        run(sys.argv[1:])
