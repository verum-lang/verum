#!/usr/bin/env python3
"""Exercise the installed Verum CLI against a real POSIX pseudo-terminal."""

import argparse
import fcntl
import os
from pathlib import Path
import pty
import select
import struct
import subprocess
import tempfile
import termios
import time
import tty


CURSOR = b"\x1b[6n"
BACKGROUND = b"\x1b]11;?\x07"
REPLIES = {
    CURSOR: [(b"\x1b[1", b"2;34R"), (b"\x1b[0;2R",), ()],
    BACKGROUND: [
        (b"\x1b]11;rg", b"b:ffff/0000/aaaa\x1b", b"\\"),
        (b"\x1b]11;rgb:1/2/3\x07",),
        (b"\x1b]11;rgb:ff/z/a\x07",),
        (),
    ],
}


def descriptor_setup(slave):
    tty.setraw(slave)
    size = struct.pack("HHHH", 37, 101, 640, 480)
    fcntl.ioctl(slave, termios.TIOCSWINSZ, size)
    assert fcntl.ioctl(slave, termios.TIOCGWINSZ, bytes(8)) == size
    return REPLIES, None


def mode_setup(slave):
    original = termios.tcgetattr(slave)
    assert original[3] & termios.ICANON and original[3] & termios.ECHO
    markers = (b"<raw-one>", b"<restored>", b"<raw-two>", b"<dropped>")
    expected = 0

    def check(marker):
        nonlocal expected
        assert marker == markers[expected % len(markers)], (expected, marker)
        expected += 1
        current = termios.tcgetattr(slave)
        if marker in (b"<raw-one>", b"<raw-two>"):
            assert current[3] & (termios.ICANON | termios.ECHO | termios.ISIG | termios.IEXTEN) == 0
            assert current[0] & (termios.ICRNL | termios.IXON) == 0
            assert current[1] & termios.OPOST == 0
            assert current[6][termios.VMIN] in (1, bytes([1]))
            assert current[6][termios.VTIME] in (0, bytes([0]))
        else:
            assert current == original, (marker, current, original)

    return {marker: [(b"!",)] if marker.startswith(b"<raw") else [(b"!\n",)] for marker in markers}, check


def prompt_setup(slave):
    original = termios.tcgetattr(slave)
    fcntl.ioctl(slave, termios.TIOCSWINSZ, struct.pack("HHHH", 5, 48, 0, 0))
    restored = b"<prompts-restored>"
    replies = {
        b"ConfirmKey": [(b"Y",)],
        b"SelectKey": [(b"\x1b[A\r",)],
        b"MultiKey": [(b" \x1b[B \r",)],
        "[✓]".encode(): [()],
        b"InputKey": [("界e\u0301\x7f\r".encode(),)],
        "界".encode(): [()],
        b"PasswordKey": [("é".encode(),)],
        "•".encode(): [(b"\r",)],
        "é".encode(): [],  # Any plaintext echo of the password fails the test.
        restored: [(b"\n",)],
    }

    def check(marker):
        current = termios.tcgetattr(slave)
        if marker == restored:
            assert current == original, "prompt left the terminal in a different mode"
        elif marker.endswith(b"Key") or marker == "•".encode():
            assert current[3] & (termios.ICANON | termios.ECHO) == 0

    return replies, check


def readonly_frame_setup(slave):
    original = termios.tcgetattr(slave)
    fcntl.ioctl(slave, termios.TIOCSWINSZ, struct.pack("HHHH", 12, 40, 0, 0))

    def check(_marker):
        assert termios.tcgetattr(slave) == original, "failed initialization left input in raw mode"

    return {b"<frame-rolled-back>": [(b"!\n",)]}, check


def escape_setup(slave):
    tty.setraw(slave)
    return {
        b"<single>": [(b"\x1b",)],
        b"<arrow>": [(b"\x1b", b"[A")],
        b"<alt>": [(b"\x1b", b"x")],
        b"<async>": [(b"\x1b",)],
    }, None


def exercise(command, *, runs=1, timeout=180, env=None, cwd=None, setup=descriptor_setup, readonly_input=False):
    master, slave = pty.openpty()
    try:
        replies, check = setup(slave)
        with tempfile.TemporaryFile() as errors:
            input_fd = os.open(os.ttyname(slave), os.O_RDONLY) if readonly_input else slave
            try:
                proc = subprocess.Popen(command, stdin=input_fd, stdout=slave, stderr=errors, env=env, cwd=cwd)
            finally:
                if readonly_input:
                    os.close(input_fd)
            seen = dict.fromkeys(replies, 0)
            output = bytearray()
            pending = b""
            deadline = time.monotonic() + timeout
            try:
                while True:
                    if time.monotonic() >= deadline:
                        raise TimeoutError(f"terminal client exceeded {timeout} seconds")
                    if not select.select([master], [], [], 0.05)[0]:
                        if proc.poll() is not None:
                            break
                        continue
                    chunk = os.read(master, 8192)
                    output.extend(chunk)
                    pending += chunk
                    while True:
                        hits = [(pos, query) for query in replies if (pos := pending.find(query)) >= 0]
                        if not hits:
                            pending = pending[-(max(map(len, replies)) - 1):]
                            break
                        pos, query = min(hits)
                        pending = pending[pos + len(query):]
                        cases = replies[query]
                        if check is not None:
                            check(query)
                        if seen[query] >= runs * len(cases):
                            raise AssertionError(f"unexpected additional request {query!r}")
                        for index, piece in enumerate(cases[seen[query] % len(cases)]):
                            if index:
                                time.sleep(0.005)
                            os.write(master, piece)
                        seen[query] += 1
            finally:
                if proc.poll() is None:
                    proc.kill()
                proc.wait()
            errors.seek(0)
            diagnostics = errors.read().decode(errors="replace")
            if proc.returncode:
                raise RuntimeError(f"client exited {proc.returncode}\n{diagnostics[-4000:]}\n{output[-1000:]!r}")
            assert seen == {query: runs * len(cases) for query, cases in replies.items()}, seen
            return bytes(output)
    finally:
        os.close(slave)
        os.close(master)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("verum", type=Path, help="path to the Verum executable")
    parser.add_argument("--tier", choices=["interpret", "aot"], default="interpret")
    args = parser.parse_args()
    fixtures = Path(__file__).with_name("fixtures")
    cases = (
        ("terminal_descriptors.vr", descriptor_setup, b"terminal descriptor checks passed", False),
        ("terminal_modes.vr", mode_setup, b"terminal mode checks passed", False),
        ("terminal_prompts.vr", prompt_setup, b"terminal prompt checks passed", False),
        ("terminal_frame_rollback.vr", readonly_frame_setup, b"terminal frame rollback checks passed", True),
        ("terminal_escape.vr", escape_setup, b"terminal escape checks passed", False),
    )
    with tempfile.TemporaryDirectory() as workdir:
        for name, setup, success, readonly_input in cases:
            command = [args.verum.resolve(), "run", (fixtures / name).resolve(), "--tier", args.tier]
            output = exercise(command, cwd=workdir, setup=setup, readonly_input=readonly_input)
            assert success in output, output[-1000:]
            print(f"{success.decode()} ({args.tier})")


if __name__ == "__main__":
    main()
