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


def exercise(command, *, runs=1, timeout=180, env=None, cwd=None):
    master, slave = pty.openpty()
    try:
        tty.setraw(slave)
        size = struct.pack("HHHH", 37, 101, 640, 480)
        fcntl.ioctl(slave, termios.TIOCSWINSZ, size)
        assert fcntl.ioctl(slave, termios.TIOCGWINSZ, bytes(8)) == size
        with tempfile.TemporaryFile() as errors:
            proc = subprocess.Popen(command, stdin=slave, stdout=slave, stderr=errors, env=env, cwd=cwd)
            seen = dict.fromkeys(REPLIES, 0)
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
                        hits = [(pos, query) for query in REPLIES if (pos := pending.find(query)) >= 0]
                        if not hits:
                            pending = pending[-(max(map(len, REPLIES)) - 1):]
                            break
                        pos, query = min(hits)
                        pending = pending[pos + len(query):]
                        cases = REPLIES[query]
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
            assert seen == {query: runs * len(cases) for query, cases in REPLIES.items()}, seen
            return bytes(output)
    finally:
        os.close(slave)
        os.close(master)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("verum", type=Path, help="path to the Verum executable")
    parser.add_argument("--tier", choices=["interpret", "aot"], default="interpret")
    args = parser.parse_args()
    client = Path(__file__).with_name("fixtures") / "terminal_descriptors.vr"
    with tempfile.TemporaryDirectory() as workdir:
        output = exercise([args.verum.resolve(), "run", client.resolve(), "--tier", args.tier], cwd=workdir)
    assert b"terminal descriptor checks passed" in output, output[-1000:]
    print(f"terminal descriptor checks passed ({args.tier})")


if __name__ == "__main__":
    main()
