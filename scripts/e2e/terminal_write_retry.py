#!/usr/bin/env python3
"""Check retry after a partial nonblocking PTY write through the installed Verum CLI."""

import argparse
import os
from pathlib import Path
import pty
import select
import subprocess
import tempfile
import time


PAYLOAD = bytes(65 + (row + col) % 26 for row in range(129) for col in range(256))
BLOCKED = b"<terminal-blocked>"
COMPLETE = b"<terminal-complete>"


def exercise(command, *, runs=1, timeout=180, env=None, cwd=None):
    master, slave = pty.openpty()
    try:
        os.set_blocking(slave, False)
        with tempfile.TemporaryFile() as errors:
            proc = subprocess.Popen(command, stdin=slave, stdout=subprocess.PIPE, stderr=errors, cwd=cwd, env=env)
            received = bytearray()
            output = bytearray()
            pending = b""
            draining = False
            prefixes = []
            deadline = time.monotonic() + timeout

            def drain():
                while select.select([master], [], [], 0)[0]:
                    received.extend(os.read(master, 65536))

            try:
                while True:
                    remaining = deadline - time.monotonic()
                    if remaining <= 0:
                        raise TimeoutError(f"client exceeded {timeout} seconds, received {len(received)} bytes")
                    streams = [proc.stdout, master] if draining else [proc.stdout]
                    ready = select.select(streams, [], [], min(remaining, 0.1))[0]
                    if master in ready:
                        drain()
                    if proc.stdout not in ready:
                        continue
                    chunk = os.read(proc.stdout.fileno(), 65536)
                    if not chunk:
                        break
                    output.extend(chunk)
                    pending += chunk
                    if BLOCKED in pending:
                        assert not draining and len(prefixes) < runs
                        pending = pending.split(BLOCKED, 1)[1]
                        drain()
                        assert 0 < len(received) < len(PAYLOAD), len(received)
                        prefixes.append(len(received))
                        draining = True
                        os.write(master, b"!")
                    if COMPLETE in pending:
                        assert draining
                        pending = pending.split(COMPLETE, 1)[1]
                        drain()
                        assert received == PAYLOAD, (len(received), len(PAYLOAD))
                        received.clear()
                        draining = False
                        os.write(master, b"!")
                    pending = pending[-max(len(BLOCKED), len(COMPLETE)):]
                proc.wait(timeout=max(0.1, deadline - time.monotonic()))
            finally:
                if proc.poll() is None:
                    proc.kill()
                proc.wait()
                proc.stdout.close()
            if proc.returncode:
                errors.seek(0)
                raise RuntimeError(f"client exited {proc.returncode}\n{errors.read()[-3000:].decode(errors='replace')}")
            assert len(prefixes) == runs and not draining and not received
            return bytes(output), prefixes
    finally:
        os.close(master)
        os.close(slave)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("verum", type=Path)
    parser.add_argument("--tier", choices=["interpret", "aot"], default="interpret")
    args = parser.parse_args()
    fixture = Path(__file__).with_name("fixtures") / "terminal_write_retry.vr"
    with tempfile.TemporaryDirectory() as workdir:
        command = [args.verum.resolve(), "run", fixture.resolve(), "--tier", args.tier]
        output, prefixes = exercise(command, cwd=workdir)
    assert b"terminal write retry passed" in output
    print(f"real descriptor accepted {prefixes[0]} bytes before retry, {len(PAYLOAD)} bytes verified")


if __name__ == "__main__":
    main()
