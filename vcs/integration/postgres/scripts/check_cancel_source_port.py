#!/usr/bin/env python3
"""Check the source port and packet of PgConnection.cancel_running_query on loopback."""

import argparse
import os
from pathlib import Path
import socket
import struct
import subprocess
import tempfile
from threading import Thread


def read_exact(stream, size):
    payload = bytearray()
    while len(payload) < size:
        chunk = stream.recv(size - len(payload))
        if not chunk:
            raise EOFError(f"expected {size} bytes, received {len(payload)}")
        payload.extend(chunk)
    return bytes(payload)


def serve_session(listener):
    process_id, secret = 7302, 0xFE537199
    primary, original = listener.accept()
    with primary:
        primary.settimeout(10)
        length, version = struct.unpack("!II", read_exact(primary, 8))
        assert 9 <= length <= 10000 and version == 196608
        startup = read_exact(primary, length - 8)
        assert startup.endswith(b"\0\0")
        fields = startup[:-1].split(b"\0")[:-1]
        params = dict(zip(fields[::2], fields[1::2], strict=True))
        assert params[b"user"] == params[b"database"] == b"fixture", params
        primary.sendall(b"R" + struct.pack("!II", 8, 0)
                        + b"K" + struct.pack("!III", 12, process_id, secret)
                        + b"Z" + struct.pack("!I", 5) + b"I")
        secondary, source = listener.accept()
        with secondary:
            secondary.settimeout(10)
            assert source[0] == original[0] and source[1] != original[1], (original, source)
            assert read_exact(secondary, 16) == struct.pack("!IIII", 16, 80877102, process_id, secret)
            assert secondary.recv(1) == b""
        assert read_exact(primary, 5) == b"X\0\0\0\x04"
        assert primary.recv(1) == b""
        return original, source


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("verum", type=Path)
    parser.add_argument("--timeout", type=int, default=120)
    options = parser.parse_args()
    executable = options.verum.resolve(strict=True)
    source = Path(__file__).resolve().parents[1] / "tests/t43_cancel_source_port.vr"
    with tempfile.TemporaryDirectory(prefix="verum-pg-cancel-") as temporary, socket.socket() as listener:
        project = Path(temporary)
        (project / "src").mkdir()
        (project / "src/main.vr").write_bytes(source.read_bytes())
        (project / "verum.toml").write_text('[cog]\nname="postgres-cancel-port"\nversion="0.1.0"\nedition="2026"\n')
        listener.bind(("127.0.0.1", 0))
        listener.listen(2)
        listener.settimeout(options.timeout)
        result, errors = [], []

        def serve():
            try:
                result.append(serve_session(listener))
            except Exception as error:
                errors.append(error)

        worker = Thread(target=serve, daemon=True)
        worker.start()
        subprocess.run([executable, "run", "--tier", "interpret"], cwd=project, check=True,
                       timeout=options.timeout, env={**os.environ, "VERUM_PG_TEST_HOST": "127.0.0.1",
                       "VERUM_PG_TEST_PORT": str(listener.getsockname()[1]), "VERUM_PG_TEST_USER": "fixture",
                       "VERUM_PG_TEST_PASSWORD": "", "VERUM_PG_TEST_DATABASE": "fixture"})
        worker.join(options.timeout)
        if errors:
            raise errors[0]
        assert not worker.is_alive() and result
        print(f"primary {result[0][0]}, cancellation {result[0][1]}, both sockets closed")


if __name__ == "__main__":
    main()
