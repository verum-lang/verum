"""Check the host's static LTO C API and each configured LLVM backend.

These are code-emission probes. A valid object neither links a Verum program
nor establishes that its runtime can boot on a board.
"""

import argparse
from dataclasses import dataclass
from io import BytesIO
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile
import tomllib


@dataclass(frozen=True)
class Probe:
    backend: str
    triple: str
    kind: str
    machine: int = 0
    cpu: str = ""
    features: str = ""

    def options(self):
        flags = [f"-mtriple={self.triple}", "-filetype=asm" if self.kind in ("ptx", "xcore") else "-filetype=obj"]
        if self.cpu:
            flags.append(f"-mcpu={self.cpu}")
        if self.features:
            flags.append(f"-mattr={self.features}")
        return flags


# ELF class is the object container width. AVR and MSP430 still use 16-bit
# data pointers. Do not infer pointer widths from ELF class or the host.
LLVM_DIR = Path(__file__).resolve().parents[2] / "llvm"
PROBES = tuple(Probe(**row) for row in json.loads(
    (LLVM_DIR / "emission-profiles.json").read_text(encoding="utf-8")
))


def check_coverage(targets, probes=PROBES):
    actual = {p.backend for p in probes}
    expected = set(targets)
    if not expected or len(targets) != len(expected) or actual != expected:
        raise ValueError(f"SDK backend mismatch: untested={sorted(expected - actual)}, "
                         f"unconfigured={sorted(actual - expected)}, configured={targets}")
    if len({(p.triple, p.cpu, p.features) for p in probes}) != len(probes):
        raise ValueError("duplicate SDK code generation probe")


def elf_has_code(data, width, endian):
    order = "little" if endian == 1 else "big"

    def read(offset, size):
        return int.from_bytes(data[offset:offset + size], order)

    if width == 1:
        start, size, count = read(32, 4), read(46, 2), read(48, 2)
        offset, span, field = 16, 20, 4
    else:
        start, size, count = read(40, 8), read(58, 2), read(60, 2)
        offset, span, field = 24, 32, 8
    if size != (40 if width == 1 else 64) or start + count * size > len(data):
        return False
    for i in range(start, start + size * count, size):
        # File-backed SHT_PROGBITS with SHF_EXECINSTR.
        if read(i + 4, 4) == 1 and read(i + 8, field) & 4:
            pos, length = read(i + offset, field), read(i + span, field)
            if 0 < length <= len(data) - pos:
                return True
    return False


def spirv_has_probe(data, symbol):
    if len(data) % 4 or not data.startswith(b"\x03\x02\x23\x07"):
        return False
    words = struct.unpack(f"<{len(data) // 4}I", data)
    functions, names = set(), set()
    i = 5
    while i < len(words):
        size, opcode = words[i] >> 16, words[i] & 0xffff
        if not size or i + size > len(words):
            return False
        if opcode == 5 and size >= 3 and data[4*(i+2):4*(i+size)].rstrip(b"\0") == symbol:
            names.add(words[i + 1])  # OpName
        if opcode == 54 and size == 5:
            functions.add(words[i + 2])  # OpFunction
        i += size
    return bool(functions & names)


def macho_has_code(probe, data):
    # Little-endian MH_OBJECT. The 32- and 64-bit layouts use different
    # widths for segment file ranges and section sizes, even on arm64_32.
    wide = probe.kind == "macho64"
    magic, cpu, _, filetype, count, size = struct.unpack_from("<6I", data)
    if magic != (0xfeedfacf if wide else 0xfeedface) or cpu != probe.machine or filetype != 1:
        return False
    pos = 32 if wide else 28
    end = pos + size
    if end > len(data):
        return False
    # fileoff, filesize, nsects; sectname, segname, size, offset, flags.
    segment = struct.Struct("<40xQQ8xI4x" if wide else "<32xII8xI4x")
    section = struct.Struct("<16s16s8xQI12xI12x" if wide else "<16s16s4xII12xI8x")
    found = False
    for _ in range(count):
        if pos + 8 > end:
            return False
        cmd, length = struct.unpack_from("<II", data, pos)
        if length < 8 or pos + length > end or length % (8 if wide else 4):
            return False
        if cmd == (0x19 if wide else 1):  # LC_SEGMENT_64 or LC_SEGMENT
            if length < segment.size:
                return False
            start, span, n = segment.unpack_from(data, pos)
            if segment.size + n * section.size != length or start + span > len(data):
                return False
            for i in range(pos + segment.size, pos + length, section.size):
                name, group, size, offset, flags = section.unpack_from(data, i)
                if name.rstrip(b"\0") == b"__text" and group.rstrip(b"\0") == b"__TEXT":
                    # S_REGULAR with pure or some instructions. Reject zero-fill.
                    if flags & 0xff or not flags & 0x80000400:
                        return False
                    if not end <= start <= offset < offset + size <= start + span:
                        return False
                    found = True
        pos += length
    return found and pos == end


def wasm_has_code(data, memory64, symbol):
    def u32(stream):
        # LLVM reserves five bytes for some sizes, so padded ULEB128 is valid.
        value = 0
        for shift in range(0, 35, 7):
            byte = stream.read(1)
            if not byte or (shift == 28 and byte[0] > 15):
                raise ValueError("truncated or oversized u32")
            value |= (byte[0] & 127) << shift
            if byte[0] < 128:
                return value

    def blob(stream):
        length = u32(stream)
        payload = stream.read(length)
        if len(payload) != length:
            raise ValueError("truncated payload")
        return payload

    stream = BytesIO(data)
    if stream.read(8) != b"\0asm\x01\0\0\0":
        return False
    functions = None
    code = linking = uses64 = False
    while tag := stream.read(1):
        part = BytesIO(blob(stream))
        if tag == b"\0":  # custom section
            name = blob(part)
            if name == b"linking":
                linking = u32(part) == 2 and symbol in part.read()
            elif name == b"target_features":
                for _ in range(u32(part)):
                    prefix = part.read(1)
                    if blob(part) == b"memory64":
                        uses64 = prefix == b"+"
        elif tag == b"\x03":  # function type indices
            if functions is not None:
                return False
            functions = u32(part)
            for _ in range(functions):
                u32(part)
            if part.read(1):
                return False
        elif tag == b"\x0a":  # code, one body per defined function
            if code or not functions or u32(part) != functions:
                return False
            for _ in range(functions):
                body = BytesIO(blob(part))
                for _ in range(u32(body)):  # local declaration groups
                    u32(body)
                    body.read(1)
                instructions = body.read()
                if len(instructions) < 2 or instructions[-1] != 0x0b:
                    return False
            if part.read(1):
                return False
            code = True
    return linking and code and uses64 == memory64


def matches_target(probe, data, *, symbol=b"probe"):
    kind = probe.kind
    if len(data) < 64 or not symbol or symbol not in data:
        return False
    if kind == "ptx":
        return (b".target " + probe.cpu.encode() in data and b".address_size 64" in data
                and re.search(rb"\.visible\s+\.func[^\n]*\b" + re.escape(symbol) + rb"\(", data) is not None
                and b"ret;" in data)
    if kind == "xcore":
        return (b".cc_top " + symbol + b".function," + symbol in data
                and symbol + b":" in data and b"retsp" in data)
    if kind == "spirv":
        return spirv_has_probe(data, symbol)
    if kind in ("wasm32", "wasm64"):
        try:
            return wasm_has_code(data, kind == "wasm64", symbol)
        except ValueError:
            return False
    if kind in ("macho32", "macho64"):
        return macho_has_code(probe, data)
    if kind == "coff":
        machine, sections = struct.unpack_from("<HH", data)
        if machine != probe.machine or not sections or 20 + sections * 40 > len(data):
            return False
        for i in range(20, 20 + sections * 40, 40):
            length, pos = struct.unpack_from("<II", data, i + 16)
            if data[i:i+5] == b".text" and 0 < length <= len(data) - pos:
                return True
        return False
    if kind not in ("elf32le", "elf32be", "elf64le", "elf64be"):
        return False
    width = 1 if kind.startswith("elf32") else 2
    endian = 1 if kind.endswith("le") else 2
    order = "little" if endian == 1 else "big"
    return (data.startswith(b"\x7fELF" + bytes((width, endian, 1)))
            and int.from_bytes(data[16:18], order) == 1
            and int.from_bytes(data[18:20], order) == probe.machine
            and elf_has_code(data, width, endian))


def check_lto_archive(path: Path) -> None:
    """Reject shared objects, thin archives and COFF short import members.

    A Windows import library is also an ar archive, and llvm-nm can report
    its callable stubs as T symbols. Check member headers before the symbol
    table. A COFF bigobj has the same signature but a different version.
    """
    if not path.is_file():
        raise ValueError(f"Missing static LTO C API archive: {path}")
    with path.open("rb") as stream:
        size = os.fstat(stream.fileno()).st_size
        if stream.read(8) != b"!<arch>\n" or size == 8:
            raise ValueError(f"Expected a nonempty static archive: {path}")
        while stream.tell() < size:
            header = stream.read(60)
            if header[58:] != b"`\n" or not header[48:58].strip().isdigit():
                raise ValueError(f"Invalid archive member header in {path}")
            length = int(header[48:58])
            end = stream.tell() + length + (length & 1)
            if end > size:
                raise ValueError(f"Truncated archive member in {path}")
            # Spec: PE/COFF §Import Library Format, short import header.
            if header[:16].strip() not in (b"/", b"//", b"/SYM64/") and length >= 20:
                if stream.read(6) == b"\0\0\xff\xff\0\0":
                    raise ValueError(f"COFF import object in {path}, expected static code")
            stream.seek(end)


def check_lto_symbols(output: bytes) -> None:
    # Require real, external, defined code from both lto.cpp and
    # LTODisassembler.cpp. Darwin and 32-bit x86 decorate C names with '_'.
    required = {b"lto_codegen_create", b"thinlto_create_codegen", b"lto_initialize_disassembler"}
    for line in output.splitlines():
        fields = line.split()
        if len(fields) < 2:
            continue
        symbol, kind = fields[:2]
        if symbol.startswith((b"__imp_", b"_imp__", b"__IMPORT_DESCRIPTOR_", b"__NULL_IMPORT_DESCRIPTOR")):
            raise ValueError("LTOStatic contains Windows import definitions")
        if kind == b"T":
            required.discard(symbol.removeprefix(b"_"))
    if required:
        missing = ", ".join(sorted(name.decode() for name in required))
        raise ValueError(f"LTOStatic missing C API definitions: {missing}")


def check_static_lto(sdk: Path) -> None:
    archive = sdk / "lib" / ("LTOStatic.lib" if os.name == "nt" else "libLTOStatic.a")
    check_lto_archive(archive)
    header = sdk / "include/llvm-c/lto.h"
    if not header.is_file() or not header.stat().st_size:
        raise ValueError(f"Missing LTO C API header: {header}")
    nm = sdk / "bin" / ("llvm-nm.exe" if os.name == "nt" else "llvm-nm")
    result = subprocess.run(
        [nm, "--format=posix", "--defined-only", "--extern-only", "--no-demangle",
         "--no-llvm-bc", archive], timeout=90, capture_output=True,
    )
    if result.returncode or result.stderr:
        diagnostic = result.stderr[:4096].decode(errors="replace").strip()
        raise ValueError(f"{nm} could not verify {archive} (exit {result.returncode}): {diagnostic}")
    check_lto_symbols(result.stdout)
    print(f"Verified static LTO C API in {archive.name}")


def check(sdk: Path, tmp: Path) -> None:
    check_static_lto(sdk)

    def run(name, *args):
        program = sdk / "bin" / (name + (".exe" if os.name == "nt" else ""))
        result = subprocess.run([program, *args], cwd=tmp, timeout=90, capture_output=True)
        # llc can succeed after discarding unsupported CPU or feature flags.
        if result.returncode or result.stderr:
            diagnostic = (result.stderr or result.stdout)[:4096].decode(errors="replace").strip()
            raise ValueError(f"{name} {' '.join(args)} exited {result.returncode}: {diagnostic}")
        return result.stdout

    recipe = LLVM_DIR / "llvm.toml"
    targets = tomllib.loads(recipe.read_text(encoding="utf-8"))["llvm"]["targets"]
    check_coverage(targets)
    check_coverage(run("llvm-config", "--targets-built").decode().split())
    (tmp / "caller.ll").write_text(
        "declare i32 @next(i32)\n"
        "define i32 @probe(i32 %arg) {\n"
        "  %v = call i32 @next(i32 %arg)\n"
        "  ret i32 %v\n}\n", encoding="ascii"
    )
    (tmp / "callee.ll").write_text(
        "define i32 @next(i32 %arg) {\n"
        "  %v = add i32 %arg, 1\n"
        "  ret i32 %v\n}\n", encoding="ascii"
    )
    run("llvm-link", "caller.ll", "callee.ll", "-o", "linked.bc")
    run("opt", "linked.bc", "--passes=default<O2>", "--module-summary",
        "-verify-each", "-o", "thin.bc")
    run("opt", "thin.bc", "--passes=verify", "-disable-output")
    run("opt", "linked.bc", "--passes=default<O3>,globaldce,constmerge,mergefunc",
        "-verify-each", "-o", "full.bc")
    for index, probe in enumerate(PROBES):
        name = f"probe-{index}.out"
        run("llc", "full.bc", *probe.options(), "-O3", "-o", name)
        data = (tmp / name).read_bytes()
        if not matches_target(probe, data):
            raise ValueError(f"{probe}: invalid artifact or missing probe, header {data[:20].hex()}")
        print(f"{probe.triple} {probe.cpu} {probe.features} {probe.kind}: {len(data)} bytes", flush=True)
    print(f"Verified {len(PROBES)} emission profiles covering {len(targets)} LLVM backends")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sdk", type=Path)
    parser.add_argument("--static-lto-only", action="store_true",
                        help="verify the host C API without running code generation probes")
    args = parser.parse_args()
    try:
        sdk = args.sdk.resolve(strict=True)
        if args.static_lto_only:
            check_static_lto(sdk)
        else:
            with tempfile.TemporaryDirectory(prefix="verum-llvm-") as temporary:
                check(sdk, Path(temporary))
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        sys.exit(f"SDK validation failed: {error}")
