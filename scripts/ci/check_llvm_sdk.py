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


def elf_has_code(probe, data, symbol):
    wide = probe.kind.startswith("elf64")
    little = probe.kind.endswith("le")
    order = "<" if little else ">"
    if not data.startswith(b"\x7fELF" + bytes((2 if wide else 1, 1 if little else 2, 1))):
        return False
    if struct.unpack_from(order + "HHI", data, 16) != (1, probe.machine, 1):
        return False  # ET_REL, e_machine, EV_CURRENT
    start, flags, size, count = struct.unpack_from(
        order + ("QI6xHH" if wide else "II6xHH"), data, 40 if wide else 32
    )
    # llvm/BinaryFormat/ELF.h. The machine number alone is identical for
    # these profiles. Ignore unrelated flags (e.g. XNACK and linker relaxation).
    if probe.backend == "AMDGPU":
        if data[7] != 64 or flags & 0xff != {"gfx900": 0x2c, "gfx1310": 0x50}.get(probe.cpu):
            return False
    if probe.backend == "AVR" and flags & 0x7f != {"atmega328p": 5, "atmega2560": 6}.get(probe.cpu):
        return False
    if probe.backend == "RISCV" and "+c" in probe.features.split(",") and not flags & 1:
        return False  # EF_RISCV_RVC

    section = struct.Struct(order + ("2I4Q2I2Q" if wide else "10I"))
    entry = struct.Struct(order + ("IBBHQQ" if wide else "IIIBBH"))
    header = 64 if wide else 52
    end = start + count * size
    if size != section.size or not header <= start <= end <= len(data):
        return False

    def backed(offset, length):
        return (header <= offset < offset + length <= len(data)
                and (offset + length <= start or offset >= end))

    sections = list(section.iter_unpack(data[start:end]))
    for _, kind, _, _, offset, length, link, _, _, step in sections:
        if kind != 2:  # SHT_SYMTAB
            continue
        if (step != entry.size or length % step or not backed(offset, length)
                or not 0 < link < count):
            return False
        _, kind, _, _, strings, span, *_ = sections[link]
        if kind != 3 or not backed(strings, span):  # linked SHT_STRTAB
            return False
        for row in entry.iter_unpack(memoryview(data)[offset:offset + length]):
            if wide:
                name, info, _, index, value, extent = row
            else:
                name, value, extent, info, _, index = row
            if not data.startswith(symbol + b"\0", strings + name, strings + span):
                continue
            # Require a defined STT_FUNC inside file-backed executable code.
            if info & 15 != 2 or not 0 < index < count:
                return False
            _, kind, secs, _, pos, length, *_ = sections[index]
            if probe.backend == "ARM":
                if bool(value & 1) != probe.triple.startswith("thumb"):
                    return False
                value &= ~1  # bit zero selects Thumb, not the byte offset
            return (kind == 1 and secs & 4 != 0 and backed(pos, length)
                    and 0 < extent <= length - value)
    return False


def ptx_has_code(probe, data, symbol):
    # One module header. A declaration and the return from a different
    # function must never be combined into a successful emission probe.
    source = re.sub(rb"//[^\n]*|/\*.*?\*/", b" ", data, flags=re.S)
    if re.findall(rb"(?m)^[ \t]*\.target[ \t]+([^,\s]+)", source) != [probe.cpu.encode()]:
        return False
    if re.findall(rb"(?m)^[ \t]*\.address_size[ \t]+(\S+)", source) != [b"64"]:
        return False
    definition = (rb"(?m)^[ \t]*\.visible\s+\.func\s+(?:\([^();{}]*\)\s*)?"
                  + re.escape(symbol) + rb"\s*\([^();{}]*\)\s*\{([^{}]*)\}")
    match = re.search(definition, source)
    return bool(match and re.search(rb"(?:^|[;:\s])ret\s*;", match[1]))


def xcore_has_code(data, symbol):
    source = re.sub(rb"#[^\n]*", b"", data)
    name = re.escape(symbol)
    definition = (rb"(?ms)^[ \t]*\.cc_top\s+" + name + rb"\.function," + name +
                  rb"\s+" + name + rb":(.*?)^[ \t]*\.cc_bottom\s+" + name + rb"\.function\s*$")
    match = re.search(definition, source)
    return bool(match and b".cc_" not in match[1] and re.search(rb"(?m)^\s*retsp\s+\d+", match[1]))


def spirv_has_probe(data, symbol):
    if len(data) % 4 or not data.startswith(b"\x03\x02\x23\x07"):
        return False
    words = struct.unpack(f"<{len(data) // 4}I", data)
    padded = symbol + bytes(4 - len(symbol) % 4)  # null-terminated literal string
    functions, names = set(), set()
    memory = function = None
    label = returned = False
    i = 5
    while i < len(words):
        size, opcode = words[i] >> 16, words[i] & 0xffff
        if not size or i + size > len(words):
            return False
        if opcode == 14:  # OpMemoryModel Physical64 OpenCL
            if memory is not None or size != 3:
                return False
            memory = words[i + 1:i + 3]
        if opcode == 5 and size >= 3 and data[4 * (i + 2):4 * (i + size)] == padded:
            names.add(words[i + 1])  # OpName
        if opcode == 54:  # OpFunction can also introduce an import.
            if function is not None or size != 5 or not 0 < words[i + 2] < words[3]:
                return False
            function = words[i + 2]
            label = returned = False
        elif opcode == 248:  # OpLabel
            if function is None or size != 2 or not 0 < words[i + 1] < words[3]:
                return False
            label = True
        elif opcode == 254:  # OpReturnValue (both probes return an integer)
            if not label or size != 2 or not 0 < words[i + 1] < words[3]:
                return False
            returned = True
        elif opcode == 56:  # OpFunctionEnd
            if function is None or size != 1:
                return False
            if returned:
                functions.add(function)
            function = None
            label = False
        i += size
    return memory == (2, 2) and function is None and len(names) == 1 and names <= functions


def macho_has_code(probe, data, symbol):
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
    # fileoff, filesize, nsects; sectname, segname, addr, size, offset, flags.
    segment = struct.Struct("<40xQQ8xI4x" if wide else "<32xII8xI4x")
    section = struct.Struct("<16s16sQQI12xI12x" if wide else "<16s16sIII12xI8x")
    entry = struct.Struct("<IBBHQ" if wide else "<IBBHI")
    text, index, symbols, platform = {}, 0, None, None
    for _ in range(count):
        if pos + 8 > end:
            return False
        cmd, length = struct.unpack_from("<II", data, pos)
        if length < 8 or pos + length > end or length % (8 if wide else 4):
            return False
        if cmd == 2:  # LC_SYMTAB
            if length != 24 or symbols is not None:
                return False
            symbols = struct.unpack_from("<4I", data, pos + 8)
        elif cmd == 0x32:  # LC_BUILD_VERSION distinguishes iOS and macOS on arm64.
            if length < 24 or platform is not None:
                return False
            platform = struct.unpack_from("<I", data, pos + 8)[0]
        elif cmd == (0x19 if wide else 1):  # LC_SEGMENT_64 or LC_SEGMENT
            if length < segment.size:
                return False
            start, span, n = segment.unpack_from(data, pos)
            if segment.size + n * section.size != length or start + span > len(data):
                return False
            for i in range(pos + segment.size, pos + length, section.size):
                index += 1
                name, group, address, size, offset, flags = section.unpack_from(data, i)
                if name.rstrip(b"\0") == b"__text" and group.rstrip(b"\0") == b"__TEXT":
                    # S_REGULAR with pure or some instructions. Reject zero-fill.
                    if flags & 0xff or not flags & 0x80000400:
                        return False
                    if not end <= start <= offset < offset + size <= start + span:
                        return False
                    text[index] = range(address, address + size)
        pos += length
    expected = 4 if "-watchos" in probe.triple else 2 if "-ios" in probe.triple else 1
    if pos != end or not text or not symbols or platform != expected:
        return False
    start, count, strings, span = symbols
    if not end <= start < start + count * entry.size <= strings < strings + span <= len(data):
        return False
    records = memoryview(data)[start:start + count * entry.size]
    for name, kind, index, _, address in entry.iter_unpack(records):
        if data.startswith(b"_" + symbol + b"\0", strings + name, strings + span):
            return kind == 0x0f and index in text and address in text[index]  # N_SECT | N_EXT
    return False


def coff_has_code(probe, data, symbol):
    machine, count, _, table, number, optional = struct.unpack_from("<HHIIIH", data)
    entry = struct.Struct("<8sIhHBB")
    strings = table + number * entry.size
    if (machine != probe.machine or not count or optional or table < 20 + count * 40
            or strings + 4 > len(data)):
        return False
    span = struct.unpack_from("<I", data, strings)[0]
    if span < 4 or strings + span > len(data):
        return False
    name = b"_" + symbol if machine == 0x14c else symbol
    pos = table
    while pos < strings:
        raw, value, index, kind, storage, extra = entry.unpack_from(data, pos)
        pos += entry.size * (1 + extra)  # skip auxiliary records
        if pos > strings:
            return False
        if raw.startswith(bytes(4)):
            offset = int.from_bytes(raw[4:], "little")
            matches = offset >= 4 and data.startswith(name + b"\0", strings + offset, strings + span)
        else:
            matches = raw.rstrip(b"\0") == name
        if matches:
            if not 0 < index <= count or kind != 0x20 or storage != 2:  # external function
                return False
            section = 20 + (index - 1) * 40
            length, start, flags = struct.unpack_from("<II12xI", data, section + 16)
            return (flags & 0x20000020 == 0x20000020 and value < length
                    and 20 + count * 40 <= start < start + length <= table)
    return False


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

    def imported_functions(part):
        # Function indices include imports. Code bodies cover definitions only.
        count = 0
        for _ in range(u32(part)):
            blob(part)  # module
            blob(part)  # field
            kind = part.read(1)
            if kind == b"\x00":
                count += 1
                u32(part)
            elif kind in (b"\x01", b"\x02"):  # table / memory
                if kind == b"\x01":
                    part.read(1)
                limits = u32(part)
                u32(part)
                if limits & 1:
                    u32(part)
            elif kind == b"\x03":
                if len(part.read(2)) != 2:
                    raise ValueError("truncated global type")
            elif kind == b"\x04":
                part.read(1)
                u32(part)
            else:
                raise ValueError("unsupported import")
        if part.read(1):
            raise ValueError("extra import bytes")
        return count

    def defined_functions(part):
        # Linking metadata v2, WASM_SYMBOL_TABLE. Data symbols and imports
        # may carry names too, but have no body in the code section.
        if u32(part) != 2:
            raise ValueError("unsupported linking version")
        while tag := part.read(1):
            entries = BytesIO(blob(part))
            if tag != b"\x08":
                continue
            for _ in range(u32(entries)):
                kind = entries.read(1)
                flags = u32(entries)
                defined = not flags & 0x10
                if kind == b"\x01":  # data
                    blob(entries)
                    if defined:
                        for _ in range(3):
                            u32(entries)
                elif kind == b"\x03":  # section
                    u32(entries)
                elif kind in (b"\x00", b"\x02", b"\x04", b"\x05"):
                    index = u32(entries)
                    if defined or flags & 0x40:
                        name = blob(entries)
                        if kind == b"\x00" and defined and name == symbol:
                            yield index
                else:
                    raise ValueError("unknown linking symbol")
            if entries.read(1):
                raise ValueError("extra linking symbol bytes")

    stream = BytesIO(data)
    if stream.read(8) != b"\0asm\x01\0\0\0":
        return False
    functions = linking = imports = None
    code = uses64 = False
    while tag := stream.read(1):
        part = BytesIO(blob(stream))
        if tag == b"\0":  # custom section
            name = blob(part)
            if name == b"linking":
                if linking is not None:
                    return False
                linking = list(defined_functions(part))
            elif name == b"target_features":
                for _ in range(u32(part)):
                    prefix = part.read(1)
                    if blob(part) == b"memory64":
                        uses64 = prefix == b"+"
        elif tag == b"\x02":
            if imports is not None or functions is not None:
                return False
            imports = imported_functions(part)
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
    return (code and uses64 == memory64 and linking is not None and len(linking) == 1
            and 0 <= linking[0] - (imports or 0) < functions)


def matches_target(probe, data, *, symbol=b"probe"):
    kind = probe.kind
    if len(data) < 64 or not symbol or symbol not in data:
        return False
    if kind == "ptx":
        return ptx_has_code(probe, data, symbol)
    if kind == "xcore":
        return xcore_has_code(data, symbol)
    if kind == "spirv":
        return spirv_has_probe(data, symbol)
    if kind in ("wasm32", "wasm64"):
        try:
            return wasm_has_code(data, kind == "wasm64", symbol)
        except ValueError:
            return False
    if kind in ("macho32", "macho64"):
        return macho_has_code(probe, data, symbol)
    if kind == "coff":
        return coff_has_code(probe, data, symbol)
    if kind not in ("elf32le", "elf32be", "elf64le", "elf64be"):
        return False
    return elf_has_code(probe, data, symbol)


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
