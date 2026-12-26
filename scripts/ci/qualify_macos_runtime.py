#!/usr/bin/env python3
"""Measure a local, ad-hoc signed distribution copy. Never sign a release.

Keep the input executable and its DWARF file. Use the same --verum inputs
with measure_script_runtime.py after qualification. The new directory must
not exist. This tool deliberately accepts only thin, linker-signed binaries.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def require(condition, message):
    if not condition:
        raise ValueError(message)


def run(*command):
    return subprocess.run(command, check=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True).stdout


def identity(path):
    lines = run("dwarfdump", "--uuid", path).splitlines()
    require(len(lines) == 1, f"expected one Mach-O slice in {path}")
    match = re.fullmatch(r"UUID: ([A-Fa-f0-9-]{36}) \((arm64|x86_64)\) .+", lines[0])
    require(match, f"expected one supported macOS UUID in {path}")
    return match.groups()


def file_record(path):
    digest = hashlib.sha256()
    with path.open("rb") as src:
        for chunk in iter(lambda: src.read(1024 * 1024), b""):
            digest.update(chunk)
    return {"bytes": path.stat().st_size, "sha256": digest.hexdigest()}


def linkage(path):
    def table(*command):
        header, *body = run(*command, path).splitlines()
        require(header.startswith(str(path)) and body, f"invalid {command[0]} output")
        return body

    links = table("otool", "-L")
    imports = table("dyld_info", "-imports")
    exports = table("dyld_info", "-exports")
    require(len(imports) > 2 and len(exports) > 2, "missing dynamic link information")
    return {"libraries": links, "imports": imports, "exports": exports}


def code_section(binary, address):
    # The DWARF lives outside the executable. A matching UUID alone would
    # not catch an accidentally modified instruction at the sampled PC.
    text = re.findall(
        r"sectname __text\s+segname __TEXT\s+addr (0x[\da-fA-F]+)"
        r"\s+size (0x[\da-fA-F]+)\s+offset (\d+)", run("otool", "-l", binary))
    require(len(text) == 1, "expected one __TEXT,__text section")
    start, size, offset = (int(value, 0) for value in text[0])
    require(start <= int(address, 16) < start + size, "probe outside executable text")
    digest = hashlib.sha256()
    with binary.open("rb") as stream:
        stream.seek(offset)
        remaining = size
        while remaining:
            data = stream.read(min(1024 * 1024, remaining))
            require(data, "truncated text section")
            digest.update(data)
            remaining -= len(data)
    return {"start": start, "bytes": size, "sha256": digest.hexdigest()}


def source_probe(binary, component):
    # Use a local text symbol which the staged copy will actually lose.
    # Pass its unslid VM address and the external DWARF explicitly.
    symbol = (rb"__RNvCs\w+_12verum_studio4main$" if component == "verum-studio"
              else rb"__RNvNtNtCs\w+_5verum8commands4file\d+")
    with subprocess.Popen(["nm", "-n", binary], stdout=subprocess.PIPE) as nm:
        for line in nm.stdout:
            fields = line.split()
            if len(fields) == 3 and fields[1] == b"t" and re.match(symbol, fields[2]):
                address = hex(int(fields[0], 16))
                break
        else:
            raise ValueError(f"missing local {component} symbol")
    return address, code_section(binary, address)


def symbolize(dwarf, arch, address, component="verum"):
    result = run("atos", "-arch", arch, "-o", dwarf, "-i", address).strip()
    source = r"main\.rs:[1-9]\d*" if component == "verum-studio" else r"file\.rs:[1-9]\d*"
    owner = "verum_studio" if component == "verum-studio" else "verum"
    require(any(owner in line and re.search(source, line) for line in result.splitlines()),
            f"expected a named Rust frame for {address}, got {result!r}")
    return result


def qualify(binary, dwarf, destination, component="verum"):
    require(component in ("verum", "verum-aot", "verum-studio"), "unexpected component")
    require(sys.platform == "darwin", "requires the macOS toolchain")
    require(not destination.exists(), "choose a fresh qualification directory")
    before = file_record(binary)
    uuid, arch = identity(binary)
    require(identity(dwarf) == (uuid, arch), "dSYM mismatch")
    signature = run("codesign", "-dvv", binary)
    require("adhoc,linker-signed" in signature and "Signature=adhoc" in signature,
            "requires a local ad-hoc linker signature")
    run("codesign", "--verify", "--strict", binary)
    original = linkage(binary)
    address, text = source_probe(binary, component)
    with tempfile.TemporaryDirectory(dir=destination.parent) as tmp:
        path = Path(tmp) / component
        run("env", "-u", "STRIP_NLISTS", "xcrun", "strip", "-S", "-x",
            "-o", path, binary)
        path.chmod(0o755)
        run("codesign", "--force", "--sign", "-", "--timestamp=none", path)
        run("codesign", "--verify", "--strict", path)
        require(identity(path) == (uuid, arch), "UUID or CPU changed")
        require(linkage(path) == original, "linked libraries, imports or exports changed")
        require(code_section(path, address) == text, "executable text or addresses changed")
        frame = symbolize(dwarf, arch, address, component)
        flag = "--help" if component == "verum-studio" else "--version"
        require(run(path, flag) == run(binary, flag), f"{flag} output changed")
        after = file_record(path)
        require(after["bytes"] < before["bytes"], "no size reduction")
        require(file_record(binary) == before, "input changed during staging")
        report = {
            "uuid": uuid, "architecture": arch, "original": before, "staged": after,
            "dwarf": file_record(dwarf), "local_frame": frame, "vm_address": address,
            "text": text,
            "saved_bytes": before["bytes"] - after["bytes"],
            "linkage_sha256": hashlib.sha256(json.dumps(original).encode()).hexdigest(),
        }
        destination.mkdir()
        os.rename(path, destination / component)
        return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, required=True)
    parser.add_argument("--component", choices=("verum", "verum-aot", "verum-studio"), default="verum")
    parser.add_argument("--dwarf", type=Path, required=True, help="DWARF file inside .dSYM")
    parser.add_argument("--destination", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(qualify(args.binary.resolve(strict=True), args.dwarf.resolve(strict=True),
                             args.destination.absolute(), args.component), indent=2))
