"""Run Verum's bitcode pipeline with the trimmed host tools before packaging."""

import argparse
import os
from pathlib import Path
import subprocess
import tempfile


# File format and machine identity are properties of the requested target,
# independent of the runner executing llvm-link, opt and llc.
ELF_TARGETS = {
    "x86_64-unknown-linux-gnu": (2, "little", 62),
    "aarch64-unknown-linux-gnu": (2, "little", 183),
    "armv7-none-eabi": (1, "little", 40),
    "riscv64-unknown-elf": (2, "little", 243),
    "powerpc64le-unknown-linux-gnu": (2, "little", 21),
    "s390x-unknown-linux-gnu": (2, "big", 22),
    "bpfel": (2, "little", 247),
    "x86_64-unknown-freebsd": (2, "little", 62),
}
OTHER_TARGETS = {
    "wasm32-unknown-unknown": b"\0asm\x01\0\0\0",
    "arm64-apple-macosx13.0": bytes.fromhex("cf fa ed fe 0c 00 00 01"),
    "x86_64-apple-macosx13.0": bytes.fromhex("cf fa ed fe 07 00 00 01"),
    "x86_64-pc-windows-msvc": bytes.fromhex("64 86"),
    "aarch64-pc-windows-msvc": bytes.fromhex("64 aa"),
}


def matches_target(triple: str, data: bytes) -> bool:
    if len(data) < 64:
        return False
    if triple in OTHER_TARGETS:
        return data.startswith(OTHER_TARGETS[triple])
    bits, endian, machine = ELF_TARGETS[triple]
    return (
        data.startswith(b"\x7fELF")
        and data[4] == bits
        and data[5] == (1 if endian == "little" else 2)
        and int.from_bytes(data[16:18], endian) == 1
        and int.from_bytes(data[18:20], endian) == machine
    )


def check(sdk: Path, tmp: Path) -> None:
    def run(name: str, *args: str) -> None:
        program = sdk / "bin" / (name + (".exe" if os.name == "nt" else ""))
        subprocess.run([program, *args], cwd=tmp, check=True, timeout=90)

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
    for triple in (*ELF_TARGETS, *OTHER_TARGETS):
        name = f"{triple}.o"
        run("llc", "full.bc", f"-mtriple={triple}", "-filetype=obj", "-O3", "-o", name)
        data = (tmp / name).read_bytes()
        if not matches_target(triple, data) or b"probe" not in data:
            raise ValueError(f"{triple}: invalid object or missing probe, header {data[:20].hex()}")
        print(f"{triple}: {len(data)} bytes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sdk", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="verum-llvm-") as temporary:
        check(args.sdk.resolve(strict=True), Path(temporary))
