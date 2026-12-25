"""Negative controls for the compiler SDK emission matrix."""

from contextlib import redirect_stdout, redirect_stderr
from io import StringIO
import json
from pathlib import Path
import struct
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_llvm_sdk import PROBES, check_coverage, check_lto_archive, check_lto_symbols, matches_target
from check_verum_targets import command
import check_verum_targets as targets


def profile(triple):
    return next(p for p in PROBES if p.triple == triple)


def ar_member(name, data):
    header = name.ljust(48) + str(len(data)).encode().ljust(10) + b"`\n"
    return header + data + (b"\n" if len(data) % 2 else b"")


def elf(target, flags, *, symbol=b"probe", info=0x12, index=1, value=0, extent=4):
    """Small ET_REL with .text, .strtab and one named function in .symtab."""
    wide = target.kind.startswith("elf64")
    little = target.kind.endswith("le")
    order = "<" if little else ">"
    header = 64 if wide else 52
    section = struct.Struct(order + ("2I4Q2I2Q" if wide else "10I"))
    data = bytearray(header)
    data[:8] = b"\x7fELF" + bytes((2 if wide else 1, 1 if little else 2, 1,
                                   64 if target.backend == "AMDGPU" else 0))
    struct.pack_into(order + "HHI", data, 16, 1, target.machine, 1)
    data += b"\x00\x00\x08\x95"
    strings = b"\0" + symbol + b"\0"
    data += strings
    table = len(data)
    row = (struct.pack(order + "IBBHQQ", 1, info, 0, index, value, extent) if wide else
           struct.pack(order + "IIIBBH", 1, value, extent, info, 0, index))
    data += bytes(len(row)) + row
    struct.pack_into(order + ("QI5H" if wide else "II5H"), data, 40 if wide else 32,
                     len(data), flags, header, 0, 0, section.size, 4)
    data += bytes(section.size)
    data += section.pack(0, 1, 6, 0, header, 4, 0, 0, 1, 0)
    data += section.pack(0, 3, 0, 0, header + 4, len(strings), 0, 0, 1, 0)
    data += section.pack(0, 2, 0, 0, table, 2 * len(row), 2, 1, 1, len(row))
    return data


class StaticLto(unittest.TestCase):
    api = [b"lto_codegen_create", b"thinlto_create_codegen", b"lto_initialize_disassembler"]

    def test_llvm_nm_defined_external_text_on_elf_macho_and_coff(self):
        for prefix in (b"", b"_"):
            with self.subTest(prefix=prefix):
                output = b"some path/libLTOStatic.a[lto.cpp.o]:\n" + b"".join(
                    prefix + symbol + b" T 123 0\n" for symbol in self.api
                )
                check_lto_symbols(output)
                for symbol in self.api:
                    for kind in (b" U", b" t", b" D"):
                        with self.assertRaisesRegex(ValueError, symbol.decode()):
                            check_lto_symbols(output.replace(symbol + b" T", symbol + kind))

    def test_import_thunk_is_not_a_static_definition(self):
        stubs = b"".join(symbol + b" T 0 0\n" for symbol in self.api)
        for imported in (b"__imp_lto_codegen_create", b"__IMPORT_DESCRIPTOR_LTO"):
            with self.assertRaisesRegex(ValueError, "import definitions"):
                check_lto_symbols(stubs + imported + b" D 0 0\r\n")

    def test_short_import_and_truncated_archives_are_rejected(self):
        with TemporaryDirectory() as root:
            archive = Path(root) / "LTOStatic.lib"
            # Preserve COFF symbol indices and a bigobj using version 2.
            signature = b"\0\0\xff\xff"
            prefix = b"!<arch>\n" + ar_member(b"/", bytes(21)) + ar_member(b"//", b"longname")
            native = prefix + ar_member(b"/0", signature + b"\x02\0" + bytes(50))
            archive.write_bytes(native)
            check_lto_archive(archive)
            imported = ar_member(b"LTO.dll/", signature + bytes(16) + b"lto_codegen_create\0LTO.dll\0")
            for malformed in (b"!<thin>\n", b"MZ" + bytes(512), b"!<arch>\n",
                              native[:-1], native + b"junk", native + imported):
                with self.subTest(data=malformed[-16:]), self.assertRaises(ValueError):
                    archive.write_bytes(malformed)
                    check_lto_archive(archive)


class TargetEmission(unittest.TestCase):
    def test_verum_preserves_the_declared_machine_and_artifact_kind(self):
        for p in PROBES:
            with self.subTest(target=p):
                args = command("verum", p, "input file.vr", "target output")
                self.assertEqual(args[:5], ["verum", "build", "input file.vr", "--target", p.triple])
                self.assertEqual(args[5], "--emit-asm" if p.kind in {"ptx", "xcore"} else "--emit-obj")
                self.assertEqual(args[6:8], ["-o", "target output"])
                flags = (["--target-cpu", p.cpu] if p.cpu else [])
                if p.features:
                    flags.append(f"--target-features={p.features}")
                self.assertEqual(args[8:], flags)
                strict = command("verum", p, "input file.vr", "target output", strict_release=True)
                self.assertEqual(strict, args + ["--release", "--strict-codegen"])

    def test_partial_report_is_not_accepted_if_the_compiler_changes(self):
        with TemporaryDirectory() as tmp, redirect_stdout(StringIO()):
            binary, output = Path(tmp) / "verum", Path(tmp) / "report.json"
            binary.write_bytes(b"first")

            def replace_binary(path, profile, root, timeout, *, strict_release):
                self.assertTrue(strict_release)
                self.assertFalse(json.loads(output.read_text())["complete"])
                path.write_bytes(b"second")
                return {"passed": True}

            args = ["probe", "--verum", str(binary), "--output", str(output), "--strict-release"]
            with patch.object(sys, "argv", args), patch.object(targets, "PROBES", PROBES[:1]), \
                    patch.object(targets, "check", replace_binary), self.assertRaisesRegex(
                        SystemExit, "executable changed"):
                targets.main()
            report = json.loads(output.read_text())
            self.assertTrue(report["strict_release"])
            self.assertEqual(len(report["profiles"]), report["expected"])
            self.assertFalse(report["complete"])

    def test_complete_report_can_still_contain_a_failure(self):
        with TemporaryDirectory() as tmp, redirect_stdout(StringIO()):
            output = Path(tmp) / "report.json"
            args = ["probe", "--verum", sys.executable, "--output", str(output)]
            rows = [{"passed": False}, {"passed": True}]
            with patch.object(sys, "argv", args), patch.object(targets, "PROBES", PROBES[:2]), \
                    patch.object(targets, "check", side_effect=rows):
                self.assertEqual(targets.main(), 1)
            report = json.loads(output.read_text())
            self.assertTrue(report["complete"])
            self.assertEqual(report["profiles"], rows)
            self.assertEqual(report["passed"], 1)

    def test_report_must_not_replace_the_compiler(self):
        with TemporaryDirectory() as tmp, redirect_stderr(StringIO()):
            binary = Path(tmp) / "verum"
            binary.write_bytes(b"compiler")
            args = ["probe", "--verum", str(binary), "--output", str(binary)]
            with patch.object(sys, "argv", args), self.assertRaises(SystemExit) as error:
                targets.main()
            self.assertEqual(error.exception.code, 2)
            self.assertEqual(binary.read_bytes(), b"compiler")

    def test_no_partial_or_unexercised_backend_sets(self):
        configured = sorted({p.backend for p in PROBES})
        check_coverage(configured)
        for wrong in ([], configured[:-1], configured + ["unknown"], configured + ["ARM"]):
            with self.subTest(targets=wrong), self.assertRaises(ValueError):
                check_coverage(wrong)
        with self.assertRaises(ValueError):
            check_coverage(configured, PROBES + (PROBES[0],))

    def test_microcontrollers_use_specific_cpus(self):
        self.assertIn("-mcpu=cortex-m0", profile("thumbv6m-none-eabi").options())
        self.assertIn("-mcpu=cortex-m33", profile("thumbv8m.main-none-eabi").options())
        self.assertIn("-mattr=+m,+c", profile("riscv32-unknown-elf").options())
        self.assertEqual({p.cpu for p in PROBES if p.backend == "AVR"}, {"atmega328p", "atmega2560"})

    def test_elf_code_must_be_backed_by_the_file(self):
        avr = profile("avr-unknown-none")
        data = elf(avr, 0x85)
        self.assertTrue(matches_target(avr, data))
        self.assertFalse(matches_target(avr, data, symbol=b"verum_main"))
        application = elf(avr, 0x85, symbol=b"verum_main")
        self.assertTrue(matches_target(avr, application, symbol=b"verum_main"))
        self.assertFalse(matches_target(avr, application))
        self.assertFalse(matches_target(avr, application, symbol=b""))
        self.assertFalse(matches_target(profile("msp430-none-elf"), data))
        text = len(data) - 120
        for offset, value in [(4, 2), (5, 2), (16, 2), (46, 0), (48, 5),
                              (text + 4, 8), (text + 8, 2), (text + 16, 51),
                              (text + 16, 255), (text + 20, 0), (57, 0),
                              (-16, 1), (-16, 4), (-4, 0), (-4, 17)]:
            changed = data.copy()
            changed[offset] = value
            with self.subTest(offset=offset):
                self.assertFalse(matches_target(avr, changed))

    def test_elf_requires_the_named_function_not_just_a_string_and_some_code(self):
        for triple in ("s390x-unknown-linux-gnu", "mips-unknown-linux-gnu",
                       "armv7-none-eabi", "x86_64-unknown-linux-gnu"):
            p = profile(triple)
            self.assertTrue(matches_target(p, elf(p, 0)))
            for opts in [dict(info=0x11), dict(index=0), dict(index=2), dict(index=4),
                         dict(extent=0), dict(extent=5), dict(value=4), dict(symbol=b"probe_other")]:
                with self.subTest(triple=triple, opts=opts):
                    self.assertFalse(matches_target(p, elf(p, 0, **opts)))

    def test_elf_distinguishes_subtargets_with_the_same_machine_number(self):
        for a, b, flags_a, flags_b in [("gfx900", "gfx1310", 0x12c, 0x50),
                                       ("atmega328p", "atmega2560", 0x85, 0x86)]:
            first, second = [next(p for p in PROBES if p.cpu == cpu) for cpu in (a, b)]
            for wanted, other, flags in [(first, second, flags_a), (second, first, flags_b)]:
                data = elf(wanted, flags)
                self.assertTrue(matches_target(wanted, data))
                self.assertFalse(matches_target(other, data))
                if wanted.backend == "AMDGPU":
                    data[7] = 0
                    self.assertFalse(matches_target(wanted, data))
        thumb = profile("thumbv6m-none-eabi")
        self.assertTrue(matches_target(thumb, elf(thumb, 0, value=1)))
        self.assertFalse(matches_target(thumb, elf(thumb, 0)))
        rv = profile("riscv32-unknown-elf")
        self.assertTrue(matches_target(rv, elf(rv, 1)))
        self.assertFalse(matches_target(rv, elf(rv, 0)))

    def test_macho_text_must_be_file_backed_inside_its_segment(self):
        for wide, target in [(True, profile("arm64-apple-ios16.0")),
                             (False, profile("arm64_32-apple-watchos8.0"))]:
            header, segment, section = (32, 72, 80) if wide else (28, 56, 68)
            row, commands = header + segment, segment + section + 48
            start = header + commands
            table = start + 12
            strings = table + (16 if wide else 12)
            data = bytearray(strings + 8)
            struct.pack_into("<6I", data, 0, 0xfeedfacf if wide else 0xfeedface,
                             target.machine, 0, 1, 3, commands)
            struct.pack_into("<II", data, header, 0x19 if wide else 1, segment + section)
            struct.pack_into("<QQ" if wide else "<II", data, header + (40 if wide else 32), start, 12)
            struct.pack_into("<I", data, row - 8, 1)
            struct.pack_into("<16s16s", data, row, b"__text", b"__TEXT")
            size, offset, flags = (40, 48, 64) if wide else (36, 40, 56)
            struct.pack_into("<QI" if wide else "<II", data, row + size, 4, start + 8)
            struct.pack_into("<I", data, row + flags, 0x80000400)
            struct.pack_into("<6I", data, start - 48, 0x32, 24, 2 if wide else 4, 0, 0, 0)
            struct.pack_into("<6I", data, start - 24, 2, 24, table, 1, strings, 8)
            data[start + 8:table] = b"\xc0\x03\x5f\xd6"
            struct.pack_into("<IBBHI", data, table, 1, 0x0f, 1, 0, 0)
            data[strings:] = b"\0_probe\0"
            self.assertTrue(matches_target(target, data))
            self.assertFalse(matches_target(target, data[:-1]))
            self.assertFalse(matches_target(profile("arm64-apple-macosx13.0"), data))
            for pos, value in [(16, 2), (20, commands - 4), (header, 2), (header + 4, 0),
                               (header + (48 if wide else 36), 11), (row - 8, 3),
                               (row + size, 0), (row + offset, 1),
                               (start - 20, 16), (start - 12, 2), (table, 2),
                               (table + 4, 0x0101), (table + 4, 0x020f), (table + 8, 4),
                               (row + offset, start + 9), (row + flags, 0), (row + flags, 0x80000401)]:
                changed = data.copy()
                struct.pack_into("<I", changed, pos, value)
                with self.subTest(kind=target.kind, pos=pos, value=value):
                    self.assertFalse(matches_target(target, changed))

    def test_coff_follows_inline_and_long_function_names_to_code(self):
        for p in (profile("x86_64-pc-windows-msvc"), profile("i686-pc-windows-msvc")):
            for symbol in (b"probe", b"verum_main"):
                name = b"_" + symbol if p.machine == 0x14c else symbol
                data = bytearray(64)
                struct.pack_into("<HHIII", data, 0, p.machine, 1, 0, 64, 1)
                struct.pack_into("<8s8xII12xI", data, 20, b".text", 4, 60, 0x60000020)
                data[60:] = b"\x31\xc0\x90\xc3"
                raw = name if len(name) <= 8 else struct.pack("<II", 0, 4)
                strings = b"" if len(name) <= 8 else name + b"\0"
                data += struct.pack("<8sIhHBBI", raw, 0, 1, 0x20, 2, 0, 4 + len(strings)) + strings
                self.assertTrue(matches_target(p, data, symbol=symbol))
                for pos, value in [(12, 3), (36, 5), (40, 59), (59, 0x40), (72, 4),
                                   (76, 0), (76, 2), (78, 0), (80, 3), (81, 2), (82, 128)]:
                    changed = data.copy()
                    changed[pos] = value
                    with self.subTest(symbol=symbol, pos=pos):
                        self.assertFalse(matches_target(p, changed, symbol=symbol))

    def test_wasm_rejects_incomplete_or_empty_code_with_intact_metadata(self):
        def section(tag, payload):
            # Five-byte ULEB128 size as written by LLVM.
            return bytes((tag, 128 | len(payload), 128, 128, 128, 0)) + payload

        wasm32, wasm64 = profile("wasm32-unknown-unknown"), profile("wasm64-unknown-unknown")
        head = b"\0asm\x01\0\0\0" + section(0, b"\x07linking\x02\x08\x0a\x01\0\0\0\x05probe")
        head += section(0, b"\x04note" + b"toolchain")
        head += section(1, b"\x01\x60\x01\x7f\x01\x7f") + section(3, b"\x01\0")
        code = section(10, b"\x01\x04\0\x20\0\x0b")
        feature = section(0, b"\x0ftarget_features\x01+\x08memory64")
        good = head + code
        self.assertTrue(matches_target(wasm32, good))
        self.assertTrue(matches_target(wasm64, good + feature))
        self.assertFalse(matches_target(wasm64, good))
        self.assertFalse(matches_target(wasm32, good + feature))
        name = b"\x01\0\0\0\x05probe"
        second = good.replace(name, b"\x01\0\0\x01\x05probe")
        function_import = section(2, b"\x01\x03env\x01f\x00\x00")

        def with_import(data):
            return data.replace(section(3, b"\x01\0"), function_import + section(3, b"\x01\0"))

        self.assertFalse(matches_target(wasm32, second))
        self.assertFalse(matches_target(wasm32, with_import(good)))
        self.assertTrue(matches_target(wasm32, with_import(second)))
        for kind, flags in [(2, 0), (0, 0x50)]:
            changed = good.replace(name, bytes((1, kind, flags, 0, 5)) + b"probe")
            self.assertFalse(matches_target(wasm32, changed))
        for bad in [head, good[:-1], good + code, good + b"\0\x80", good.replace(b"linking", b"comment"),
                    head + section(10, b"\x00"), head + section(10, b"\x01\x02\0\x0b"),
                    head + section(10, b"\x02\x04\0\x20\0\x0b"), head + section(10, b"\x01\x05\0\x20\0\x0b"),
                    good[:-1] + b"\x00", head + b"\x0a\x80\x80\x80\x80\x10"]:
            self.assertGreaterEqual(len(bad), 64)
            self.assertIn(b"probe", bad)
            with self.subTest(suffix=bad[-12:]):
                self.assertFalse(matches_target(wasm32, bad))

    def test_header_only_is_not_a_program(self):
        for p in PROBES:
            with self.subTest(p=p):
                self.assertFalse(matches_target(p, b"probe"))
                self.assertFalse(matches_target(p, b"probe" + bytes(128)))

    def test_spirv_name_must_refer_to_the_emitted_function(self):
        target = profile("spirv64-unknown-unknown")
        header = [0x07230203, 0x10400, 0, 8, 0, (3 << 16) | 14, 2, 2,
                  (4 << 16) | 5, 2, int.from_bytes(b"prob", "little"), ord("e")]
        function = [(5 << 16) | 54, 1, 2, 0, 3]
        body = [(2 << 16) | 248, 4, (2 << 16) | 254, 5]
        end = [(1 << 16) | 56]

        def encode(words):
            return struct.pack(f"<{len(words)}I", *words)

        data = encode(header + function + body + end)
        self.assertTrue(matches_target(target, data))
        for offset in (0, 5, 6, 8, 9, 12, 14, 17, 18, 19, 20, 21):
            changed = bytearray(data)
            struct.pack_into("<I", changed, offset * 4, 0)
            self.assertFalse(matches_target(target, changed))
        other = function.copy()
        other[2] = 6
        for bad in (function + end, function + body, function + body[2:] + end,
                    function + end + other + body + end):
            self.assertFalse(matches_target(target, encode(header + bad)))

    def test_text_assembly_backends_do_not_claim_host_objects(self):
        for name in ("nvptx64-nvidia-cuda", "xcore-unknown-unknown"):
            self.assertIn("-filetype=asm", profile(name).options())
        ptx = b".target sm_80\n.address_size 64\n.visible .func (.param .b32 r) probe() { ret; }"
        self.assertTrue(matches_target(profile("nvptx64-nvidia-cuda"), ptx))
        self.assertFalse(matches_target(profile("nvptx64-nvidia-cuda"), ptx.replace(b"80", b"50")))
        self.assertFalse(matches_target(profile("xcore-unknown-unknown"), ptx))
        for bad in (ptx.replace(b"sm_80", b"sm_800"), ptx.replace(b"64", b"640"),
                    ptx.replace(b"ret;", b"/* ret; */"), ptx.replace(b".visible", b"// .visible"),
                    ptx.replace(b"probe()", b"probe();\n.func unrelated()"),
                    ptx.replace(b"probe()", b"probe() { }\n.func unrelated()")):
            self.assertFalse(matches_target(profile("nvptx64-nvidia-cuda"), bad))
        xcore = b".cc_top probe.function,probe\nprobe: # @probe\nretsp 0\n.cc_bottom probe.function\n"
        target = profile("xcore-unknown-unknown")
        self.assertTrue(matches_target(target, xcore))
        self.assertFalse(matches_target(target, xcore.replace(b"retsp", b"# retsp") + b"retsp 0"))


if __name__ == "__main__":
    unittest.main()
