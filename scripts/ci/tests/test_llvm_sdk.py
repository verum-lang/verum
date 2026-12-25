"""Negative controls for the compiler SDK emission matrix."""

from pathlib import Path
import struct
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_llvm_sdk import PROBES, check_coverage, check_lto_archive, check_lto_symbols, matches_target
from check_verum_targets import command


def profile(triple):
    return next(p for p in PROBES if p.triple == triple)


def ar_member(name, data):
    header = name.ljust(48) + str(len(data)).encode().ljust(10) + b"`\n"
    return header + data + (b"\n" if len(data) % 2 else b"")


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
        data = bytearray(144)
        data[:7] = b"\x7fELF\x01\x01\x01"
        struct.pack_into("<HH", data, 16, 1, 83)
        struct.pack_into("<I", data, 32, 52)
        struct.pack_into("<HH", data, 46, 40, 2)
        struct.pack_into("<II", data, 92 + 4, 1, 6)
        struct.pack_into("<II", data, 92 + 16, 132, 4)
        data[132:136] = b"\x00\x00\x08\x95"
        data[136:141] = b"probe"
        self.assertTrue(matches_target(avr, data))
        self.assertFalse(matches_target(avr, data, symbol=b"verum_main"))
        application = data.replace(b"probe", b"verum_main")
        self.assertTrue(matches_target(avr, application, symbol=b"verum_main"))
        self.assertFalse(matches_target(avr, application))
        self.assertFalse(matches_target(avr, application, symbol=b""))
        self.assertFalse(matches_target(profile("msp430-none-elf"), data))
        for offset, value in [(4, 2), (5, 2), (16, 2), (46, 0), (48, 5),
                              (96, 8), (100, 2), (108, 143), (112, 0), (136, 0)]:
            changed = data.copy()
            changed[offset] = value
            with self.subTest(offset=offset):
                self.assertFalse(matches_target(avr, changed))

    def test_macho_text_must_be_file_backed_inside_its_segment(self):
        for wide, target in [(True, profile("arm64-apple-ios16.0")),
                             (False, profile("arm64_32-apple-watchos8.0"))]:
            header, segment, section = (32, 72, 80) if wide else (28, 56, 68)
            row, commands = header + segment, segment + section
            start = header + commands
            data = bytearray(start + 12)
            struct.pack_into("<6I", data, 0, 0xfeedfacf if wide else 0xfeedface,
                             target.machine, 0, 1, 1, commands)
            struct.pack_into("<II", data, header, 0x19 if wide else 1, commands)
            struct.pack_into("<QQ" if wide else "<II", data, header + (40 if wide else 32), start, 12)
            struct.pack_into("<I", data, row - 8, 1)
            struct.pack_into("<16s16s", data, row, b"__text", b"__TEXT")
            size, offset, flags = (40, 48, 64) if wide else (36, 40, 56)
            struct.pack_into("<QI" if wide else "<II", data, row + size, 4, start + 8)
            struct.pack_into("<I", data, row + flags, 0x80000400)
            data[start:] = b"_probe\0\0\xc0\x03\x5f\xd6"
            self.assertTrue(matches_target(target, data))
            self.assertFalse(matches_target(target, data[:-1]))
            for pos, value in [(16, 2), (20, commands - 4), (header, 2), (header + 4, 0),
                               (header + (48 if wide else 36), 11), (row - 8, 3),
                               (row + size, 0), (row + offset, 1),
                               (row + offset, start + 9), (row + flags, 0), (row + flags, 0x80000401)]:
                changed = data.copy()
                struct.pack_into("<I", changed, pos, value)
                with self.subTest(kind=target.kind, pos=pos, value=value):
                    self.assertFalse(matches_target(target, changed))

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
        words = [0x07230203, 0x10400, 0, 5, 0, (4 << 16) | 5, 2,
                 int.from_bytes(b"prob", "little"), ord("e"), (5 << 16) | 54,
                 1, 2, 0, 3, (1 << 16) | 56, (1 << 16) | 0]
        data = struct.pack("<16I", *words)
        self.assertTrue(matches_target(target, data))
        for offset in (0, 5, 6, 9, 11, 15):
            changed = bytearray(data)
            struct.pack_into("<I", changed, offset * 4, 0)
            self.assertFalse(matches_target(target, changed))

    def test_text_assembly_backends_do_not_claim_host_objects(self):
        for name in ("nvptx64-nvidia-cuda", "xcore-unknown-unknown"):
            self.assertIn("-filetype=asm", profile(name).options())
        ptx = b".target sm_80\n.address_size 64\n.visible .func (.param .b32 r) probe() { ret; }"
        self.assertTrue(matches_target(profile("nvptx64-nvidia-cuda"), ptx))
        self.assertFalse(matches_target(profile("nvptx64-nvidia-cuda"), ptx.replace(b"80", b"50")))
        self.assertFalse(matches_target(profile("xcore-unknown-unknown"), ptx))


if __name__ == "__main__":
    unittest.main()
