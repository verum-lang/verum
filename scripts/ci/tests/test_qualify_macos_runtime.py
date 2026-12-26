"""Platform-independent negative controls for the one-slice packaging probe."""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import qualify_macos_runtime as probe


class MacOSQualificationTests(unittest.TestCase):
    def test_address_must_refer_to_the_same_bytes_in_a_complete_section(self):
        header = "sectname __text\nsegname __TEXT\naddr 0x1000\nsize 0x4\noffset 2"
        with tempfile.TemporaryDirectory() as tmp, patch.object(probe, "run", return_value=header):
            binary = Path(tmp) / "verum"
            binary.write_bytes(b"ABcodeextra")
            original = probe.code_section(binary, "0x1000")
            binary.write_bytes(b"CDcode")
            self.assertEqual(original, probe.code_section(binary, "0x1003"))
            binary.write_bytes(b"CDcodE")
            self.assertNotEqual(original, probe.code_section(binary, "0x1003"))
            with self.assertRaisesRegex(ValueError, "outside"):
                probe.code_section(binary, "0x1004")
            binary.write_bytes(b"CDcod")
            with self.assertRaisesRegex(ValueError, "truncated"):
                probe.code_section(binary, "0x1002")

    def test_uuid_requires_exactly_one_supported_architecture(self):
        line = "UUID: 10A38F07-B846-48D6-9E71-E86F6CFB323B (arm64) verum\n"
        with patch.object(probe, "run", return_value=line):
            self.assertEqual(probe.identity("verum")[1], "arm64")
        for result in ("", line * 2, line.replace("arm64", "armv7")):
            with patch.object(probe, "run", return_value=result), self.assertRaises(ValueError):
                probe.identity("verum")

    def test_external_debug_info_must_resolve_the_command_source(self):
        for result in ("0x1000", "verum (file.rs:0)", "verum (rustc_entry.rs:35)"):
            with patch.object(probe, "run", return_value=result), self.assertRaises(ValueError):
                probe.symbolize("verum", "arm64", "0x1000")

    def test_studio_requires_its_own_source_frame(self):
        frame = "_RNvCs123_12verum_studio4main (in dwarf) (main.rs:25)"
        with patch.object(probe, "run", return_value=frame):
            self.assertEqual(probe.symbolize("dwarf", "arm64", "0x1000", "verum-studio"), frame)
            with self.assertRaises(ValueError):
                probe.symbolize("dwarf", "arm64", "0x1000", "verum-aot")
        for text in ("verum (main.rs:25)", "verum_studio (main.rs:0)",
                     "verum_studio (file.rs:25)\nother (main.rs:25)"):
            with patch.object(probe, "run", return_value=text), self.assertRaises(ValueError):
                probe.symbolize("dwarf", "arm64", "0x1000", "verum-studio")

    def test_unknown_target_name_is_refused_before_staging(self):
        with self.assertRaisesRegex(ValueError, "unexpected component"):
            probe.qualify(None, None, None, "../verum")


if __name__ == "__main__":
    unittest.main()
