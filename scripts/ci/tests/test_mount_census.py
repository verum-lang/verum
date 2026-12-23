"""Exercise positive and negative source mount controls without a baked SDK."""
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_test_mounts_resolve as census


class SourceMounts(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.core = self.root / "core"
        self.tests = self.root / "core-tests"
        self.core.mkdir()
        self.tests.mkdir()
        change = patch.multiple(census, CORE=self.core, TESTS=self.tests, REPO=self.root, _cache={})
        change.start()
        self.addCleanup(change.stop)
        census.local_names.cache_clear()
        self.addCleanup(census.local_names.cache_clear)

    def test_named_and_glob_exports_are_bounded_and_do_not_export_private_helpers(self):
        folder = self.core / "facade"
        folder.mkdir()
        (folder / "mod.vr").write_text("""
            public mount .impls.*;
            public mount .values.Label as Renamed;
            mount .values.Hidden;
            public module nested {
                public mount core.values.Other;
            }
            // public mount .values.Fake;
            public let example: Text = "public mount .values.NotCode;";
        """)
        (folder / "impls.vr").write_text("""
            public mount core.facade.*;
            public pure fn checked() -> Int { 1 }
            public meta fn width() -> Int { 1 }
            fn hidden() -> Int { 0 }
        """)
        (folder / "values.vr").write_text("public type Label is (Int);\n")
        seen = census.module_names("core.facade")
        self.assertTrue({"Renamed", "checked", "width"} <= seen)
        self.assertFalse({"Label", "Hidden", "Other", "Fake", "NotCode", "hidden"} & seen)

    def test_scope_and_sum_annotations_do_not_mask_missing_imports(self):
        (self.core / "plan.vr").write_text("""
            public(in core.plan) fn prepare() {}
            @deterministic_fp(strict) public fn sinf(x: Float32) -> Float32 { x }
            public let marker: Char = '{';
            public context type Logger is protocol {};
            public type Step is Start // Some prose; not the end of the type.
                | Finish;
        """)
        (self.tests / "plan_test.vr").write_text('''
            /* mount core.plan.MissingInProse; */
            mount core.plan.{prepare, sinf, Logger, Finish, marker, Missing};
            const MSG: Text = """
                mount core.plan.InALiteral;
            """;
        ''')
        self.assertEqual(census.unresolved(), {"core-tests/plan_test.vr": ["core.plan.Missing"]})

    def test_context_protocol_exports_its_name_but_not_its_methods(self):
        (self.core / "device.vr").write_text("""
            public context protocol ComputeDevice {
                fn device_type() -> DeviceId;
            }
            public context type Logger is protocol {};
            public context Clock {}
            public async context Sender {}
            public context async Receiver {}
            // public context protocol Commented {}
        """)
        self.assertEqual(
            census.module_names("core.device"),
            {"ComputeDevice", "Logger", "Clock", "Sender", "Receiver"},
        )

    def test_extern_abi_and_ffi_annotations_preserve_source_names_and_visibility(self):
        (self.core / "api.vr").write_text("public mount core.host.*;\n")
        (self.core / "host.vr").write_text('''
            @ffi("kernel32.dll")
            extern "system" {
                public fn GetCurrentProcessId() -> UInt32;
                @ffi_name("ForeignName") public fn local_name() -> UInt32;
                fn private_helper();
                @ffi_name("Scoped") public(in core.host) fn scoped_helper();
            }
            extern
                "C"
            { public fn first(); public fn second(); }
            extern { public fn default_abi(); }
            public module nested {
                extern "C" {
                    public fn hidden();
                }
            }
            public let prose: Text = """
                extern "C" { public fn in_prose(); }
            """;
        ''')
        (self.tests / "host_test.vr").write_text("""
            mount core.host.GetCurrentProcessId;
            mount core.api.{GetCurrentProcessId, local_name, first, second, default_abi,
                            ForeignName, private_helper, scoped_helper, hidden, in_prose, Missing};
        """)
        self.assertEqual(census.unresolved(), {"core-tests/host_test.vr": [
            "core.api.ForeignName", "core.api.private_helper",
            "core.api.scoped_helper", "core.api.hidden",
            "core.api.in_prose", "core.api.Missing",
        ]})


if __name__ == "__main__":
    unittest.main()
