"""Exercise source and binary selection without a platform toolchain build."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib
import unittest


ROOT = Path(__file__).resolve().parents[3]
CONFIG = tomllib.loads((ROOT / "llvm/llvm.toml").read_text())["llvm"]
VERSION = CONFIG["tag"].removeprefix("llvmorg-")


@unittest.skipUnless(shutil.which("bash") and os.name == "posix", "POSIX SDK fixtures")
class NativeSdk(unittest.TestCase):
    def setUp(self):
        storage = tempfile.TemporaryDirectory()
        self.addCleanup(storage.cleanup)
        self.root = Path(storage.name)
        self.install = self.root / "install"
        for name in ("bin", "lib", "include"):
            (self.install / name).mkdir(parents=True)
        self.clang = self.install / "lib" / ("libclang.dylib" if os.uname().sysname == "Darwin" else "libclang.so")
        self.clang.write_bytes(b"stub")
        for lib in ("LLVMCore", "LLVMTableGen", "MLIRIR", "MLIRCAPIIR", "MLIRCAPIRegisterEverything",
                    "MLIRCAPIExecutionEngine", "MLIRCAPITarget", "lldCommon", "lldELF",
                    "lldCOFF", "lldMachO", "lldWasm"):
            (self.install / "lib" / f"lib{lib}.a").write_bytes(b"stub")
        for header in ("llvm-c/Core.h", "llvm/MC/TargetRegistry.h", "llvm/TableGen/Record.h",
                       "mlir/IR/OpBase.td", "mlir-c/RegisterEverything.h", "mlir-c/ExecutionEngine.h",
                       "mlir-c/Target/LLVMIR.h", "mlir-c/IR.h", "lld/Common/Driver.h", "lld/Common/Version.h"):
            path = self.install / "include" / header
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(b"stub")
        self.header = self.install / "include/llvm/Config/llvm-config.h"
        self.header.parent.mkdir(parents=True)
        self.header.write_text(f'#define LLVM_VERSION_STRING "{VERSION}"\n')
        (self.install / "include/lld/Common/Version.inc").write_text(
            f'#define LLD_VERSION_STRING "{VERSION}"\n'
        )
        (self.install / "verum-llvm.commit").write_text(CONFIG["commit"] + "\n")
        for tool in ("llc", "opt", "llvm-link"):
            self.tool(tool, f'echo "  LLVM version {VERSION}"')
        self.config(VERSION, CONFIG["targets"])

    def tool(self, name, body):
        path = self.install / "bin" / name
        path.write_text(f"#!/bin/sh\n{body}\n")
        path.chmod(0o755)

    def config(self, version, targets):
        self.tool("llvm-config", f"""case "$1" in
        --version) echo '{version}' ;;
        --targets-built) echo '{" ".join(targets)}' ;;
        *) exit 2 ;;
        esac""")

    def invoke(self, *args):
        return subprocess.run(
            ["bash", ROOT / "llvm/build.sh", *args], text=True,
            capture_output=True, timeout=10,
            env=dict(os.environ, VERUM_LLVM_BUILD_ROOT=str(self.root), VERUM_LLVM_REBUILD="0"),
        )

    def test_reuse(self):
        for args in [(), ("--check",)]:
            result = self.invoke(*args)
            self.assertEqual(result.returncode, 0, result.stderr)

    def test_wrong_release_is_not_reused_or_packaged(self):
        self.config("21.1.8", CONFIG["targets"])
        for args in [(), ("--check",), ("--package",), ("llvmorg-21.1.8",)]:
            self.assertNotEqual(self.invoke(*args).returncode, 0)
        self.assertTrue(self.install.exists())
        self.assertFalse((self.root / "build").exists())

    def test_managed_sdk_rejects_missing_bindgen_and_codegen_inputs(self):
        for path in (self.clang, self.install / "lib/libLLVMTableGen.a",
                     self.install / "lib/libMLIRCAPIExecutionEngine.a",
                     self.install / "include/mlir/IR/OpBase.td"):
            with self.subTest(path=path):
                content = path.read_bytes()
                path.unlink()
                self.assertNotEqual(self.invoke("--check").returncode, 0)
                path.write_bytes(content)

    def test_receipt_and_managed_solver_must_match_rust_selector(self):
        stamp = self.install / "verum-llvm.commit"
        for suffix in (b"", b"\n\n", b"\r\n"):
            stamp.write_bytes(CONFIG["commit"].encode() + suffix)
            self.assertNotEqual(self.invoke("--check").returncode, 0)
        stamp.write_bytes(CONFIG["commit"].encode() + b"\n")
        self.header.write_text(self.header.read_text() + "#define LLVM_WITH_Z3 1\n")
        self.assertNotEqual(self.invoke("--check").returncode, 0)

    def test_lld_is_checked_independently_of_llvm(self):
        version = self.install / "include/lld/Common/Version.inc"
        version.unlink()
        self.assertNotEqual(self.invoke("--check").returncode, 0)
        version.write_text('#define LLD_VERSION_STRING "23.1.7"')
        self.assertNotEqual(self.invoke("--check").returncode, 0)

    def test_receipt_and_target_identity(self):
        self.config(VERSION, CONFIG["targets"][:-1])
        self.assertNotEqual(self.invoke("--check").returncode, 0)
        self.config(VERSION, CONFIG["targets"])
        (self.install / "verum-llvm.commit").write_text("0" * 40)
        self.assertNotEqual(self.invoke("--check").returncode, 0)

    def test_ambiguous_banner_and_extra_arguments(self):
        self.tool("llc", f'echo "Homebrew LLVM version {VERSION}"')
        self.assertEqual(self.invoke("--check").returncode, 0)
        self.assertNotEqual(self.invoke("--check", "other-tag").returncode, 0)
        self.tool("llc", f'echo "LLVM version {VERSION}"; echo "LLVM version 23.1.7"')
        self.assertNotEqual(self.invoke("--check").returncode, 0)

    def test_clean_requires_owned_directories(self):
        build = self.root / "build"
        build.mkdir()
        marker = build / "unrelated"
        marker.write_text("keep")
        self.assertNotEqual(self.invoke("--clean").returncode, 0)
        self.assertEqual(marker.read_text(), "keep")
        self.assertTrue(self.install.is_dir())
        (build / "CMakeCache.txt").write_text("CMAKE_PROJECT_NAME:STATIC=LLVM\n")
        (self.install / "verum-llvm.commit").unlink()
        self.assertNotEqual(self.invoke("--clean").returncode, 0)
        self.assertTrue(marker.is_file())

    def test_external_pass_and_static_library(self):
        self.tool("opt", 'echo "LLVM version 23.1.80"')
        self.assertNotEqual(self.invoke("--check").returncode, 0)
        self.tool("opt", f'echo "LLVM version {VERSION}"')
        (self.install / "lib/liblldELF.a").unlink()
        self.assertNotEqual(self.invoke("--check").returncode, 0)


if __name__ == "__main__":
    unittest.main()
