"""Mutation checks for the isolated Cargo product gate."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_runtime_graph as guard


PRODUCTS = {product.label: product for product in guard.PRODUCTS}
BASE = {
    "verum_lsp": "", "verum_cbgr": "smt", "verum_types": "smt",
    "verum_kernel": "", "verum_smt": "", "verum_verification": "", "z3": "", "z3-sys": "",
    "verum_vbc": "codegen,table_dispatch,compression",
}
NATIVE = {
    "verum_codegen": "aot", "verum_llvm": "", "verum_llvm_sys": "llvm,lld",
    "verum_mlir": "", "verum_mlir_sys": "", "verum_vbc": BASE["verum_vbc"] + ",mlir-jit",
}
GRAPHS = {
    "runtime": {
        "verum_cli": "runtime,verification,stdlib-sidecar",
        "verum_compiler": "embed-stdlib-source,smt-verification,stdlib-sidecar",
        "verum_dap": "", **BASE,
    },
    "native": {
        "verum_cli": "runtime,verification,stdlib-sidecar,embedded-aot",
        "verum_compiler": "embed-stdlib-source,smt-verification,stdlib-sidecar,aot",
        "verum_dap": "", **BASE, **NATIVE,
    },
    "studio": {
        "verum_workbench": "release-sdk,stdlib-sidecar",
        "verum_compiler": "embed-stdlib-source,stdlib-sidecar",
        "verum_source_proof": "", **BASE,
    },
    "cli-default": {
        "verum_cli": "default,runtime,verification,embedded-aot,embedded-studio",
        "verum_compiler": "embed-stdlib-source,smt-verification,aot",
        "verum_workbench": "mlir-jit", "verum_dap": "", "verum_source_proof": "",
        **BASE, **NATIVE,
    },
    "cli-cpu-studio": {
        "verum_cli": "runtime,verification,embedded-studio",
        "verum_compiler": "embed-stdlib-source,smt-verification",
        "verum_workbench": "", "verum_dap": "", "verum_source_proof": "", **BASE,
    },
}


def tree(packages):
    return "".join(f"{name} v0.1.0 (/path with spaces)\t{flags}\n"
                   for name, flags in packages.items())


class RuntimeGraphs(unittest.TestCase):
    def test_each_invocation_selects_one_product_and_lockfile(self):
        expected = {
            "runtime": ("verum_cli", "runtime,stdlib-sidecar"),
            "native": ("verum_cli", "runtime,embedded-aot,stdlib-sidecar"),
            "studio": ("verum_workbench", "stdlib-sidecar"),
            "cli-default": ("verum_cli", None),
            "cli-cpu-studio": ("verum_cli", "runtime,embedded-studio"),
        }
        self.assertEqual(set(PRODUCTS), expected.keys())
        for label, (package, flags) in expected.items():
            with self.subTest(label=label):
                cmd = guard.command("host", PRODUCTS[label])
                self.assertEqual(cmd[:2], ["cargo", "tree"])
                self.assertIn("--locked", cmd)
                self.assertEqual(cmd[cmd.index("--target") + 1], "host")
                self.assertEqual(cmd[cmd.index("--edges") + 1], "normal,build")
                self.assertNotIn("--workspace", cmd)
                self.assertNotIn("--all-features", cmd)
                self.assertEqual(cmd.count("-p"), 1)
                self.assertEqual(cmd[cmd.index("-p") + 1], package)
                self.assertEqual("--no-default-features" in cmd, flags is not None)
                self.assertEqual(cmd[cmd.index("--features") + 1] if "--features" in cmd else None, flags)

    def test_valid_graphs_with_repeats_and_build_variants(self):
        for label, packages in GRAPHS.items():
            with self.subTest(label=label):
                output = tree(packages) + "verum_lsp v0.1.0\t (*)\n"
                output += "verum_common v0.1.0\tstd\nverum_common v0.1.0\tstd,lsp\n"
                guard.validate(PRODUCTS[label], output)

    def test_native_edges_cannot_leak_back_via_the_editor_or_debugger(self):
        for label in ("runtime", "studio", "cli-cpu-studio"):
            for package in ("verum_codegen", "verum_tblgen", "verum_llvm_sys",
                            "verum_mlir_macro", "llvm-sys", "lld-sys"):
                with self.subTest(label=label, package=package):
                    with self.assertRaisesRegex(ValueError, package):
                        guard.validate(PRODUCTS[label], tree({**GRAPHS[label], package: ""}))

    def test_component_absence_and_unwanted_workbench_are_both_errors(self):
        for label in ("runtime", "native"):
            with self.assertRaisesRegex(ValueError, "unexpected verum_workbench"):
                guard.validate(PRODUCTS[label], tree({**GRAPHS[label], "verum_workbench": ""}))
        for label, package in [
            ("runtime", "verum_verification"), ("studio", "verum_smt"), ("native", "z3-sys"),
            ("native", "verum_codegen"), ("cli-default", "verum_mlir_sys"),
            ("cli-cpu-studio", "verum_workbench"),
        ]:
            with self.subTest(label=label, package=package):
                graph = GRAPHS[label].copy()
                del graph[package]
                with self.assertRaisesRegex(ValueError, package):
                    guard.validate(PRODUCTS[label], tree(graph))

    def test_feature_drift_despite_correct_package_names(self):
        for label, package, flag in [
            ("runtime", "verum_compiler", "smt-verification"),
            ("runtime", "verum_vbc", "codegen"),
            ("studio", "verum_compiler", "stdlib-sidecar"),
            ("studio", "verum_workbench", "release-sdk"),
            ("native", "verum_llvm_sys", "lld"),
            ("cli-default", "verum_workbench", "mlir-jit"),
            ("cli-cpu-studio", "verum_vbc", "mlir-jit"),
        ]:
            with self.subTest(label=label, package=package, flag=flag):
                graph = GRAPHS[label].copy()
                flags = set(graph[package].split(","))
                graph[package] = ",".join(sorted(flags ^ {flag}))
                # A second copy with the expected features cannot hide this mutation.
                output = tree(graph) + tree({package: GRAPHS[label][package]})
                with self.assertRaisesRegex(ValueError, f"{package}/{flag}"):
                    guard.validate(PRODUCTS[label], output)

    def test_empty_wrong_root_or_malformed_output_fails_closed(self):
        for output in ("", "invalid\n", tree(GRAPHS["studio"])):
            with self.assertRaises(ValueError):
                guard.validate(PRODUCTS["runtime"], output)


if __name__ == "__main__":
    unittest.main()
