#!/usr/bin/env python3
"""Exercise the production prepass gate against exact and mutated source copies."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
GATE = Path("scripts/ci/check_bake_prepass_parity.py")
CODEGEN = Path("crates/verum_vbc/src/codegen/mod.rs")
INTERFACE = CODEGEN.with_name("declaration_interface.rs")
BOOTSTRAP = Path("crates/verum_compiler/src/pipeline/stdlib_bootstrap.rs")
BAKE_CALL = ".collect_owned_unit_declarations(ast_modules)"


class BakePrepassBoundaryTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="verum-prepass-gate-")
        self.addCleanup(temporary.cleanup)
        self.repo = Path(temporary.name)
        for relative in (GATE, CODEGEN, INTERFACE, BOOTSTRAP):
            destination = self.repo / relative
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes((ROOT / relative).read_bytes())

    def replace_once(self, relative, before, after):
        path = self.repo / relative
        source = path.read_text(encoding="utf-8")
        self.assertEqual(source.count(before), 1, f"fixture anchor: {before}")
        path.write_text(source.replace(before, after, 1), encoding="utf-8")

    def run_gate(self):
        # These are source-gate inputs, not Rust programs to compile. Running
        # the copied production script preserves its real path discovery and
        # command-line exit status without touching either production source.
        return subprocess.run(
            [sys.executable, str(self.repo / GATE)],
            cwd=self.repo, text=True, stdout=subprocess.PIPE,
            stderr=subprocess.PIPE, timeout=10,
        )

    def assert_refused(self, diagnostic):
        result = self.run_gate()
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn(diagnostic, result.stdout)

    def test_current_sources_are_classified(self):
        result = self.run_gate()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("pre-pass(es) classified", result.stdout)

    def test_multiline_call_and_comments_do_not_change_the_result(self):
        self.replace_once(
            BOOTSTRAP, BAKE_CALL,
            ".collect_owned_unit_declarations(\n"
            "                /* codegen.collect_ignored() */ ast_modules,\n"
            "            )",
        )
        result = self.run_gate()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_new_shared_collector_is_refused(self):
        call = "self.collect_owned_unit_declarations(&owned)"
        self.replace_once(
            CODEGEN, call,
            "self.collect_unclassified_regression(files);\n        " + call,
        )
        self.assert_refused("UNCLASSIFIED pre-pass `collect_unclassified_regression`")

    def test_new_grouped_collector_is_refused(self):
        call = "codegen.register_declared_type_aliases(module)"
        self.replace_once(
            CODEGEN, call,
            "{ codegen\n                    .collect_unclassified_nested(module); " + call + " }",
        )
        self.assert_refused("UNCLASSIFIED pre-pass `collect_unclassified_nested`")

    def test_removed_prepass_leaves_a_stale_entry(self):
        call = "self.collect_source_module_owners(std::slice::from_ref(item), &owner);"
        self.replace_once(CODEGEN, call, "")
        self.assert_refused("STALE COVERAGE entry `collect_source_module_owners`")

    def test_detached_prepasses_are_refused_even_when_their_helper_exists(self):
        self.replace_once(CODEGEN, "self.run_owned_declaration_prepasses(files)", "Ok(())")
        self.assert_refused("STALE COVERAGE entry `run_owned_declaration_prepasses`")

    def test_unscoped_prepass_is_refused(self):
        self.replace_once(
            CODEGEN,
            "self.with_owned_source_scope(parent, module, |codegen|\n"
            "                codegen.claim_unit_source_type_identities(&[module]))",
            "self.claim_unit_source_type_identities(&[module])",
        )
        self.assert_refused("Missing source scope for `claim_unit_source_type_identities`")

    def test_selected_file_roster_cannot_be_bypassed(self):
        self.replace_once(
            CODEGEN, "self.prepare_owned_unit_declarations(&active)",
            "self.prepare_owned_unit_declarations(files)",
        )
        self.assert_refused("must consume the active source owners")

    def test_source_wrapper_cannot_drop_the_roster(self):
        self.replace_once(
            CODEGEN, "self.collect_owned_unit_declarations(&owned)",
            "self.collect_owned_unit_declarations(&[])",
        )
        self.assert_refused("The source collector must forward the owned modules")

    def test_duplicate_shared_pass_is_refused(self):
        call = "self.collect_module_exports(&owner, module);"
        self.replace_once(CODEGEN, call, call + "\n            " + call)
        self.assert_refused("Changed pass order or multiplicity")

    def test_direct_bootstrap_collector_is_refused(self):
        self.replace_once(
            BOOTSTRAP, BAKE_CALL,
            ".collect_unclassified_bootstrap(ast_modules);\n        codegen" + BAKE_CALL,
        )
        self.assert_refused("the bake calls `codegen.collect_unclassified_bootstrap(...)` directly")

    def test_comment_or_string_cannot_supply_a_missing_bake_call(self):
        self.replace_once(
            BOOTSTRAP, BAKE_CALL,
            '.skip(ast_modules); // codegen' + BAKE_CALL + '\n'
            '        let message = r#"codegen' + BAKE_CALL + '"#;\n        Ok(())',
        )
        self.assert_refused("expected exactly one `codegen.collect_owned_unit_declarations(ast_modules)`")

    def test_bootstrap_cannot_drop_file_owners(self):
        self.replace_once(BOOTSTRAP, BAKE_CALL, ".collect_unit_declarations(ast_modules)")
        self.assert_refused("the bake calls `codegen.collect_unit_declarations(...)` directly")

    def test_declaration_interface_cannot_diverge(self):
        self.replace_once(
            INTERFACE, ".collect_owned_unit_declarations(sources)", ".collect_unit_declarations(sources)",
        )
        self.assert_refused("the declaration interface calls `self.collect_unit_declarations(...)` directly")

    def test_bootstrap_must_run_the_executable_collector(self):
        self.replace_once(BOOTSTRAP, "self.compile_core_module_from_ast(", "self.other_compiler(")
        self.assert_refused("Expected ordered stdlib phases")


if __name__ == "__main__":
    unittest.main()
