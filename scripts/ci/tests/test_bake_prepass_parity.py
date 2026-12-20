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
PRECOMPILE = Path("crates/verum_compiler/src/precompile.rs")
PRECOMPILER = Path("crates/verum_stdlib_precompiler/src/main.rs")
BAKE_CALL = ".collect_owned_unit_declarations(ast_modules.as_slice())"
GRAPH_CALL = ".collect_owned_declaration_interface_with_blankets(&sources, true)"
WORKER_CALL = "let outcome = compile_core_module_from_snapshot("


class BakePrepassBoundaryTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="verum-prepass-gate-")
        self.addCleanup(temporary.cleanup)
        self.repo = Path(temporary.name)
        for relative in (GATE, CODEGEN, INTERFACE, BOOTSTRAP, PRECOMPILE, PRECOMPILER):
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
            "                /* codegen.collect_ignored() */ ast_modules.as_slice(),\n"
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
        self.assert_refused("expected exactly one `codegen.collect_owned_unit_declarations(ast_modules.as_slice())`")

    def test_nested_comment_cannot_supply_a_missing_bake_call(self):
        self.replace_once(BOOTSTRAP, BAKE_CALL, ".skip() /* /* previous call */ codegen" + BAKE_CALL + " */")
        self.assert_refused("expected exactly one `codegen.collect_owned_unit_declarations(ast_modules.as_slice())`")

    def test_arguments_cannot_come_from_a_different_receiver(self):
        self.replace_once(BOOTSTRAP, BAKE_CALL, ".collect_owned_unit_declarations(&[])?; other_codegen" + BAKE_CALL)
        self.assert_refused("expected exactly one `codegen.collect_owned_unit_declarations(ast_modules.as_slice())`")

    def test_bootstrap_cannot_drop_file_owners(self):
        self.replace_once(BOOTSTRAP, BAKE_CALL, ".collect_unit_declarations(ast_modules)")
        self.assert_refused("the bake calls `codegen.collect_unit_declarations(...)` directly")

    def test_declaration_interface_cannot_diverge(self):
        self.replace_once(
            INTERFACE, ".collect_owned_unit_declarations(sources)", ".collect_unit_declarations(sources)",
        )
        self.assert_refused("the declaration interface calls `self.collect_unit_declarations(...)` directly")

    def test_precompiler_must_enter_the_checked_pipeline(self):
        self.replace_once(PRECOMPILE, ".compile_core_with_origin(Some(&origin))", ".compile_core()")
        self.assert_refused("expected exactly one `pipeline.compile_core_with_origin(Some(&origin))`")

    def test_precompiler_cannot_skip_the_archive_producer(self):
        self.replace_once(PRECOMPILER, "precompile::precompile_stdlib(&cfg)", "precompile::other(&cfg)")
        self.assert_refused("The stdlib precompiler must invoke precompile_stdlib once")

    def test_unused_precompiler_worker_does_not_count(self):
        self.replace_once(PRECOMPILER, ".spawn(run)", ".spawn(other)")
        self.assert_refused("The stdlib precompiler must run its worker")

    def test_bootstrap_must_build_the_graph_before_workers(self):
        self.replace_once(BOOTSTRAP, "self.collect_core_declaration_interfaces(", "self.other_graph(")
        self.assert_refused("Expected ordered stdlib phases")

    def change_bootstrap(self, anchor, before, replacement):
        path = self.repo / BOOTSTRAP
        source = path.read_text(encoding="utf-8")
        self.assertEqual(source.count(anchor), 1, f"fixture anchor: {anchor}")
        offset = source.index(anchor) + len(anchor)
        self.assertIn(before, source[offset:])
        path.write_text(source[:offset] + source[offset:].replace(before, replacement, 1), encoding="utf-8")

    def test_bootstrap_must_run_the_executable_collector(self):
        self.change_bootstrap("if workers <= 1 {", WORKER_CALL, "let outcome = other_compiler(")
        self.assert_refused("The serial branch must pass the matching files")

    def test_serial_calls_cannot_replace_a_parallel_worker(self):
        self.change_bootstrap(".into_par_iter()", WORKER_CALL, "let outcome = other_compiler(")
        self.replace_once(BOOTSTRAP, WORKER_CALL, WORKER_CALL + "&snapshot); " + WORKER_CALL)
        self.assert_refused("The parallel branch must pass the matching files")

    def test_worker_must_receive_the_source_files_for_its_module(self):
        self.change_bootstrap("if workers <= 1 {", "files.as_slice(),", "&[],")
        self.assert_refused("The serial branch must pass the matching files")

    def test_worker_must_preserve_source_ownership(self):
        self.change_bootstrap("fn compile_core_module_from_snapshot(",
                              "file.owner.as_str(), &file.ast", "module.name.as_str(), &file.ast")
        self.assert_refused("The snapshot worker must collect every file with its source owner")

    def test_graph_must_preserve_source_ownership(self):
        self.change_bootstrap("fn collect_core_declaration_interfaces(",
                              "file.owner.as_str(), &file.ast", "module.name.as_str(), &file.ast")
        self.assert_refused("The declaration graph must collect every file with its source owner")

    def test_interface_cannot_drop_graph_owners(self):
        self.replace_once(BOOTSTRAP, GRAPH_CALL, GRAPH_CALL.replace("&sources", "&[]"))
        self.assert_refused("expected exactly one `declarations.collect_owned_declaration_interface_with_blankets")

    def test_stdlib_interface_must_include_blankets(self):
        self.replace_once(BOOTSTRAP, GRAPH_CALL, GRAPH_CALL.replace("true", "false"))
        self.assert_refused("expected exactly one `declarations.collect_owned_declaration_interface_with_blankets")

    def test_interface_must_forward_blanket_policy(self):
        self.replace_once(INTERFACE, "self.register_pending_default_methods(include_blankets)",
                          "self.register_pending_default_methods(false)")
        self.assert_refused("expected exactly one `self.register_pending_default_methods(include_blankets)`")

    def test_regular_interface_must_use_the_same_collector(self):
        self.replace_once(INTERFACE, ".collect_owned_declaration_interface_with_blankets(sources, false)",
                          ".other_declarations(sources)")
        self.assert_refused("expected exactly one `self.collect_owned_declaration_interface_with_blankets")

    def test_workers_must_import_frozen_blankets(self):
        self.replace_once(BOOTSTRAP, "codegen.import_blanket_impls(&snapshot.blanket_impls);", "")
        self.assert_refused("expected exactly one `codegen.import_blanket_impls(&snapshot.blanket_impls)`")

    def test_snapshot_must_carry_the_blankets(self):
        self.replace_once(BOOTSTRAP, "blanket_impls: std::mem::take(&mut self.global_blanket_impl_registry)",
                          "blanket_impls: Vec::new()")
        self.assert_refused("The snapshot must carry the graph's blanket implementations")

    def test_executable_collector_cannot_run_twice(self):
        self.replace_once(BOOTSTRAP, BAKE_CALL, BAKE_CALL + "?; codegen" + BAKE_CALL)
        self.assert_refused("expected exactly one `codegen.collect_owned_unit_declarations(ast_modules.as_slice())`")

    def test_snapshot_collection_cannot_follow_body_compilation(self):
        compile_call = ".compile_owned_unit_items(ast_modules.as_slice(), ItemFailurePolicy::Strict)"
        self.replace_once(BOOTSTRAP, BAKE_CALL, ".temporary()")
        self.replace_once(BOOTSTRAP, compile_call, BAKE_CALL)
        self.replace_once(BOOTSTRAP, ".temporary()", compile_call)
        self.assert_refused("Changed stdlib pass order")


if __name__ == "__main__":
    unittest.main()
