"""Check the production phase gates against mutations of the real pipeline."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_entry_points_agree_on_their_phases import EXPECTED, phase_mapping
from check_verdict_phases_reach_every_entry_point import reachable, verdict_gaps
from pipeline_calls import PIPELINE, PIPELINE_RS, calls, load_methods, methods


class PipelineCalls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.live = load_methods([*PIPELINE.glob("*.rs"), PIPELINE_RS])

    def mutate(self, owner, before, after):
        self.assertIn(before, self.live[owner])
        return {**self.live, owner: self.live[owner].replace(before, after)}

    def test_live_pipeline(self):
        self.assertEqual(verdict_gaps(self.live), [])
        actual = phase_mapping(self.live)
        self.assertEqual(actual, {k: v for k, v in EXPECTED.items() if v})
        self.assertEqual(actual["check_context_for_owner"], ("run_check_only",))

    def test_parsed_check_needs_its_real_continuation(self):
        changed = self.mutate("run_check_only", "self.check_parsed_module(", "self.skip(")
        self.assertNotIn("check_context_for_owner", phase_mapping(changed))
        self.assertNotIn("context_diagnostics", reachable(changed, "run_check_only"))
        changed = self.mutate("check_parsed_module", "self.check_context_for_owner(", "self.skip(")
        self.assertNotIn("check_context_for_owner", phase_mapping(changed))
        self.assertTrue(verdict_gaps(changed))

    def test_direct_lowerings_require_validation_before_codegen(self):
        for owner in ("compile_string_to_vbc", "run_vbc_jit", "run_vbc_aot", "run_mlir_jit", "phase_interpret"):
            changed = self.mutate(owner, "self.validate_execution_inputs(", "self.skip(")
            self.assertTrue(verdict_gaps(changed), owner)

    def test_reaching_a_validation_call_does_not_prove_error_propagation(self):
        for owner, result in [
            ("validate_execution_inputs", "ffi"),
            ("validate_execution_inputs", "diagnostics"),
            ("phase_interpret", "self.validate_execution_inputs(module)"),
            ("compile_string", "self.validate_execution_inputs(&module)"),
            ("compile_string_to_vbc", "self.validate_execution_inputs(&module)"),
            ("run_vbc_jit", "self.validate_execution_inputs(&module)"),
            ("run_vbc_aot", "self.validate_execution_inputs(&module)"),
            ("run_mlir_jit", "self.validate_execution_inputs(&module)"),
            ("compile_string", "self.phase_interpret(&module, List::new(), siblings)"),
            ("run_full_compilation", "self.phase_interpret(&module, List::new(), siblings)"),
            ("run_interpreter", "self.phase_interpret(&module, args, siblings)"),
            ("run_for_test", "self.validate_module(&module)"),
            ("run_for_test", "self.diagnostic_gate()"),
            ("compile_native_unit", "self.diagnostic_gate()"),
        ]:
            with self.subTest(owner=owner, result=result):
                changed = self.mutate(owner, f"{result}?;", f"let _ = {result};")
                self.assertEqual(calls(changed[owner]), calls(self.live[owner]))
                self.assertTrue(any(gap.startswith(owner + " ") for gap in verdict_gaps(changed)))

    def test_type_check_needs_the_real_entry_phase(self):
        for owner, entry in (
            ("collect_codegen_unit", "run_interpreter"),
            ("collect_codegen_unit", "run_for_test"),
            ("check_single_entry", "run_check_only"),
        ):
            changed = self.mutate(owner, "self.phase_type_check(", "self.skip(")
            self.assertNotIn(entry, phase_mapping(changed).get("phase_type_check", ()))
            self.assertTrue(verdict_gaps(changed))

    def test_other_routes_cannot_substitute_for_an_entry_module(self):
        for owner, edge in [
            ("check_project", "self.check_context_for_owner("),
            ("validate_execution_inputs", "self.phase_context_validation("),
            ("run_interpreter", "self.phase_interpret("),
            ("validate_execution_inputs", "self.diagnostic_gate("),
            ("validate_execution_inputs", "diagnostics?"),
            ("validate_module", "self.phase_context_validation("),
            ("phase_context_validation", "self.validate_context_for_owner("),
            ("validate_context_for_owner", "self.emit_context_diagnostics("),
            ("check_context_for_owner", "self.emit_context_diagnostics("),
            ("emit_context_diagnostics", "Self::context_diagnostics("),
            ("validate_context_local", "Self::context_diagnostics("),
            ("context_diagnostics", "phase.validate_module("),
            ("context_diagnostics", "module, targets"),
            ("check_context_for_owner", "ContextWarnings::Session"),
            ("validate_context_for_owner", "ContextWarnings::Trace"),
            ("emit_context_diagnostics", "self.session.emit_diagnostic("),
        ]:
            with self.subTest(owner=owner, edge=edge):
                self.assertTrue(verdict_gaps(self.mutate(owner, edge, "skipped(")))

    def test_unused_wrappers_comments_and_literals_do_not_create_edges(self):
        sample = methods('''
        impl<'a> CompilationPipeline<'a> {
            fn wrapper(&self) {
                // self.check_context_for_owner(module, owner);
                /* } /* nested */ Self::context_diagnostics(); */
                let _ = r#" } self.check_context_for_owner() "#;
                let _ = "Self::context_diagnostics()";
                let _ = '}';
                self
                  .active();
            }
            #[cfg(test)]
            fn active(&self) { Self::context_diagnostics(); }
            fn other(&self) { self.check_context_for_owner(); }
            fn check_context_for_owner(&self) { Self::context_diagnostics(); }
            fn context_diagnostics() {}
        }
        impl Other { fn wrapper(&self) { Self::context_diagnostics(); } }
        ''')
        self.assertEqual(calls(sample["wrapper"]), {"active"})
        self.assertFalse("context_diagnostics" in reachable(sample, "wrapper"))
        self.assertIn("context_diagnostics", reachable(sample, "other"))

    def test_cyclic_graph_and_deep_call_chain(self):
        graph = {f"method{i}": f"self.method{i + 1}();" for i in range(12)}
        graph["method12"] = "Self::method0();"
        self.assertEqual(reachable(graph, "method0"), set(graph))
        self.assertEqual(reachable(graph, "absent"), set())


if __name__ == "__main__":
    unittest.main()
