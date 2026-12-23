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

    def test_other_routes_cannot_substitute_for_an_entry_module(self):
        for owner, edge in [
            ("check_project", "self.check_context_for_owner("),
            ("phase_interpret", "self.phase_context_validation("),
            ("phase_interpret_with_args", "self.phase_context_validation("),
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
