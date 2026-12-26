"""Scoped support never upgrades a goal's proof status."""
import itertools
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_gst_grounding as grounding


def model(rules, goals=("a", "b"), premises=("r",)):
    return {"schema": "gst-canon-model/1", "intermediates": [],
            "goals": [{"id": "goal:" + g, "premises": ["prem:" + p for p in premises],
                       "role": "theorem", "status": "verified"} for g in goals],
            "support_rules": [{"id": f"rule:{i}", "kind": "derivation",
                               "conclusion": head, "premises": ps}
                              for i, (head, ps) in enumerate(rules)]}


def parse(m, roots=("prem:r",)):
    return grounding.Problem.parse(json.dumps(m).encode(), roots)


class Grounding(unittest.TestCase):
    def test_every_blocked_alternative_needs_its_own_witness(self):
        p = parse(model([("goal:a", ["goal:b"]), ("goal:b", ["goal:a"]),
                         ("goal:a", ["prem:r", "goal:a"])]))
        e = p.derive()
        p.check(e)
        self.assertEqual(e["blocked"]["goal:a"], {"rule:0": "goal:b", "rule:2": "goal:a"})
        for reasons in [{"rule:0": "goal:b"}, {"rule:0": "goal:b", "rule:2": "prem:r"},
                        {"rule:0": "goal:b", "rule:2": "goal:b"}]:
            e["blocked"]["goal:a"] = reasons
            with self.assertRaises(ValueError):
                p.check(e)

    def test_a_complete_alternative_breaks_a_cycle(self):
        p = parse(model([("goal:a", ["goal:b"]), ("goal:b", ["goal:a"]),
                         ("goal:a", ["prem:r"])]))
        e = p.derive()
        p.check(e)
        self.assertEqual(e["blocked"], {})
        self.assertEqual(e["reached"]["goal:b"]["rank"], 2)
        e["reached"]["goal:b"]["rank"] = 1
        with self.assertRaisesRegex(ValueError, "lower-ranked"):
            p.check(e)
        e["reached"]["goal:b"]["rank"] = True
        with self.assertRaisesRegex(ValueError, "invalid rank"):
            p.check(e)

    def test_no_roots_cannot_bootstrap_a_cycle_or_theorem_label(self):
        m = model([("goal:a", ["goal:b"]), ("goal:b", ["goal:a"])])
        p = parse(m, ())
        e = p.derive()
        p.check(e)
        self.assertEqual(e["reached"], {})
        e["reached"] = {"goal:a": {"rank": 0, "rule": "rule:0"},
                        "goal:b": {"rank": 1, "rule": "rule:1"}}
        e["blocked"] = {"prem:r": {}}
        with self.assertRaises(ValueError):
            p.check(e)
        m["support_rules"][0]["premises"] = []
        with self.assertRaises(ValueError):
            parse(m, ())

    def test_model_scope_is_external_and_complete(self):
        m = model([("goal:a", ["prem:r"])])
        p = parse(m)
        e = p.derive()
        with self.assertRaises(ValueError):
            parse(m, ()).check(e)
        for roots in [("goal:a",), ("prem:other",), ("prem:r", "prem:r")]:
            with self.assertRaises(ValueError):
                parse(m, roots)
        m["goals"][0]["context"] = "replaced"
        with self.assertRaises(ValueError):
            parse(m).check(e)
        e["blocked"].clear()
        with self.assertRaises(ValueError):
            p.check(e)
        with self.assertRaises(ValueError):
            grounding.read_json(b'{"schema":1,"schema":2}')

    def test_references_and_role_labels_never_supply_inference(self):
        for change in ({"kind": "analogy"}, {"kind": "translation"}, {"premises": ["prem:x"]},
                       {"premises": ["prem:r", "prem:r"]},
                       {"conclusion": "goal:other"}, {"guards": ["prem:r"]}):
            m = model([("goal:a", ["prem:r"])])
            m["support_rules"][0].update(change)
            with self.assertRaises(ValueError):
                parse(m)
        for premises in ((), ("r", "r")):
            with self.assertRaises(ValueError):
                parse(model([], premises=premises), ())

    def test_all_small_alternative_families_against_explicit_stage_iteration(self):
        alternatives = [(head, list(ps)) for head in ("goal:a", "goal:b")
                        for ps in (("prem:r",), ("goal:a",), ("goal:b",),
                                   ("prem:r", "goal:b"), ("goal:a", "goal:b"))]
        for count in range(len(alternatives) + 1):
            for rules in itertools.combinations(alternatives, count):
                for roots in ((), ("prem:r",)):
                    p = parse(model(rules), roots)
                    expected = set(roots)
                    for _ in p.nodes:
                        expected |= {h for h, ps in rules if set(ps) <= expected}
                    e = p.derive()
                    p.check(e)
                    self.assertEqual(set(e["reached"]), expected)

    def test_long_chain_uses_no_recursive_graph_walk(self):
        nodes = [str(i) for i in range(10_000)]
        rules = [(f"goal:{i}", ["prem:r" if i == 0 else f"goal:{i-1}"]) for i in range(len(nodes))]
        p = parse(model(reversed(rules), nodes))
        e = p.derive()
        p.check(e)
        self.assertEqual(e["reached"]["goal:9999"]["rank"], 10_000)

    def test_cli_requires_the_same_explicit_assumptions(self):
        with tempfile.TemporaryDirectory() as tmp:
            source, evidence = Path(tmp) / "model", Path(tmp) / "evidence"
            source.write_text(json.dumps(model([("goal:a", ["prem:r"])])))
            cmd = [sys.executable, "-B", grounding.__file__, str(source)]
            roots = ["--assume", "prem:r"]
            evidence.write_bytes(subprocess.check_output(cmd + roots))
            args = cmd + ["--check", str(evidence)]
            self.assertEqual(subprocess.check_output(args + roots), evidence.read_bytes())
            result = subprocess.run(args, capture_output=True)
            self.assertEqual(result.returncode, 1)
            self.assertIn(b"wrong model", result.stderr)


if __name__ == "__main__":
    unittest.main()
