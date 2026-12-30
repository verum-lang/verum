"""T6832. Finite relative support for one GST system-oracle family.

GST e8127506, packages/engine/tests/system-oracle.test.ts:7–16,60–100.
The two positive rows require M and N. Only the three control rows forbid
conflict. This exercises the support checker, without synthesis or native CHC.
"""
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_gst_grounding import Problem


M, N, BAD = "claim:M", "claim:N", "goal:conflict"
DERIVATIONS = {M: ("rule:left", 1), N: ("rule:right", 1), BAD: ("rule:alarm", 2)}


def facts(names):
    return ["prem:" + name for name in names]


def problem(left, given):
    model = {
        "schema": "gst-canon-model/1",
        "intermediates": [M, N],
        "goals": [{"id": BAD, "premises": facts("abcxw")}],
        "support_rules": [
            dict(id="rule:left", kind="derivation", conclusion=M, premises=facts(left)),
            dict(id="rule:right", kind="derivation", conclusion=N, premises=facts("c")),
            dict(id="rule:alarm", kind="derivation", conclusion=BAD, premises=[M, N]),
        ],
    }
    return Problem.parse(json.dumps(model).encode(), facts(given))


def certificate(p, obstructions):
    """Supply reviewed ranks and missing premises independently of derive()."""
    reached = {root: dict(rank=0, rule=None) for root in p.roots}
    blocked = {node: {} for node in facts("abcxw") if node not in p.roots}
    for head, (rule, rank) in DERIVATIONS.items():
        if head in obstructions:
            blocked[head] = {rule: obstructions[head]}
        else:
            reached[head] = dict(rule=rule, rank=rank)
    return dict(p.header(), reached=reached, blocked=blocked)


class HornClosure(unittest.TestCase):
    def test_full_guard_and_each_single_premise_weakening(self):
        # Empty obstructions require actual derivations of M, N and conflict.
        no_a = {M: "prem:a", BAD: M}
        no_b = {M: "prem:b", BAD: M}
        no_c = {N: "prem:c", BAD: N}
        for guard, ac, bc in (("ab", no_b, no_a), ("a", {}, no_a), ("b", no_b, {})):
            for roots, reasons in (("ab", no_c), ("ac", ac), ("bc", bc), ("abcx", {}), ("abcw", {})):
                with self.subTest(guard=guard, given=roots):
                    p = problem(guard, roots)
                    supplied = certificate(p, reasons)
                    p.check(supplied)
                    self.assertEqual(p.derive(), supplied)

    def test_a_shared_signature_cannot_replace_the_rule_body(self):
        for guard, roots, missing in (("a", "ac", "prem:b"), ("b", "bc", "prem:a")):
            with self.subTest(guard=guard, given=roots):
                weak, full = problem(guard, roots), problem("ab", roots)
                alarm = certificate(weak, {})
                clean = certificate(full, {M: missing, BAD: M})
                weak.check(alarm)
                full.check(clean)
                with self.assertRaisesRegex(ValueError, "wrong model"):
                    full.check(alarm)
                # Even after changing the header, the claimed derivation
                # lacks a premise, and the converse obstruction is spurious.
                with self.assertRaisesRegex(ValueError, "lower-ranked support"):
                    full.check({**alarm, **full.header()})
                with self.assertRaisesRegex(ValueError, "blocked premise"):
                    weak.check({**clean, **weak.header()})

    def test_equal_conclusions_do_not_identify_inputs(self):
        for left, right, reasons in (("abcx", "abcw", {}), ("ac", "bc", {M: "prem:b", BAD: M})):
            first, second = problem("ab", left), problem("ab", right)
            evidence = certificate(first, reasons)
            first.check(evidence)
            with self.assertRaisesRegex(ValueError, "wrong model"):
                second.check(evidence)
            with self.assertRaisesRegex(ValueError, "roots must hold"):
                second.check({**evidence, **second.header()})

        # Both ac and bc block M. Their local witnesses are opposite.
        ac = problem("ab", "ac")
        forged = certificate(ac, {M: "prem:b", BAD: M})
        forged["blocked"][M]["rule:left"] = "prem:a"
        with self.assertRaisesRegex(ValueError, "blocked premise"):
            ac.check(forged)
        del forged["blocked"][M]["rule:left"]
        with self.assertRaisesRegex(ValueError, "missing or spurious alternative"):
            ac.check(forged)


if __name__ == "__main__":
    unittest.main()
