"""Closed syntax examples for record sharing. No external corpus or checker needed."""

import importlib.util
import json
import unittest
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch

path = Path(__file__).resolve().parents[2] / "gst" / "record_sharing.py"
spec = importlib.util.spec_from_file_location("record_sharing", path)
sharing = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sharing)


def pack(*terms, max_depth=126):
    return sharing.share(*terms, max_depth=max_depth)


def data(name):
    return {
        "Data": {
            "name": name,
            "level": {"Concrete": 0},
            "constructors": [[], ["Recursive"]],
        }
    }


def pair(a, b):
    return {"Pair": [a, b]}


def local(value, body):
    return {"Let": {"value": value, "body": body}}


def prefix(term, count):
    values = []
    for _ in range(count):
        values.append(term["Let"]["value"])
        term = term["Let"]["body"]
    return values, term


class RecordSharing(unittest.TestCase):
    def test_same_goal_plan_for_all_substitutions(self):
        left, right = data("Left"), data("Right")
        proof = pair(right, right)
        original = pair(left, left)
        inputs = (proof, original, pair(left, right), pair(right, right), right, left)
        before = deepcopy(inputs)
        both = pair({"Var": 0}, {"Var": 0})
        expected = (
            local(right, both),
            local(left, both),
            local(left, pair({"Var": 0}, right)),
            local(left, proof),
            local(left, right),
            local(left, {"Var": 0}),
        )
        self.assertEqual(pack(*inputs), expected)
        self.assertEqual(inputs, before)
        self.assertEqual(pack(*inputs), expected)

    def test_shared_reference_under_nested_binders(self):
        ty = data("Nat")
        body = pair(ty, {"Var": 0})
        expected = pair({"Var": 4}, {"Var": 0})
        for depth, tag in ((3, "Lam"), (2, "Sigma"), (1, "Pi")):
            body = {tag: [ty, body]}
            expected = {tag: [{"Var": depth}, expected]}
        term = local(ty, body)
        packed = local(ty, local({"Var": 0}, expected))
        self.assertEqual(pack(term, term), (packed, packed))

    def test_do_not_lift_open_constructor_fields(self):
        ty = data("CapturesOuterParameter")
        ty["Data"]["constructors"].append([{"Value": {"Var": 0}}])
        term = {"Pi": [{"Universe": {"Concrete": 0}}, pair(ty, ty)]}
        self.assertEqual(pack(term, term), (term, term))

    def test_ties_use_later_indices_but_prefix_keeps_dependency_order(self):
        # All choices have the same wire cost. The depth budget admits only the last nine.
        types = [data(f"κ{i:02}") for i in range(12)]
        term = pair(types[0], types[0])
        for ty in types[1:]:
            term = pair(term, pair(ty, ty))
        proof, goal = pack(term, term, max_depth=22)
        self.assertEqual(prefix(proof, 9)[0], types[-9:])
        self.assertEqual(goal, proof)
        self.assertEqual(prefix(pack(term, term)[0], 12)[0], types)

    def test_deeper_mutation_must_fit_the_same_budget(self):
        ty = data("Nat")
        with self.assertRaisesRegex(ValueError, "exceeds depth budget"):
            pack(ty, ty, pair(ty, pair(ty, ty)), max_depth=2)

    def test_definitions_may_refer_to_earlier_definitions(self):
        ty = data("Nat")
        function = {"Lam": [ty, pair(ty, {"Var": 0})]}
        term = pair(function, function)
        proof, goal = pack(term, term)
        value = {"Lam": [{"Var": 0}, pair({"Var": 1}, {"Var": 0})]}
        expected = local(ty, local(value, pair({"Var": 0}, {"Var": 0})))
        self.assertEqual((proof, goal), (expected, expected))

    def test_wire_preserves_identity_field_order_and_utf8(self):
        ty = data("Метка")
        ty["Data"] = dict(reversed(ty["Data"].items()))
        term = {"Id": {"rhs": ty, "lhs": ty, "ty": ty}}
        goal = pack(term, term)[1]
        expected = local(ty, {"Id": {k: {"Var": 0} for k in ("rhs", "lhs", "ty")}})
        self.assertEqual(
            sharing._wire(goal),
            json.dumps(expected, separators=(",", ":"), ensure_ascii=False).encode(),
        )

    def test_constructor_metadata_is_not_a_de_bruijn_index(self):
        def eliminate(ty):
            value = {"Construct": {"data": ty, "constructor": 1, "args": [ty]}}
            return {"Induct": {"scrutinee": value, "motive": ty, "cases": [ty, ty]}}

        ty = data("Nat")
        term = eliminate(ty)
        self.assertEqual(pack(ty, term)[1], local(ty, eliminate({"Var": 0})))

    def test_reject_unknown_syntax_free_variables_and_forward_references(self):
        ty = data("Nat")
        for invalid in (
            {"Var": -1},
            {"Pi": [ty, {"Var": 1}]},
            {"Unknown": ty},
            local({"Var": 0}, ty),
            {"Universe": {"Var": "u"}},
        ):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                pack(ty, ty, invalid)
        with self.assertRaisesRegex(ValueError, "out-of-scope"):
            sharing._unshare(local(ty, {"Var": 1}), 1)

    def test_check_expansion_of_every_result_including_mutations(self):
        terms = [data(k) for k in ("proof", "original", "first", "second")]
        for i in range(len(terms)):
            corrupt = terms.copy()
            corrupt[i] = data("changed")
            with (
                self.subTest(i=i),
                patch.object(sharing, "_generate", side_effect=corrupt),
                self.assertRaisesRegex(ValueError, f"changed input {i}"),
            ):
                pack(*terms)


if __name__ == "__main__":
    unittest.main()
