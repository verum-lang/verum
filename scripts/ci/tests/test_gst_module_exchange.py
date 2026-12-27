"""Offline checks of the module exchange. The wire doubles never admit proofs."""

from copy import deepcopy
import importlib.util
from itertools import permutations
from pathlib import Path
import sys
import unittest
from unittest.mock import patch


def load(name):
    path = Path(__file__).resolve().parents[2] / "gst" / f"{name}.py"
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


wire = load("check_replay")
with patch.dict(sys.modules, {"check_replay": wire}):
    external = load("check_external")
    with patch.dict(sys.modules, {"check_external": external}):
        gate = load("check_modules")


def digest(value):
    return wire.sha(wire.encode(value))


def worker(policy):
    return dict(requested=dict(admission=wire.ADMISSION, process=policy),
                installed=wire.inherited_limits(policy))


def bundle():
    # Only the names and byte boundaries of these synthetic texts are used.
    names = [("gst.assignment", "excludes_prior"), ("gst.judgment", "judgment_conflict"),
             ("gst.check", "stale_derivation")]
    edges = [dict(alias=d, module=n, declaration=d) for n, d in names[:2]]
    mounts = "".join(f"mount {n}.{d};\n" for n, d in names[:2])
    files, nodes, evidence = [], [], []
    for i, ((name, declaration), statement) in enumerate(zip(names, gate.statements(), strict=True)):
        prefix = mounts if i == 2 else "// λ\n"
        text = f"{prefix}public theorem {declaration}(E,stamp(goal),current,before);\n"
        files.append(dict(name=name, source=text))
        binding = external.binding(text.encode(), declaration)
        cert = dict(term={"Var": i}, claimed_type=deepcopy(statement),
                    metadata=dict(declaration=declaration, profile=wire.PI))
        judgment = dict(profile=wire.NATIVE, statement=statement, certificate=cert)
        common = dict(name=name, imports=edges if i == 2 else [], canonical_sha256=binding["sha256"])
        nodes.append(dict(**common, declaration=declaration, span=binding["span"],
                          statement_sha256=digest(statement), judgment_sha256=digest(judgment)))
        evidence.append(dict(**common, source=binding, judgment=judgment))
    pair = wire.CANDIDATES[gate.PAIR]
    request = dict(schema="verum-source-modules/1", profile=wire.PI, root="gst.check", modules=files)
    goal = dict(schema="verum-module-goal/1", profile=wire.PI, root=request["root"], nodes=nodes,
                elaborator=pair["elaborator"], checker=pair["checker"], native_profile=wire.NATIVE)
    return request, goal, dict(goal=deepcopy(goal), evidence=deepcopy(evidence))


class ModuleExchangeTests(unittest.TestCase):
    def test_lean_requires_the_complete_cross_product_and_typed_refusals(self):
        _, _, review = bundle()
        entries = review["evidence"]
        signatures = list(gate.statements())
        verdicts = []
        for i, left in enumerate(entries):
            for j, right in enumerate(entries):
                verdict = dict(id=left["name"] + "/" + right["name"], ok=i == j)
                if i != j:
                    verdict["error"] = "TypeMismatch"
                verdicts.append(verdict)

        def checker(args, timeout):
            query = wire.decode(args[-1].read_bytes())
            self.assertEqual(len(query["certificates"]), 9)
            for index, vector in enumerate(query["certificates"]):
                i, j = divmod(index, 3)
                self.assertEqual(vector["term"], {"Var": i})
                self.assertEqual(vector["claimed_type"], signatures[j])
            return wire.encode(dict(schema_version=1, verdicts=verdicts))

        with patch.object(gate.subprocess, "check_output", side_effect=checker):
            gate.lean_matrix("checker", entries)
            verdicts[1]["error"] = "timeout"
            with self.assertRaisesRegex(ValueError, "term/type matrix"):
                gate.lean_matrix("checker", entries)
            verdicts[1]["error"] = "TypeMismatch"
            verdicts.pop()
            with self.assertRaisesRegex(ValueError, "term/type matrix"):
                gate.lean_matrix("checker", entries)

    def test_migration_changes_only_the_elaborator_of_the_reviewed_goal(self):
        request, goal, _ = bundle()
        path = "examples/judgment/module-goal.json"
        prior = dict(goal, elaborator=wire.CANDIDATES["T6157"]["elaborator"])
        blobs = {name: item["source"].encode()
                 for name, item in zip(gate.FILES, request["modules"], strict=True)}
        blobs[path] = wire.encode(prior)
        with (patch.object(gate, "read", side_effect=lambda root, key: blobs[key]),
              patch.object(gate, "GOAL", wire.sha(blobs[path]))):
            self.assertEqual(gate.fixture(None), (prior, goal, request))
            blobs[gate.FILES[1]] += b"\n"
            with self.assertRaisesRegex(ValueError, "Judgment.vr"):
                gate.fixture(None)
            blobs[path] = wire.encode(goal)
            with self.assertRaisesRegex(ValueError, "unreviewed GST module goal"):
                gate.fixture(None)

    def test_input_order_is_free_but_each_review_binds_the_actual_utf8_bytes(self):
        request, goal, review = bundle()
        mounts = request["modules"][-1]["source"].split("\n", 2)
        inputs = set()
        for reverse in (False, True):
            if reverse:
                mounts[0], mounts[1] = mounts[1], mounts[0]
                request["modules"][-1]["source"] = "\n".join(mounts)
                with self.assertRaisesRegex(ValueError, "raw source"):
                    gate.check_evidence(review, request, goal)
                # The declaration span and canonical pin remain identical.
                review["evidence"][-1]["source"]["sha256"] = wire.sha("\n".join(mounts).encode())
            for order in permutations(request["modules"]):
                reordered = dict(request, modules=list(order))
                inputs.add(digest(reordered))
                gate.check_evidence(review, reordered, goal)
        self.assertEqual(len(inputs), 12)

    def test_missing_extra_duplicate_and_reordered_evidence_do_not_pass(self):
        request, goal, review = bundle()
        files = request["modules"]
        for wrong in (files[:-1], files + [files[0]], files + [dict(name="other", source="")]):
            with self.assertRaisesRegex(ValueError, "exact set of files"):
                gate.check_evidence(review, dict(request, modules=wrong), goal)
        for order in ((1, 0, 2), (0, 0, 2), (0, 1), (0, 1, 2, 2)):
            changed = dict(review, evidence=[review["evidence"][i] for i in order])
            with self.subTest(order=order), self.assertRaises(ValueError):
                gate.check_evidence(changed, request, goal)

    def test_rehashing_a_substituted_premise_does_not_change_the_reference_type(self):
        for index in range(3):
            request, goal, review = bundle()
            judgment = review["evidence"][index]["judgment"]
            # Keep the conclusion and both type claims consistent while changing a binder.
            judgment["statement"]["Pi"][0] = {"Universe": {"Concrete": 1}}
            judgment["certificate"]["claimed_type"] = deepcopy(judgment["statement"])
            goal["nodes"][index].update(statement_sha256=digest(judgment["statement"]),
                                        judgment_sha256=digest(judgment))
            review["goal"] = deepcopy(goal)
            with self.subTest(node=index), self.assertRaisesRegex(ValueError, "reference type"):
                gate.check_evidence(review, request, goal)

    def test_substitutions_of_node_edges_span_claim_or_witness_are_refused(self):
        request, goal, review = bundle()
        for label, mutate in (
            ("full independently approved graph", lambda g, e: g["nodes"][0].update(name="other")),
            ("imports", lambda g, e: e["imports"][0].update(alias="other")),
            ("canonical_sha256", lambda g, e: e.update(canonical_sha256="0" * 64)),
            ("raw source", lambda g, e: e["source"]["span"].update(start=0)),
            ("certificate type", lambda g, e: e["judgment"]["certificate"].update(claimed_type={})),
            ("judgment digest", lambda g, e: e["judgment"]["certificate"].update(term={"Var": 1})),
        ):
            changed = deepcopy(review)
            mutate(changed["goal"], changed["evidence"][-1])
            with self.subTest(check=label), self.assertRaisesRegex(ValueError, label):
                gate.check_evidence(changed, request, goal)

        # Even a newly calculated raw binding cannot replace the approved span.
        edited = request["modules"][0]
        edited["source"] = edited["source"].replace("E,stamp", "X,stamp")
        review["evidence"][0]["source"] = external.binding(
            edited["source"].encode(), goal["nodes"][0]["declaration"])
        with self.assertRaisesRegex(ValueError, "declaration span"):
            gate.check_evidence(review, request, goal)

    def exchange(self, alter):
        request, goal, review = bundle()
        prior = dict(goal, elaborator=wire.CANDIDATES["T6157"]["elaborator"])
        reports = dict(profile=wire.NATIVE, checker=goal["checker"], accepted=True,
                       outcome="accepted", limits=wire.ADMISSION, diagnostic=None,
                       worker=worker(wire.PROCESS))
        verified = []

        def invoke(command, data, budget):
            def answer(name, code, value):
                code, value = alter(name, code, deepcopy(value))
                return code, value, digest(value)

            if command == ["native"]:
                verified.append(digest(data))
                return answer("native", 0, reports)
            if command == ["source", "--modules-review"]:
                return answer("review", 0, dict(schema="verum-module-review/1", status="candidate",
                                                request_sha256=digest(data), failure=None, review=review))
            self.assertEqual(command[:2], ["source", "--modules-replay"])
            approved = wire.decode(command[2].read_bytes())
            self.assertIn(approved, (prior, goal))
            receipt = dict(schema="verum-module-replay/1", request_sha256=digest(data),
                           worker=worker(wire.SOURCE_PROCESS), outcome="inconclusive",
                           review=None, native=[])
            sources = {item["name"]: item["source"] for item in data["modules"]}
            if approved == prior or sources["gst.judgment"].endswith("\n\n"):
                failure = "module_goal_mismatch"
            elif "gst.assignment" not in sources:
                failure = "missing_module"
            elif sources["gst.assignment"].startswith("mount"):
                failure = "module_cycle"
            elif "E,current,stamp(goal),before" in sources["gst.check"]:
                failure = "ill_typed_source"
            else:
                observed = deepcopy(review)
                observed["evidence"][-1]["source"]["sha256"] = wire.sha(sources["gst.check"].encode())
                receipt.update(outcome="accepted", failure=None, review=observed, native=[reports] * 3)
                return answer("original" if data == request else "permuted", 0, receipt)
            outcome = "inconclusive" if failure == "module_goal_mismatch" else "rejected"
            receipt["failure"] = dict(outcome=outcome, diagnostic=dict(code=failure))
            return answer(failure, 1, receipt)

        with (patch.object(gate, "fixture", return_value=(prior, goal, request)),
              patch.object(wire, "verify_pair", return_value="native"),
              patch.object(wire, "invoke", side_effect=invoke)):
            cases = gate.run(None, "source")["cases"]
        self.assertEqual(verified, [node["judgment_sha256"] for node in goal["nodes"]] * 2)
        return cases

    def test_both_orders_require_independent_native_replay(self):
        cases = self.exchange(lambda _, code, report: (code, report))
        self.assertEqual({name for name, result in cases.items() if result["outcome"] == "accepted"},
                         {"original", "permuted"})
        self.assertNotEqual(cases["original"]["request_sha256"], cases["permuted"]["request_sha256"])

    def test_exit_outcome_and_partial_receipts_must_agree(self):
        for label, exit_code, fields in (
            ("review", 0, {"accepted": True}),
            ("original", 1, {}),
            ("permuted", 0, {"outcome": "inconclusive"}),
            ("permuted", 0, {"native": []}),
            ("native", 1, {}),
            ("native", 0, {"outcome": "rejected"}),
            ("module_goal_mismatch", 1, {"failure": dict(outcome="accepted",
                                                        diagnostic=dict(code="module_goal_mismatch"))}),
            ("missing_module", 1, {"outcome": "rejected"}),
            ("module_cycle", 0, {}),
            ("ill_typed_source", 1, {"review": {}}),
        ):
            def alter(name, code, report):
                return (exit_code, dict(report, **fields)) if name == label else (code, report)

            with self.subTest(label=label, fields=fields), self.assertRaises(ValueError):
                self.exchange(alter)


if __name__ == "__main__":
    unittest.main()
