"""Qualify the reviewed three-node GST graph through the public supervisor.

This is a test vector. Its goal and producer identities come from reviewed
inputs, independently of the review command. No output can grant approval.
"""

import argparse
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import tempfile

import check_external as external
import check_replay as gate
from check_replay import require, same, sha

REV = gate.MODULE_GST
PAIR = "T6611"
GOAL = "2fd0f3c8d01a5ce631900875e971ea4a08d7fddf70347319ba5ece938b9e41a3"
FILES = ("examples/assignment/Fence.vr", "examples/judgment/Judgment.vr",
         "examples/judgment/Stale.vr")


def read(root, path):
    return gate.read(root, path, REV)


def fixture(root):
    raw = read(root, "examples/judgment/module-goal.json")
    require(sha(raw) == GOAL, "unreviewed GST module goal")
    previous = gate.decode(raw)
    same(previous["elaborator"], gate.CANDIDATES["T6157"]["elaborator"], "prior producer")
    # Explicit migration of this fixture only. No other field can change.
    goal = dict(previous, elaborator=gate.CANDIDATES[PAIR]["elaborator"])
    files = []
    for node, path in zip(goal["nodes"], FILES, strict=True):
        content = read(root, path)
        same(sha(content), node["canonical_sha256"], path)
        files.append(dict(name=node["name"], source=content.decode("utf-8")))
    return previous, goal, dict(schema="verum-source-modules/1", profile=gate.PI,
                               root=goal["root"], modules=files)


def statements():
    for signature in (external.fence, external.conflict):
        telescope, conclusion = signature()
        yield external.pi(*(b["domain"] for b in telescope), conclusion)
    yield external.stale_derivation()


def check_evidence(review, request, goal):
    same(review["goal"], goal, "full independently approved graph")
    same(sorted(f["name"] for f in request["modules"]),
         sorted(node["name"] for node in goal["nodes"]), "exact set of files")
    files = {f["name"]: f["source"].encode() for f in request["modules"]}
    for entry, node, statement in zip(review["evidence"], goal["nodes"], statements(), strict=True):
        name = node["name"]
        same(entry["name"], name, "dependency order")
        same(entry["source"], external.binding(files[name], node["declaration"]), "raw source")
        for field in ("imports", "canonical_sha256"):
            same(entry[field], node[field], field)
        same(entry["source"]["span"], node["span"], "declaration span")
        judgment = entry["judgment"]
        same(judgment["statement"], statement, "reference type")
        same(judgment["certificate"]["claimed_type"], statement, "certificate type")
        same(sha(gate.encode(statement)), node["statement_sha256"], "closed type digest")
        same(sha(gate.encode(judgment)), node["judgment_sha256"], "judgment digest")


def lean_matrix(checker, evidence):
    """Cross-check all terms against independently reconstructed signatures."""
    vectors, verdicts = [], []
    for entry in evidence:
        for target, statement in zip(evidence, statements(), strict=True):
            name = f'{entry["name"]}/{target["name"]}'
            vectors.append(dict(id=name, term=entry["judgment"]["certificate"]["term"],
                                claimed_type=statement))
            match = entry["name"] == target["name"]
            verdicts.append(dict(id=name, ok=True) if match
                            else dict(id=name, ok=False, error="TypeMismatch"))
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "matrix.json"
        path.write_bytes(gate.encode(dict(schema_version=1, certificates=vectors)))
        result = gate.decode(subprocess.check_output([checker, path], timeout=90))
    same(result, dict(schema_version=1, verdicts=verdicts), "Lean term/type matrix")
    return result


def run(root, source, lean_checker=None):
    policy = gate.toolchain({}, PAIR)
    native = gate.verify_pair(source, policy)
    prior, goal, request = fixture(root)
    budget = gate.SOURCE_PROCESS["output_bytes"]
    code, draft, _ = gate.invoke([source, "--modules-review"], request, budget)
    require(code == 0 and draft["schema"] == "verum-module-review/1"
            and draft["status"] == "candidate" and draft["failure"] is None
            and "accepted" not in draft and "outcome" not in draft, "invalid proposal")
    same(draft["request_sha256"], sha(gate.encode(request)), "proposal input")
    check_evidence(draft["review"], request, goal)
    cases = {}

    def replay(label, data, pin=goal, failure=None):
        with tempfile.TemporaryDirectory() as directory:
            approved = Path(directory) / "approved.json"
            approved.write_bytes(gate.encode(pin))
            status, receipt, digest = gate.invoke(
                [source, "--modules-replay", approved], data, budget)
        require(receipt["schema"] == "verum-module-replay/1", label)
        same(receipt["request_sha256"], sha(gate.encode(data)), label)
        same(receipt["worker"], dict(
            requested=dict(admission=gate.ADMISSION, process=gate.SOURCE_PROCESS),
            installed=gate.inherited_limits(gate.SOURCE_PROCESS)), "source limits")
        if failure:
            require(status == 1 and receipt["outcome"] == "inconclusive"
                    and receipt["failure"]["diagnostic"]["code"] == failure
                    and receipt["review"] is None and receipt["native"] == [], label)
            same(receipt["failure"]["outcome"],
                 "inconclusive" if failure == "module_goal_mismatch" else "rejected",
                 "submitted source")
        else:
            require(status == 0 and receipt["outcome"] == "accepted"
                    and receipt["failure"] is None, label)
            check_evidence(receipt["review"], data, pin)
            for result, item in zip(receipt["native"], receipt["review"]["evidence"], strict=True):
                live = gate.replay(native, policy["checker"], item["judgment"])
                same(result, live["report"], "independent native result")
        cases[label] = dict(outcome=receipt["outcome"], diagnostic=failure,
                            request_sha256=receipt["request_sha256"], receipt_sha256=digest)

    replay("original", request)
    other = deepcopy(request)
    a, b, law = other["modules"][-1]["source"].split("\n", 2)
    other["modules"][-1]["source"] = "\n".join([b, a, law])
    other["modules"].reverse()
    replay("permuted", other)
    require(cases["original"]["request_sha256"] != cases["permuted"]["request_sha256"],
            "order control did not change input")
    replay("previous_approval", request, prior, "module_goal_mismatch")
    missing = dict(request, modules=request["modules"][1:])
    replay("missing", missing, failure="missing_module")
    cycle = deepcopy(request)
    cycle["modules"][0]["source"] = "mount gst.check.stale_derivation;\n" + cycle["modules"][0]["source"]
    replay("cycle", cycle, failure="module_cycle")
    changed = deepcopy(request)
    changed["modules"][1]["source"] += "\n"
    replay("changed", changed, failure="module_goal_mismatch")
    swapped = deepcopy(request)
    file = swapped["modules"][-1]
    file["source"] = file["source"].replace("E,stamp(goal),current,before", "E,current,stamp(goal),before")
    replay("epoch_order", swapped, failure="ill_typed_source")
    gate.verify_pair(source, policy)
    report = dict(gst=REV, candidate=PAIR, cases=cases)
    if lean_checker is not None:
        report["lean"] = lean_matrix(lean_checker, draft["review"]["evidence"])
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("gst", type=Path)
    parser.add_argument("source", type=Path)
    parser.add_argument("--lean-checker", type=Path,
                        help="trusted external replay executable taking a certificate file")
    args = parser.parse_args()
    print(json.dumps(run(args.gst, args.source.resolve(strict=True), args.lean_checker), indent=2))
