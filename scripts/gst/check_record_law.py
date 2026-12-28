"""Derive the GST record law from fresh Rust exports and replay it in both kernels."""

import argparse
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

from check_replay import ADMISSION, NATIVE, decode, encode, replay, require, same, sha
from check_transfers import ROOT
from record_law import compose
from record_sharing import share

# Pin the input schemas before selecting closed definitions by binder position.
# Only these four exports enter the proof. The other gst_instance cases remain
# separate judgments in check_transfers.
EXPORTS = {
    "quick_iff_event": "7d4914cf7a7c30edd0db9cf33749c43f20a5f1d6660fb7456fb8c472a07ecbb6",
    "record_filter": "f8c66d582046556cc608165b035a91e400b10d76ed2bf9322e3b4c0f4bc9fcee",
    "record_exact": "1d29245c1f6f4a2a38165a033bf66263c29463b0fb43a23454c9e8f162e52cb8",
    "record_policy": "27be15ce239397248598a6f3509c9e0750d9523a212488cad3cc2b317efa934c",
}
# Digests of the complete unshared statements. Packing choices and proof
# construction are free to change without silently changing either goal.
GOALS = {
    "record_law": "e85f2784358ee5a8d4ed0ebccaa5d3136a220620907905c0b974d2c769bccb7c",
    "record_read": "860a14eda9b4b84f68335a0fe1e96545f9f3035abcb273d222b15297ae88d0e3",
}
MUTATIONS = {
    "record_law": ("projection", "field", "filter-output", "unordered-ids"),
    "record_read": ("omit-guard",),
}
CHECKER = "53c3974f777420cffe589713fac26db4bf989c2329253b9a49088117f33d3869"


def inputs(directory):
    result = {}
    for name, expected in EXPORTS.items():
        path = directory / (name + ".json")
        require(path.is_file() and not path.is_symlink(), f"missing regular export {name}")
        with path.open("rb") as stream:
            raw = stream.read(2 * ADMISSION["max_bytes"] + 65)
        require(sha(raw) == expected, f"unreviewed export {name}")
        judgment = decode(raw)["original"]
        same(judgment["statement"], judgment["certificate"]["claimed_type"], name)
        result[name] = judgment
    return result


def judgments(exports, name):
    read = name == "record_read"
    goal, proof = compose(exports, use_witnesses=read)
    require(sha(encode(goal)) == GOALS[name], f"{name}: full target changed")
    labels = ("original", *MUTATIONS[name])
    statements = [goal]
    for change in MUTATIONS[name]:
        modified, _ = compose(exports, use_witnesses=read, mutation=change)
        statements.append(modified)
    require(len({sha(encode(t)) for t in statements}) == len(labels), f"{name}: repeated target")
    # Leave two levels of headroom. The worker independently enforces
    # admission on the complete judgment, including both copies of the type.
    term, *types = share(proof, *statements, max_depth=ADMISSION["max_depth"] - 2)
    metadata = {"profile": NATIVE, "declaration": name}
    for label, statement in zip(labels, types, strict=True):
        certificate = {"term": term, "claimed_type": statement, "metadata": metadata}
        yield label, {"profile": NATIVE, "statement": statement, "certificate": certificate}


def verify(directory, native, lean):
    before = (sha(native.read_bytes()), sha(lean.read_bytes()))
    exports = inputs(directory)
    checks = {}
    for name in GOALS:
        requests, expected, results = [], [], {}
        for label, judgment in judgments(exports, name):
            positive = label == "original"
            outcome = "accepted" if positive else "rejected"
            result = replay(native, CHECKER, judgment, outcome, None if positive else "type_mismatch")
            results[label] = {"bytes": len(encode(judgment)), **result}
            term = judgment["certificate"]["term"]
            requests.append(
                {"id": label, "profile": NATIVE, "term": term, "claimed_type": judgment["statement"]}
            )
            verdict = {"id": label, "ok": positive}
            if not positive:
                verdict["error"] = "TypeMismatch"
            expected.append(verdict)
        with tempfile.TemporaryDirectory() as tmp:
            battery = Path(tmp) / "certificates.json"
            battery.write_bytes(encode({"schema_version": 1, "certificates": requests}))
            verdicts = decode(subprocess.check_output([lean, battery], timeout=90))
        same(verdicts, {"schema_version": 1, "verdicts": expected}, f"{name}: Lean verdicts")
        checks[name] = {"native": results, "lean": verdicts}
    same((sha(native.read_bytes()), sha(lean.read_bytes())), before, "verifier binaries")
    return {
        "schema": "verum-gst-record-law/1",
        "exports": EXPORTS,
        "targets": GOALS,
        "native_sha256": before[0],
        "lean_sha256": before[1],
        "checks": checks,
    }


def run(target, lean):
    target = target.resolve(strict=True)
    native = (target / "debug" / "verum-proof").resolve(strict=True)
    lean = lean.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="gst-records-", dir=target) as directory:
        env = dict(
            os.environ,
            CARGO_TARGET_DIR=str(target),
            VERUM_NATIVE_WORKER=str(native),
            VERUM_GST_TRANSFERS=directory,
        )
        subprocess.run(
            [
                "cargo",
                "test",
                "--locked",
                "-p",
                "verum_source_proof",
                "--test",
                "gst_instance",
                "--",
                "--test-threads=1",
            ],
            check=True,
            cwd=ROOT,
            env=env,
            stdout=sys.stderr,
        )
        return verify(Path(directory), native, lean)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", type=Path)
    parser.add_argument("lean_checker", type=Path)
    args = parser.parse_args()
    print(json.dumps(run(args.target, args.lean_checker), indent=2, allow_nan=False))
