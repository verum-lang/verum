"""Replay GST proofs and their changed claims with the Lean reference checker.

Use a private Cargo target containing debug/verum-proof. The Rust tests own
the source fixtures and the choice of substitutions. Lean independently checks
each exported term at both types under the intensional native profile.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from check_replay import ADMISSION, NATIVE, PI, decode, encode, require, same, sha


ROOT = Path(__file__).resolve().parents[2]
TESTS = {
    "exact_membership": "gst_exact_membership",
    "compose_descents": "gst_descent",
    "no_common_source": "gst_quantifiers",
    "connected_coherence": "gst_analysis_boundary",
    "issued_sender": "gst_transitions",
    "ordered_extensional": "gst_ordered",
    "unique_ids": "gst_unique_ids",
    "exact_for_sorted": "gst_unique_ids",
    "filter_member": "gst_filter_member",
    "wanted_increasing": "gst_increasing",
}
CASES = ("original", "substitution")


def digest(value):
    return sha(encode(value, sort=True))


def collect(directory):
    files = {path.name for path in directory.iterdir()}
    require(files == {name + ".json" for name in TESTS}, "unexpected transfer file set")
    vectors, hashes = [], {}
    terms, types = set(), set()
    for name in TESTS:
        path = directory / (name + ".json")
        require(path.is_file() and not path.is_symlink(), f"{name}: expected a regular file")
        # Each native judgment has its own byte budget. Allow for the pair wrapper.
        bound = 2 * ADMISSION["max_bytes"] + 64
        with path.open("rb") as stream:
            raw = stream.read(bound + 1)
        require(len(raw) <= bound, f"{name}: oversized transfer")
        pair = decode(raw)
        require(isinstance(pair, dict) and set(pair) == set(CASES), f"{name}: invalid pair")
        term = pair["original"]["certificate"]["term"]
        fingerprint = digest(term)
        require(fingerprint not in terms, f"{name}: repeated proof term")
        terms.add(fingerprint)
        hashes[name] = {"term": fingerprint}
        for case in CASES:
            label = name + "/" + case
            statement = pair[case]["statement"]
            # Apart from the full statement and claimed type, the two
            # judgments must be identical, including their proof term.
            certificate = dict(term=term, claimed_type=statement,
                               metadata=dict(profile=PI, declaration=name))
            same(pair[case], dict(profile=NATIVE, statement=statement, certificate=certificate),
                 label + " judgment")
            fingerprint = digest(statement)
            require(fingerprint not in types, f"{label}: repeated statement")
            types.add(fingerprint)
            hashes[name][case] = fingerprint
            vectors.append(dict(id=label, profile=NATIVE, term=term, claimed_type=statement))
    return vectors, hashes


def replay(checker, directory):
    vectors, hashes = collect(directory)
    battery = directory / "certificates.json"
    battery.write_bytes(encode(dict(schema_version=1, certificates=vectors)))
    result = decode(subprocess.check_output([checker, battery], timeout=90))
    expected = []
    for name in TESTS:
        expected.append(dict(id=name + "/original", ok=True))
        expected.append(dict(id=name + "/substitution", ok=False, error="TypeMismatch"))
    same(result, dict(schema_version=1, verdicts=expected), f"Lean transfer verdicts {result!r}")
    return dict(schema="verum-gst-transfers/1", sha256=hashes, lean=result)


def run(target, checker):
    target = target.resolve(strict=True)
    checker = checker.resolve(strict=True)
    native = target / "debug" / "verum-proof"
    require(native.is_file(), f"missing native worker {native}")
    require(checker.is_file(), f"missing Lean checker {checker}")
    command = ["cargo", "test", "--locked", "-p", "verum_source_proof"]
    # One integration target can export several related judgments.
    for test in dict.fromkeys(TESTS.values()):
        command.extend(["--test", test])
    with tempfile.TemporaryDirectory(prefix="gst-transfers-", dir=target) as directory:
        env = dict(os.environ, CARGO_TARGET_DIR=str(target), VERUM_NATIVE_WORKER=str(native),
                   VERUM_GST_TRANSFERS=directory)
        subprocess.run([*command, "--", "--test-threads=1"], check=True,
                       cwd=ROOT, env=env, stdout=sys.stderr)
        return replay(checker, Path(directory))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", type=Path)
    parser.add_argument("lean_checker", type=Path)
    args = parser.parse_args()
    try:
        print(json.dumps(run(args.target, args.lean_checker), indent=2, allow_nan=False))
    except (OSError, ValueError, TypeError, KeyError, RecursionError, subprocess.SubprocessError) as error:
        sys.exit(f"GST transfer check failed: {error}")
