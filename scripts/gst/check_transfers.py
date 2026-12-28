"""Replay GST proofs and their changed claims with the Lean reference checker.

Use a private Cargo target containing debug/verum-proof. The Rust tests own
the source fixtures and the choice of substitutions. Lean independently checks
each exported term at both types under the intensional native profile.
Native Nat/List instances are applications of the source proofs. Compare
the embedded arguments and domains with the unspecialized judgments too.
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
    "strict_order": "gst_bounds",
    "strict_asym": "gst_bounds",
    "strict_order_nat": "gst_bounds",
    "strict_asym_nat": "gst_bounds",
    "check_exact": "gst_quick",
    "quick_iff": "gst_quick",
    "anchor_iff": "gst_anchor",
    "segmented_iff": "gst_anchor",
    "partition_iff": "gst_partition",
    "check_exact_kept": "gst_instance",
    "check_exact_missing_extra": "gst_instance",
    "check_exact_fold": "gst_instance",
    "quick_iff_kept": "gst_instance",
    "quick_iff_forbidden": "gst_instance",
    "quick_iff_agreement": "gst_instance",
    "quick_iff_disagreement": "gst_instance",
    "quick_iff_shared_agreement": "gst_instance",
    "quick_iff_shared_disagreement": "gst_instance",
    "merged_iff": "gst_merged",
    "covered_iff": "gst_merged",
    "false_row": "gst_merged",
    "failed_event": "gst_merged",
    "true_row": "gst_merged",
    "post_iff": "gst_merged",
    "first_retained": "gst_first_retained",
    "scan_anchor": "gst_scan_anchor",
    "scan_survival": "gst_scan_survival",
    "scan_fold": "gst_scan_survival",
    "fold_survival": "gst_scan_survival",
    "padded_iff": "gst_padded",
    "columns_iff": "gst_columns",
}
SPECIALIZATIONS = {
    "strict_order_nat": "strict_order",
    "strict_asym_nat": "strict_asym",
    "check_exact_kept": "check_exact",
    "check_exact_missing_extra": "check_exact",
    "check_exact_fold": "check_exact",
    "quick_iff_kept": "quick_iff",
    "quick_iff_forbidden": "quick_iff",
    "quick_iff_agreement": "quick_iff",
    "quick_iff_disagreement": "quick_iff",
    "quick_iff_shared_agreement": "quick_iff",
    "quick_iff_shared_disagreement": "quick_iff",
}
SHARED = {
    "quick_iff_shared_agreement": "quick_iff_agreement",
    "quick_iff_shared_disagreement": "quick_iff_disagreement",
}
CASES = ("original", "substitution")


def digest(value):
    return sha(encode(value, sort=True))


def operands(term, tag, name):
    require(isinstance(term, dict) and set(term) == {tag}
            and isinstance(term[tag], list) and len(term[tag]) == 2,
            f"{name}: expected {tag} in native specialization")
    return term[tag]


def binding(term, name):
    require(isinstance(term, dict) and set(term) == {"Let"}
            and isinstance(term["Let"], dict) and set(term["Let"]) == {"value", "body"},
            f"{name}: expected a local definition")
    return term["Let"]["value"], term["Let"]["body"]


def proof_arguments(applied, name, arity, binder):
    args = []
    for _ in range(arity):
        applied, argument = operands(applied, "App", name)
        args.append(argument)
    same(applied, {"Var": binder}, f"{name}: expected all arguments of the bound proof")
    return args[::-1]


def collect(directory):
    files = {path.name for path in directory.iterdir()}
    require(files == {name + ".json" for name in TESTS}, "unexpected transfer file set")
    vectors, hashes, originals = [], {}, {}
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
        originals[name] = pair["original"]
        term = pair["original"]["certificate"]["term"]
        origin = NATIVE if name in SPECIALIZATIONS else PI
        fingerprint = digest(term)
        require(fingerprint not in terms, f"{name}: repeated proof term")
        terms.add(fingerprint)
        hashes[name] = {"term": fingerprint}
        for case in CASES:
            label = name + "/" + case
            require(len(encode(pair[case])) <= ADMISSION["max_bytes"],
                    f"{label}: oversized native judgment")
            statement = pair[case]["statement"]
            # Apart from the full statement and claimed type, the two
            # judgments must be identical, including their proof term.
            certificate = dict(term=term, claimed_type=statement,
                               metadata=dict(profile=origin, declaration=name))
            same(pair[case], dict(profile=NATIVE, statement=statement, certificate=certificate),
                 label + " judgment")
            fingerprint = digest(statement)
            require(fingerprint not in types, f"{label}: repeated statement")
            types.add(fingerprint)
            hashes[name][case] = fingerprint
            vectors.append(dict(id=label, profile=NATIVE, term=term, claimed_type=statement))
    applications = {}
    comparators = {}
    for name, source in SPECIALIZATIONS.items():
        # (λ proof : source.statement. body) source.term. Lean checks
        # the complete application, including all arguments in body.
        term = originals[name]["certificate"]["term"]
        if name in SHARED:
            comparators[name], term = binding(term, name)
        if source == "quick_iff":
            # Share the computed decision pair. The body consumes it to prove
            # validity or its negation. Never search arbitrary subterms for a
            # copy of the theorem that could be unrelated to that decision.
            term, _ = binding(term, name)
        function, proof = operands(term, "App", name)
        domain, applied = operands(function, "Lam", name)
        if source == "quick_iff":
            applications[name] = proof_arguments(applied, name, 70, 0)
        elif name == "check_exact_fold":
            # Under the predicate and its decision procedure, the application
            # must consume the imported theorem, not merely bind its term.
            _, under_predicate = operands(applied, "Lam", name)
            _, body = operands(under_predicate, "Lam", name)
            args = proof_arguments(body, name, 43, 2)
            same(args[36], {"Var": 1}, f"{name}: predicate")
            partial, decide = operands(args[37], "App", name)
            _, predicate = operands(partial, "App", name)
            same(predicate, args[36], f"{name}: filter predicate")
            same(decide, {"Var": 0}, f"{name}: filter decision")
        same(proof, originals[source]["certificate"]["term"], f"{name}: source term")
        same(domain, originals[source]["statement"], f"{name}: source statement")
    # In the three-owner specialization list equality is bound outside the
    # theorem lambda. All three uses must point past the theorem itself.
    for name, direct in SHARED.items():
        for index in (51, 53, 55):
            same(applications[name][index], {"Var": 1}, f"{name}: reference {index}")
            same(comparators[name], applications[direct][index], f"{name}: comparison {index}")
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
