"""Exercise the installed-pair path of a trusted Noesis CLI in a fresh local corpus."""

import argparse
from base64 import b64encode
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import uuid

import check_replay as gate


CORPUS = "verum-exchange"


def check_draft(response, query, expected, positive, checker, obj, head):
    """Check the subject as well as the two independently scoped replay results."""
    revision = response["candidate_revision"]
    data = gate.encode(query)
    gate.require(re.fullmatch("[0-9a-f]{64}", revision) and response["base"] == head
                 and response["profile"] == "noesis-admission/1"
                 and response["formal_verification"] == expected["status"]
                 and response["bytes"] == len(data), "Noesis draft binding mismatch")
    formal = deepcopy(response["formal"])
    report = formal["elaboration"]["report"]
    # Direct NativeReport serializes an absent supervisor by omission in Noesis.
    for evidence in gate.reports(report):
        if evidence["native"] is not None:
            evidence["native"].setdefault("worker", None)
    if not positive and formal["native"] is not None:
        formal["native"].setdefault("worker", None)
    # Noesis reorders object keys. Check every decoded field first, including
    # auxiliary digests, then verify those digests in the producer's wire order.
    gate.same(report, expected, "Noesis direct report")
    jobs = gate.check_direct(query, expected, expected, positive, checker)
    worker = dict(requested=dict(admission=gate.ADMISSION, process=gate.PROCESS),
                  installed=gate.inherited_limits())
    finite = query["profile"] == gate.FINITE
    wanted = dict(
        profile="noesis-verum/1", status=report["status"],
        subject=dict(corpus=CORPUS, object=obj, revision=revision, blob=gate.sha(data)),
        scope="finite_contract" if finite else "closed_formal_judgment",
        source_alignment="not_checked", dependency_semantics="not_used",
        elaboration=dict(status=report["status"], diagnostic=report["diagnostic"], report=report),
        native=dict(report["native"], worker=worker) if positive else report["native"],
    )
    if finite:
        proof = report["implementation"]["requires_evidence"] if positive else report["counterexample"]
        wanted["auxiliary_native"] = dict(proof["native"], worker=worker)
    gate.same(formal, wanted, "Noesis formal replay")
    return dict(subject=wanted["subject"], status=wanted["status"], scope=wanted["scope"],
                roles=list(jobs), formal_sha256=gate.sha(gate.encode(response["formal"], sort=True)))


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def exchange(root, source, cli, candidate=None, revision=gate.GST):
    pinned = gate.decode(gate.read(root, "canon/verum-toolchain.json", revision))
    policy = gate.toolchain(pinned, candidate)
    gate.verify_pair(source, policy)
    cli_sha = digest(cli)
    cases = []
    with tempfile.TemporaryDirectory(prefix="verum-gst-noesis-") as name:
        work = Path(name)
        command = [cli, "--verum-source-checker", source, "--verum-toolchain"]
        policy_file = work / "pair.json"
        policy_file.write_bytes(gate.encode(policy))
        request = work / "request.json"

        def call(operation, *, reject=False):
            payload = dict(protocol="noesis/1", request_id=str(uuid.uuid4()),
                           operation=dict(corpus=CORPUS, **operation))
            request.write_bytes(gate.encode(payload))
            result = subprocess.run([*command, policy_file, "call", "--request", request.name],
                                    cwd=work, timeout=60, capture_output=True)
            if reject:
                gate.require(result.returncode == 1 and b"invalid Verum toolchain" in result.stderr
                             and not result.stdout, "Noesis failed the mismatched pair control")
                return
            result.check_returncode()
            return gate.decode(result.stdout)

        subprocess.run([*command, policy_file, "init"], cwd=work,
                       stdout=subprocess.DEVNULL, timeout=60, check=True)
        head = call(dict(type="create_corpus", title="Verum replay", domain="mathematics"))["head"]
        for query, fixture, positive in gate.vectors(root, pinned, revision):
            expected = gate.expected_report(fixture, pinned, candidate)
            obj = "proofs/" + query["declaration"] + (".original" if positive else ".mutant")
            operation = dict(type="check_draft", object=obj, kind="support",
                             media_type="application/vnd.verum.source+json",
                             data=b64encode(gate.encode(query)).decode(), expected_head=head, dependencies=[])
            response = call(operation)
            cases.append(check_draft(response, query, expected, positive, policy["checker"], obj, head))
            if len(cases) == 1:
                # Same valid draft, fresh request id, incompatible policy. No fallback.
                wrong = pinned if candidate else dict(policy, native_sha256="0" * 64)
                policy_file.write_bytes(gate.encode(wrong))
                call(operation, reject=True)
                policy_file.write_bytes(gate.encode(policy))
    gate.require(digest(cli) == cli_sha, "Noesis binary changed during replay")
    gate.verify_pair(source, policy)
    return dict(schema="verum-gst-noesis-drafts/1", gst_commit=revision, noesis_sha256=cli_sha,
                toolchain=policy, matches_gst_pin=policy == pinned, candidate=candidate,
                source_mode="direct", incompatible_pair_refused=True, cases=cases)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("gst", type=Path)
    parser.add_argument("source", type=Path)
    parser.add_argument("noesis", type=Path, help="trusted local Noesis executable")
    parser.add_argument("--candidate", choices=gate.CANDIDATES)
    parser.add_argument("--gst-revision", choices=gate.CORPORA, default=gate.GST)
    args = parser.parse_args()
    try:
        result = exchange(args.gst, args.source.resolve(strict=True), args.noesis.resolve(strict=True),
                          args.candidate, args.gst_revision)
    except (OSError, ValueError, TypeError, KeyError, RecursionError, subprocess.SubprocessError) as error:
        sys.exit(f"Noesis draft exchange failed: {error}")
    print(json.dumps(result, indent=2, allow_nan=False))
