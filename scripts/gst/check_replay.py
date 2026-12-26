"""Qualify the reviewed GST V0 source/native pair on the actual wire vectors."""

import argparse
import hashlib
import json
from pathlib import Path
import resource
import subprocess
import sys
import tempfile


# This revision binds the policy, request sources, mutation sites and answers.
GST = "279c56f8a410b6dffebd0e93d9bed243ab52bd25ad6cda011e131b0407010608"
# The mutation sites are data. Do not import or execute a corpus checkout.
MUTATIONS = {
    "factor_through_observed_class": ("rewrite(left_unit); exact(functorial);", "exact(functorial);"),
    "common_arrow_identifies_atom_paths": ("rewrite(factor_j); reflexivity;", "reflexivity;"),
    "comparison_transports_entire_face": ("select(i, h),", "send_arrow(p(i), witness, face(i, h)),"),
    "depth_ordered": ("))). hom(x, m(plus(l, k), z))", "))). hom(x, m(plus(k, l), z))"),
    "depth_commuted": ("intro(h); rewrite(exchange); exact", "intro(h); exact"),
    "self_consistency_collapse": ("introspect(g)),safe),", "introspect(bot)),safe),"),
    "translated_introspection": ("compile(prov(translate(p)))", "compile(p)"),
    "forced_label": ("rewrite(corrected); rewrite(corrected);", "rewrite(corrected);"),
    "balance_excess": ("rewrite(inverse);", ""),
    "reflect_pasting": ("rewrite(pasted);", ""),
}
PI = "verum-source-pi-id/1"
FINITE = "verum-source-finite/1"
NATIVE = "verum-native/1"
ADMISSION = dict(max_bytes=1048576, max_nodes=65536, max_depth=128)
PROCESS = dict(wall_time_ms=5000, cpu_seconds=3, memory_bytes=536870912,
               stack_bytes=16777216, output_bytes=65536)
EXIT = dict(accepted=0, rejected=1, unsupported=2, resource_exhausted=3, inconclusive=4)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encode(value, *, sort=False):
    return json.dumps(value, separators=(",", ":"), sort_keys=sort, allow_nan=False).encode()


def same(actual, expected, label):
    # Python treats True == 1 and 0 == 0.0. The wire does not.
    require(encode(actual, sort=True) == encode(expected, sort=True), f"{label} mismatch")


def decode(data):
    def unique(pairs):
        result = dict(pairs)
        require(len(result) == len(pairs), "duplicate JSON field")
        return result

    return json.loads(data.decode("utf-8"), object_pairs_hook=unique)


def read(root, path):
    data = subprocess.check_output(
        ["git", "--no-replace-objects", "-C", root, "cat-file", "blob", f"{GST}:{path}"],
        timeout=10,
    )
    require(len(data) <= ADMISSION["max_bytes"], f"input too large: {path}")
    return data


def verify_pair(source, policy):
    native = source.with_name("verum-proof")
    require(set(policy) == {"schema", "profile", "source_sha256", "native_sha256", "checker"}
            and policy["schema"] == "gst-verum-toolchain/1" and policy["profile"] == NATIVE,
            "unsupported toolchain or foundation")
    for path, key in ((source, "source_sha256"), (native, "native_sha256")):
        with path.open("rb") as stream:
            digest = hashlib.file_digest(stream, "sha256").hexdigest()
        require(digest == policy[key], f"incompatible {key}: {digest}")
    return native


def vectors(root, policy):
    lock = decode(read(root, "canon/replay-lock.json"))
    job = lock["jobs"]["verum"]
    require(lock["schema"] == "gst-replay-lock/1" and job["checker"] == policy["source_sha256"]
            and job["binding"]["profile"] == PI
            and set(job["observed"]) == set(MUTATIONS), "job/toolchain mismatch")
    inputs = {}
    for path, digest in job["binding"]["inputs"].items():
        inputs[path] = read(root, path)
        require(sha(inputs[path]) == digest, f"replay input mismatch: {path}")
    sources = {sha(data): data.decode() for name, data in inputs.items() if name.endswith(".vr")}
    for name, (old, new) in MUTATIONS.items():
        prefix = f"tests/fixtures/verum/{name}."
        original = decode(inputs[prefix + "original.json"])
        body = sources[original["source"]["sha256"]]
        require(body.count(old) == 1, f"ambiguous mutation in {name}")
        yield dict(profile=PI, declaration=name, source=body), original, True
        yield (dict(profile=PI, declaration=name, source=body.replace(old, new)),
               decode(inputs[prefix + "mutant.json"]), False)

    for body in ("x", "false"):
        path = f"noesis/crates/noesis-core/tests/fixtures/finite-{body}.json"
        code = "fn bounded(x: Bool) -> Bool requires x ensures result { " + body + " }"
        yield dict(profile=FINITE, declaration="bounded", source=code), decode(read(root, path)), body == "x"


def invoke(command, request, max_output):
    data = encode(request)
    require(len(data) <= ADMISSION["max_bytes"], "request exceeds input limit")
    with tempfile.TemporaryFile() as output:
        process = subprocess.run(command, input=data, stdout=output, timeout=15)
        require(process.returncode >= 0, f"{command[0]} interrupted by signal {-process.returncode}")
        output.seek(0)
        raw = output.read(max_output + 1)
    require(len(raw) <= max_output, "worker output limit exceeded")
    return process.returncode, decode(raw), sha(raw)


def check_direct(query, report, expected, positive, checker):
    """Return only the judgments actually produced, including auxiliary finite evidence."""
    same(report, expected, f"{query['declaration']} direct report")
    binding = report["source"]
    raw = query["source"].encode()
    span = binding["span"]
    require(report["profile"] == query["profile"] and query["profile"] in (PI, FINITE)
            and binding["declaration"] == query["declaration"]
            and binding["sha256"] == sha(raw) and 0 <= span["start"] < span["end"] <= len(raw)
            and span["sha256"] == sha(raw[span["start"]:span["end"]]), "wrong source binding")
    require(report["status"] == ("verified" if positive else "rejected"), "unexpected source outcome")
    jobs = {}
    if positive:
        require(report["diagnostic"] is None, "diagnostic on verified source")
        closed = report["conclusion"]
        for binder in reversed(report["telescope"]):
            closed = {"Pi": [binder["domain"], closed]}
        same(report["judgment"]["statement"], closed, "closed statement")
        jobs["primary"] = report
    else:
        code = "ill_typed_source" if query["profile"] == PI else "type_mismatch"
        require(report["judgment"] is None and report["diagnostic"]["code"] == code,
                "mutation did not fail semantically")
        if query["profile"] == PI:
            require(report["native"] is None, "unexpected native result before elaboration")
        else:
            check_native(report["native"], checker, "rejected", "type_mismatch", ADMISSION)
            require(report["native"]["worker"] is None, "unexpected source supervisor")
    if query["profile"] == FINITE:
        if positive:
            jobs["requires"] = report["implementation"]["requires_evidence"]
        else:
            jobs["counterexample"] = report["counterexample"]
    for role, evidence in jobs.items():
        judgment = evidence["judgment"]
        check_native(evidence["native"], checker, "accepted", None, ADMISSION)
        require(evidence["native"]["worker"] is None and judgment["profile"] == NATIVE,
                "unexpected direct worker or judgment profile")
        same(judgment["statement"], judgment["certificate"]["claimed_type"], "certificate claim")
        if role != "primary":
            require(sha(encode(judgment)) == evidence["judgment_sha256"], "auxiliary judgment digest")
    return {role: evidence["judgment"] for role, evidence in jobs.items()}


def check_native(report, checker, outcome, code, admission):
    require(set(report) == {"profile", "checker", "accepted", "outcome", "limits", "worker", "diagnostic"},
            "unexpected native fields")
    diagnostic = report["diagnostic"]
    require(report["profile"] == NATIVE and report["checker"] == checker, "checker identity mismatch")
    same(report["limits"], admission, "admission")
    accepted = outcome == "accepted"
    require(report["outcome"] == outcome and report["accepted"] is accepted
            and accepted == (diagnostic is None)
            and (accepted or (isinstance(diagnostic, dict) and diagnostic.get("code") == code)),
            f"expected {outcome}/{code}, received {report['outcome']}/{diagnostic}")


def inherited_limits(process=PROCESS):
    def bound(key, requested):
        ceilings = [value for value in resource.getrlimit(key) if value != resource.RLIM_INFINITY]
        return min([process[requested], *ceilings])

    return {
        "cpu_seconds": bound(resource.RLIMIT_CPU, "cpu_seconds"),
        "stack_bytes": bound(resource.RLIMIT_STACK, "stack_bytes"),
        "output_bytes": bound(resource.RLIMIT_FSIZE, "output_bytes"),
        "address_space_bytes": None if sys.platform == "darwin" else bound(resource.RLIMIT_AS, "memory_bytes"),
    }


def check_supervised(exit_code, report, checker, outcome, code, admission, process):
    check_native(report, checker, outcome, code, admission)
    require(exit_code == EXIT[outcome], "native exit status conflicts with outcome")
    # A zero wall budget is refused by the supervisor before worker launch.
    if not process["wall_time_ms"]:
        require(outcome == "resource_exhausted" and code == "wall_limit", "zero wall budget")
    installed = inherited_limits(process) if process["wall_time_ms"] else None
    same(report["worker"], {"requested": {"admission": admission, "process": process},
                            "installed": installed}, "supervisor receipt")


def replay(native, checker, judgment, outcome="accepted", code=None, *, nodes=None, wall=None):
    command = [native]
    admission, process = ADMISSION.copy(), PROCESS.copy()
    if nodes is not None:
        command.extend(["--max-nodes", str(nodes)])
        admission["max_nodes"] = nodes
    if wall is not None:
        command.extend(["--wall-ms", str(wall)])
        process["wall_time_ms"] = wall
    status, report, digest = invoke(command, judgment, PROCESS["output_bytes"])
    check_supervised(status, report, checker, outcome, code, admission, process)
    return {"judgment_sha256": sha(encode(judgment)), "statement_sha256": sha(encode(judgment["statement"])),
            "exit": status, "report_sha256": digest, "report": report}


def qualify(root, source):
    policy = decode(read(root, "canon/verum-toolchain.json"))
    native = verify_pair(source, policy)
    checker = policy["checker"]
    cases = []
    sample = None
    for query, expected, positive in vectors(root, policy):
        mode = "--worker" if query["profile"] == PI else "--check-requires"
        status, report, digest = invoke([source, mode], query, 4 * ADMISSION["max_bytes"])
        require(status == 0, f"source worker exited {status}")
        jobs = check_direct(query, report, expected, positive, checker)
        cases.append({
            "request_sha256": sha(encode(query)), "source": report["source"], "mode": mode,
            "profile": query["profile"], "status": report["status"], "diagnostic": report["diagnostic"],
            "elaborator": report["elaborator"], "direct_report_sha256": digest,
            "supervised_native": {role: replay(native, checker, judgment) for role, judgment in jobs.items()},
        })
        if sample is None and "primary" in jobs:
            sample = jobs["primary"]
            unknown = dict(query, profile="verum-source-pi-id/999")
    require(sample is not None, "no positive control")
    result, unsupported, digest = invoke([source, "--worker"], unknown, 4 * ADMISSION["max_bytes"])
    require(result == 0 and unsupported["profile"] == unknown["profile"]
            and unsupported["source"]["sha256"] == sha(unknown["source"].encode())
            and unsupported["status"] == "unsupported" and unsupported["native"] is None
            and unsupported["judgment"] is None and unsupported["diagnostic"]["code"] == "unsupported_profile",
            "unknown source profile did not yield an explicit refusal")
    changed = dict(sample, statement={"Universe": {"Concrete": 0}})
    changed_claim = dict(sample["certificate"], claimed_type=changed["statement"])
    controls = [
        replay(native, checker, changed, "rejected", "statement_mismatch"),
        replay(native, checker, dict(changed, certificate=changed_claim),
               "rejected", "type_mismatch"),
        replay(native, checker, dict(sample, profile="verum-native/999"),
               "unsupported", "unsupported_profile"),
        replay(native, checker, sample, "resource_exhausted", "structural_limit", nodes=1),
        replay(native, checker, sample, "resource_exhausted", "wall_limit", wall=0),
    ]
    verify_pair(source, policy)
    source_control = {"request_sha256": sha(encode(unknown)), "report_sha256": digest, "report": unsupported}
    return {"schema": "verum-gst-qualification/1", "toolchain": policy, "gst_commit": GST,
            "source_mode": "direct", "cases": cases, "source_control": source_control, "native_controls": controls}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("gst", type=Path, help="read-only GST checkout")
    cli.add_argument("source", type=Path, help="reviewed verum-source-replay beside verum-proof")
    args = cli.parse_args()
    try:
        result = qualify(args.gst, args.source.resolve(strict=True))
    except (OSError, ValueError, TypeError, KeyError, RecursionError, subprocess.SubprocessError) as error:
        sys.exit(f"GST replay qualification failed: {error}")
    print(json.dumps(result, indent=2))
