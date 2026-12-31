"""Offline comparison of a reviewed linux-gst-direct.json with pinned GST inputs.

Independent approval of the three raw file digests and worker revision is
required. This checks the disclosed terms and the consistency of receipts.
It does not execute workers, prove that they ran or observe the runner's limits.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

import check_linux_pair as pair
import check_replay as gate
import linux_pair_policy as policy
from check_external import TYPE, app, binder, pi, term
from check_replay import encode, require, same, sha


def equal(ty, lhs, rhs):
    return {"Id": dict(ty=term(ty), lhs=term(lhs), rhs=term(rhs))}


def balance_signature():
    """Independent telescope of balance_excess. De Bruijn zero is the newest binder."""
    telescope = [binder(0, "real", TYPE), binder(3, "mul", pi(0, 1, 2))]
    for i, name in enumerate(("one", "a", "inv", "alpha", "coherence", "excess")):
        telescope.append(binder(i + 4, name, i + 1))
    assoc = equal(10, app(9, 2, app(9, 1, 0)), app(9, app(9, 2, 1), 0))
    telescope.extend([
        binder(13, "assoc", pi(7, 8, 9, assoc)),
        binder(15, "neutral", pi(8, equal(9, app(8, 7, 0), 0))),
        binder(16, "inverse", equal(9, app(8, 5, 6), 7)),
        binder(17, "balance", equal(10, app(9, 5, 4), app(9, 7, 3))),
    ])
    return telescope, equal(11, app(10, 7, app(10, 6, 5)), 4)


BOOL = {"Data": dict(name=gate.FINITE + ":Bool", level={"Concrete": 0}, constructors=[[], []])}
FALSE, TRUE = ({"Construct": dict(data=BOOL, constructor=i, args=[])} for i in (0, 1))


def finite_types():
    """Rebuild requires x, ensures result for x and for the constant false."""
    def branch(scrutinee, no, yes):
        return {"Induct": dict(scrutinee=scrutinee, motive={"Lam": [BOOL, BOOL]}, cases=[no, yes])}

    # Conjunctions start at true. The first Var 0 is x, the second the local result.
    predicate = branch(TRUE, FALSE, term(0))

    def obligation(result, body):
        ensures = {"Let": dict(value=result, body=predicate)}
        return {"Let": dict(value={"Lam": [BOOL, branch(predicate, TRUE, ensures)]}, body=body)}

    return dict(primary=obligation(term(0), pi(BOOL, equal(BOOL, app(1, 0), TRUE))),
                requires={"Sigma": [BOOL, equal(BOOL, app({"Lam": [BOOL, predicate]}, 0), TRUE)]},
                counterexample=equal(BOOL, obligation(FALSE, app(0, TRUE)), FALSE))


def source_cases(controls, checker):
    """Derive all expected roles before consuming any source trace from the report."""
    telescope, conclusion = balance_signature()
    types = finite_types()
    balance = pi(*(b["domain"] for b in telescope), conclusion)
    roster = [
        (gate.PI, "balance_excess", True, {"primary": balance}),
        (gate.PI, "balance_excess", False, {}),
        (gate.FINITE, "bounded", True, {k: types[k] for k in ("primary", "requires")}),
        (gate.FINITE, "bounded", False, {"counterexample": types["counterexample"]}),
    ]
    for (query, fixture, positive), (profile, name, sign, roles) in zip(controls, roster, strict=True):
        same((query["profile"], query["declaration"], positive), (profile, name, sign), "GST case")
        jobs = gate.check_direct(query, fixture, fixture, positive, checker)
        same(list(jobs), list(roles), "native roles in GST fixture")
        if profile == gate.PI and positive:
            same(fixture["telescope"], telescope, "balance_excess binders")
            same(fixture["conclusion"], conclusion, "balance_excess conclusion")
        if profile == gate.FINITE:
            evidence = fixture["implementation"]["requires_evidence"] if positive else fixture["counterexample"]
            # The requires witness stores terms. Diagnostics display argument strings.
            same(evidence["arguments"], [TRUE] if positive else ["true"], "finite input witness")
            if positive:
                same(evidence["status"], "inhabited", "requires")
            else:
                same(evidence["obligation"], dict(owner=fixture["source"], kind="function_contract",
                                                    call=None, callee=None), "counterexample owner")
        for role, statement in roles.items():
            same(jobs[role]["statement"], statement, f"{name} {role} closed type")
        # The pinned direct worker writes serde_json without a trailing newline.
        yield dict(mode="--worker" if profile == gate.PI else "--check-requires",
                   profile=profile, status=fixture["status"], source=fixture["source"],
                   request_sha256=sha(encode(query)), receipt_sha256=sha(encode(fixture))), jobs


def control_cases():
    """The four separate probes of the native checker, in submission order."""
    # Pin the identity theorem and its direct proof independently of the
    # producer. Another valid inhabitant gives different control requests.
    statement = pi(TYPE, 0, 1)
    proof = {"Lam": [TYPE, {"Lam": [term(0), term(0)]}]}
    good = dict(profile=gate.NATIVE, statement=statement,
                certificate=dict(term=proof, claimed_type=statement,
                                 metadata=dict(declaration="identity", profile=gate.PI)))
    bad = dict(good, certificate=dict(good["certificate"], term=TYPE))
    return [(good, "accepted", None),
            (bad, "rejected", dict(code="type_mismatch", stage="substitution",
                                   message="The native checker did not establish the judgment.")),
            (dict(good, statement=TYPE), "rejected",
             dict(code="statement_mismatch", stage="statement",
                  message="The certificate claims a different formal statement.")),
            (good, "resource_exhausted", dict(code="wall_limit", stage="process",
                                             message="The isolated checker exhausted its wall-clock budget."))]


def declared_limits(installed):
    # RLIMIT_AS is enforced on Linux. The runner may have inherited stricter
    # ceilings than requested. Reading this reviewer's getrlimit would be wrong.
    limits = dict(cpu_seconds="cpu_seconds", address_space_bytes="memory_bytes",
                  stack_bytes="stack_bytes", output_bytes="output_bytes")
    require(isinstance(installed, dict) and installed.keys() == limits.keys(), "Linux resource declaration")
    for key, requested in limits.items():
        value = installed[key]
        require(type(value) is int and 0 < value <= gate.PROCESS[requested], f"invalid Linux {key}")
    # InstalledLimits has a fixed serde field order. Never inherit the
    # submitted order from the first receipt when rebuilding stdout.
    return {key: installed[key] for key in limits}


def check_job(row, judgment, checker, installed, outcome="accepted", diagnostic=None, *, disclose=False):
    wall = outcome == "resource_exhausted"
    process = dict(gate.PROCESS, wall_time_ms=0) if wall else gate.PROCESS
    worker = dict(requested=dict(admission=gate.ADMISSION, process=process), installed=None if wall else installed)
    report = dict(profile=gate.NATIVE, checker=checker, accepted=outcome == "accepted", outcome=outcome,
                  limits=gate.ADMISSION, worker=worker, diagnostic=diagnostic)
    # worker_with_limits writes the complete Report, including its receipt,
    # without LF. With zero wall time only the supervisor writes a report.
    body = encode(report)
    if not wall:
        require(len(body) <= installed["output_bytes"], "declared output limit below child receipt size")
    # main appends LF after validating that report. gate.invoke limits and
    # hashes the supervisor's stdout separately.
    stdout = body + b"\n"
    require(len(stdout) <= gate.PROCESS["output_bytes"], "native supervisor output limit")
    expected = dict(judgment_sha256=sha(encode(judgment)), statement_sha256=sha(encode(judgment["statement"])),
                    exit=gate.EXIT[outcome], report_sha256=sha(stdout), report=report)
    if disclose:
        require(encode(row["judgment"]) == encode(judgment), "submitted judgment differs from pinned term or type")
        expected.update(judgment=judgment, term_sha256=sha(encode(judgment["certificate"]["term"])))
    same(row, expected, "supervised native evidence")
    require(encode(row["report"]) == body, "native report wire order")


def compare(report, controls, checker):
    cases = list(source_cases(controls, checker))
    require(type(report["source"]) is list and len(report["source"]) == 4, "expected four source traces")
    require(type(report["native"]) is list and len(report["native"]) == 4, "expected four separate controls")
    installed = declared_limits(report["native"][0]["report"]["worker"]["installed"])
    result = []
    for trace, (header, jobs) in zip(report["source"], cases, strict=True):
        actual = trace["supervised_native"]
        same(trace, dict(header, supervised_native=actual), "ordered source receipt")
        require(isinstance(actual, dict) and actual.keys() == jobs.keys(), "missing or extra native role")
        for role, judgment in jobs.items():
            check_job(actual[role], judgment, checker, installed, disclose=True)
            result.append(dict(declaration=header["source"]["declaration"], role=role,
                               judgment_sha256=actual[role]["judgment_sha256"],
                               statement_sha256=actual[role]["statement_sha256"],
                               term_sha256=actual[role]["term_sha256"]))
    for row, (judgment, outcome, diagnostic) in zip(report["native"], control_cases(), strict=True):
        check_job(row, judgment, checker, installed, outcome, diagnostic)
    return dict(judgments=result, declared_installed=installed, separate_controls=len(report["native"]))


def review(path, report_sha256, gst, pin, pin_sha256, preparation, preparation_sha256,
           source_revision, elaborator):
    policy_pin = pair.load_pin(pin, pin_sha256)
    record = pair.load_pin(preparation, preparation_sha256, "preparation")
    policy.check_preparation(record, source_revision, policy_pin, pin_sha256, elaborator)
    require(set(policy_pin) == {"schema", "profile", "checker", "source_sha256", "native_sha256"},
            "unexpected toolchain fields")
    for role in ("source_sha256", "native_sha256"):
        require(re.fullmatch("[0-9a-f]{64}", policy_pin[role]), f"invalid {role}")
    require(policy_pin["source_sha256"] != policy_pin["native_sha256"], "duplicate worker identity")
    for abi in record["abi"].values():
        versions = abi.get("versions")
        require(isinstance(versions, list) and versions and versions == sorted(set(versions))
                and all(re.fullmatch(r"GLIBC_\d+\.\d+(?:\.\d+)?", v) for v in versions),
                "invalid declared ELF version requirements")
        required = max(tuple(map(int, v[6:].split("."))) for v in versions)
        require(abi["format"] == "ELF" and abi["interpreters"] == [pair.LOADER]
                and type(abi["bytes"]) is int and 0 < abi["bytes"] <= pair.MAX_WORKER_BYTES
                and "libc.so.6" in abi["dependencies"] and set(abi["dependencies"]) <= pair.LIBRARIES
                and abi["required_glibc"] == ".".join(map(str, required)) and required <= pair.UBUNTU_GLIBC,
                "unsupported declared ELF metadata")
    controls = pair.gst_controls(gst, pin, policy_pin, elaborator)
    with path.open("rb") as stream:
        raw = stream.read(gate.ADMISSION["max_bytes"] + 1)
    require(len(raw) <= gate.ADMISSION["max_bytes"], "Linux evidence exceeds 1 MiB")
    same(sha(raw), report_sha256, "Linux report SHA-256")
    report = gate.decode(raw)
    expected = dict(schema="verum-linux-pair-smoke/1", scope="gst-direct-controls",
                    target=pair.TARGET, host_glibc="2.39", host_os="ubuntu-24.04", abi=record["abi"],
                    gst_revision=gate.MODULE_GST, manifest_sha256=pin_sha256, pin=policy_pin,
                    preparation_schema=record["schema"], preparation_sha256=preparation_sha256,
                    source_revision=source_revision, elaborator=elaborator, modules=None)
    same({k: v for k, v in report.items() if k not in ("source", "native")}, expected, "Linux report context")
    return dict(scope="offline-gst-direct-comparison", workers_executed=False, runtime_limits_observed=False,
                report_sha256=report_sha256, reviewed_context=expected,
                **compare(report, controls, policy_pin["checker"]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    for field in ("gst", "pin", "preparation"):
        parser.add_argument("--" + field, type=Path, required=True)
    for field in ("report-sha256", "pin-sha256", "preparation-sha256", "source-revision", "elaborator"):
        parser.add_argument("--" + field, required=True)
    try:
        print(json.dumps(review(**vars(parser.parse_args())), allow_nan=False))
    except (ValueError, KeyError, TypeError, AttributeError, OSError, RecursionError,
            subprocess.SubprocessError) as error:
        sys.exit(f"Linux evidence comparison failed: {error}")
