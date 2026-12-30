#!/usr/bin/env python3
"""Offline Linux x86_64 GNU smoke gate for two already built proof workers.

python3 -B scripts/gst/check_linux_pair.py BIN_DIR --pin APPROVED.json \
    --elaborator APPROVED_HEX [--stage NEW_DIR]

Supply gst-verum-toolchain/1 and the elaborator digest from independent
review. This command never learns pins from worker output. Requires Python
3.11+, readelf and an executable temporary filesystem. Only the workers and
these small reviewed probes are in scope. A pass covers the current host,
not older libc versions, the compiler, stdlib or a GST checkout.
"""

import argparse
import json
import os
from pathlib import Path
import platform
import re
import shutil
import struct
import subprocess
import sys
import tempfile

import check_replay as gate
from check_external import TYPE, app, binder, binding, pi, term
from check_replay import encode, require, same, sha

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ci"))
from check_aot_dependencies import InspectionError, parse_elf, run_inspector
from check_release_assets import binary_identity

TARGET = "x86_64-unknown-linux-gnu"
SOURCE = "verum-source-replay"
NATIVE = "verum-proof"
LOADER = "/lib64/ld-linux-x86-64.so.2"
LIBRARIES = {"libc.so.6", "libgcc_s.so.1", "libm.so.6", "libpthread.so.0",
             "libdl.so.2", "librt.so.1", "ld-linux-x86-64.so.2"}


def host_version():
    require(sys.platform == "linux" and platform.machine() == "x86_64"
            and struct.calcsize("P") == 8 and sys.byteorder == "little", f"requires {TARGET}")
    require(not any(os.environ.get(k) for k in ("LD_PRELOAD", "LD_AUDIT", "LD_LIBRARY_PATH")),
            "requires unmodified system loader paths")
    value = os.confstr("CS_GNU_LIBC_VERSION") or ""
    require(re.fullmatch(r"glibc \d+\.\d+", value), "GNU libc host required")
    return value.split()[1]


def inspect(path, host):
    same(binary_identity(path), ("ELF", "x86_64"), "ELF machine")
    with path.open("rb") as stream:
        ident = stream.read(9)
    require(ident[7] in (0, 3) and ident[8] == 0, "unexpected ELF OS ABI")
    text = run_inspector(["readelf", "--wide", "--file-header", "--program-headers",
                          "--dynamic", "--version-info", str(path)])
    abi = parse_elf(text)
    same(abi["interpreters"], [LOADER], "GNU program interpreter")
    libs = set(abi["dependencies"])
    require("libc.so.6" in libs and libs <= LIBRARIES, f"unexpected host libraries: {sorted(libs)}")
    require(not re.search(r"\((?:RPATH|RUNPATH)\)", text), "embedded loader path")
    versions = abi["versions"]
    require(versions and all(re.fullmatch(r"GLIBC_\d+\.\d+(?:\.\d+)?", v) for v in versions),
            "expected versioned GNU libc imports")
    needed = max(tuple(map(int, v[6:].split("."))) for v in versions)
    require(needed <= tuple(map(int, host.split("."))), "requires newer glibc than runner")
    return abi


def check_inputs(directory, pin, elaborator):
    require(isinstance(pin, dict), "expected an independent toolchain pin")
    for value in (elaborator, pin.get("checker"), pin.get("source_sha256"), pin.get("native_sha256")):
        require(isinstance(value, str) and re.fullmatch("[0-9a-f]{64}", value),
                "expected a lowercase 256-bit identity")
    require(pin["source_sha256"] != pin["native_sha256"], "two distinct workers required")
    for name in (SOURCE, NATIVE):
        path = directory / name
        require(not path.is_symlink() and path.is_file() and os.access(path, os.X_OK),
                f"expected regular executable {name}")
    gate.verify_pair(directory / SOURCE, pin)


# Independent closed terms for the base and the importing theorem. The
# imported value is ascribed its reviewed type and bound by one local Let.
BASE = "public theorem identity(a:Type,x:a):a proof=x;"
ROOT = "mount demo.base.identity as pick; public theorem use_identity(a:Type,x:a):a proof=pick(a,x);"
STATEMENT = pi(TYPE, 0, 1)


def judgment(importing=False):
    body = term(0)
    if importing:
        value = app({"Lam": [STATEMENT, term(0)]}, judgment()["certificate"]["term"])
        body = {"Let": dict(value=value, body=app(0, 2, 1))}
    proof = {"Lam": [TYPE, {"Lam": [term(0), body]}]}
    metadata = dict(declaration="use_identity" if importing else "identity", profile=gate.PI)
    return dict(profile=gate.NATIVE, statement=STATEMENT,
                certificate=dict(term=proof, claimed_type=STATEMENT, metadata=metadata))


def worker():
    return dict(requested=dict(admission=gate.ADMISSION, process=gate.SOURCE_PROCESS),
                installed=gate.inherited_limits(gate.SOURCE_PROCESS))


def check_source(source, checker, elaborator):
    traces = []
    for query, outcome, reason in [
        (dict(profile=gate.PI, source=BASE, declaration="identity"), "accepted", None),
        (dict(profile=gate.PI, source=BASE.replace("proof=x", "proof=a"), declaration="identity"),
         "rejected", "ill_typed_source"),
        (dict(profile=gate.FINITE, source="fn t(x:Int)->Bool ensures result { true }", declaration="t"),
         "unsupported", "unsupported_source_construct"),
    ]:
        status, receipt, digest = gate.invoke([source, "--supervised"], query, gate.SOURCE_PROCESS["output_bytes"])
        require(status == 0, "source supervisor did not complete")
        report = receipt["report"]
        same(receipt, dict(schema="verum-source-supervised/1", request_sha256=sha(encode(query)),
                           check_requires=False, checker=checker, elaborator=elaborator, outcome=outcome,
                           diagnostic=report["diagnostic"], worker=worker(), report=report), "source receipt")
        require(report["elaborator"] == elaborator and report["profile"] == query["profile"]
                and report["source"]["declaration"] == query["declaration"]
                and report["source"]["sha256"] == sha(query["source"].encode()), "source input mismatch")
        if reason:
            require(report["status"] == outcome and report["diagnostic"]["code"] == reason
                    and report["native"] is None and report["judgment"] is None, "wrong source refusal")
        else:
            same(report["source"], binding(BASE.encode(), "identity"), "source binding")
            same(report["telescope"], [binder(0, "a", TYPE), binder(1, "x", 0)], "identity telescope")
            same(report["conclusion"], term(1), "identity conclusion")
            same(report["judgment"], judgment(), "independent identity judgment")
            require(report["status"] == "verified" and report["diagnostic"] is None
                    and report["native"]["worker"] is None, "invalid direct source verdict")
            gate.check_native(report["native"], checker, "accepted", None, gate.ADMISSION)
        traces.append(dict(outcome=outcome, diagnostic=reason, request_sha256=receipt["request_sha256"],
                           receipt_sha256=digest, worker=receipt["worker"]))
    return traces


def module_fixture(checker, elaborator):
    request = dict(schema="verum-source-modules/1", profile=gate.PI, root="demo.root",
                   modules=[dict(name="demo.base", source=BASE), dict(name="demo.root", source=ROOT)])
    nodes, evidence = [], []
    for i, item in enumerate(request["modules"]):
        j = judgment(bool(i))
        declaration = j["certificate"]["metadata"]["declaration"]
        location = binding(item["source"].encode(), declaration)
        imports = [dict(alias="pick", module="demo.base", declaration="identity")] if i else []
        common = dict(name=item["name"], canonical_sha256=location["sha256"], imports=imports)
        nodes.append(dict(**common, declaration=declaration, span=location["span"],
                          statement_sha256=sha(encode(STATEMENT)), judgment_sha256=sha(encode(j))))
        evidence.append(dict(**common, source=location, judgment=j))
    goal = dict(schema="verum-module-goal/1", profile=gate.PI, root=request["root"],
                elaborator=elaborator, native_profile=gate.NATIVE, checker=checker, nodes=nodes)
    return request, dict(goal=goal, evidence=evidence)


def check_modules(source, checker, elaborator, scratch):
    request, review = module_fixture(checker, elaborator)
    goal = scratch / "goal.json"
    goal.write_bytes(encode(review["goal"]))
    # No sibling in this separate directory. Never rename the supplied pair.
    alone = scratch / SOURCE
    os.link(source, alone)
    partial = dict(request, modules=request["modules"][1:])
    traces = []
    for binary, data, reason in ((source, request, None), (source, partial, "missing_module"),
                                  (alone, request, "worker_unavailable")):
        status, receipt, digest = gate.invoke([binary, "--modules-replay", goal], data,
                                              gate.SOURCE_PROCESS["output_bytes"])
        require(receipt["schema"] == "verum-module-replay/1"
                and receipt["request_sha256"] == sha(encode(data)), "module request mismatch")
        same(receipt["worker"], worker(), "module source limits")
        if reason:
            require(status == 1 and receipt["outcome"] == "inconclusive"
                    and receipt["failure"]["diagnostic"]["code"] == reason, "wrong module refusal")
            if reason == "missing_module":
                require(receipt["review"] is None and receipt["native"] == []
                        and receipt["failure"]["outcome"] == "rejected", "incomplete closure admitted")
        else:
            require(status == 0 and receipt["outcome"] == "accepted" and receipt["failure"] is None,
                    "module replay failed")
            same(receipt["review"], review, "full module closure")
            require(len(receipt["native"]) == 2, "incomplete native replay")
            for report, item in zip(receipt["native"], review["evidence"], strict=True):
                live = gate.replay(source.with_name(NATIVE), checker, item["judgment"])
                same(report, live["report"], "independent module replay")
        traces.append(dict(outcome=receipt["outcome"], diagnostic=reason, request_sha256=receipt["request_sha256"],
                           receipt_sha256=digest, worker=receipt["worker"]))
    return dict(goal=review["goal"], cases=traces)


def qualify(directory, pin, elaborator, stage=None):
    host = host_version()
    check_inputs(directory, pin, elaborator)
    if stage:
        require(not os.path.lexists(stage), "stage destination already exists")
    with tempfile.TemporaryDirectory(dir=stage.parent if stage else None) as tmp:
        scratch = Path(tmp).resolve()
        pair = scratch / "bin"
        pair.mkdir()
        for name in (SOURCE, NATIVE):
            shutil.copyfile(directory / name, pair / name)
            (pair / name).chmod(0o500)
        check_inputs(pair, pin, elaborator)
        abi = {name: inspect(pair / name, host) for name in (SOURCE, NATIVE)}
        checker = pin["checker"]
        sources = check_source(pair / SOURCE, checker, elaborator)
        positive = judgment()
        invalid = dict(positive, certificate=dict(positive["certificate"], term=TYPE))
        native = [gate.replay(pair / NATIVE, checker, positive),
                  gate.replay(pair / NATIVE, checker, invalid, "rejected", "type_mismatch"),
                  gate.replay(pair / NATIVE, checker, dict(positive, statement=TYPE),
                              "rejected", "statement_mismatch"),
                  gate.replay(pair / NATIVE, checker, positive, "resource_exhausted", "wall_limit", wall=0)]
        modules = check_modules(pair / SOURCE, checker, elaborator, scratch)
        check_inputs(pair, pin, elaborator)
        check_inputs(directory, pin, elaborator)
        if stage:
            pair.rename(stage)
    return dict(schema="verum-linux-pair-smoke/1", target=TARGET, host_glibc=host, abi=abi,
                pin=pin, elaborator=elaborator, source=sources, native=native, modules=modules)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--pin", type=Path, required=True)
    parser.add_argument("--elaborator", required=True)
    parser.add_argument("--stage", type=Path, help="retain the two checked executables in a new directory")
    args = parser.parse_args()
    try:
        result = qualify(args.directory, gate.decode(args.pin.read_bytes()), args.elaborator, args.stage)
        print(json.dumps(result, allow_nan=False))
    except (InspectionError, OSError, ValueError, TypeError, KeyError, RecursionError,
            subprocess.SubprocessError) as error:
        sys.exit(f"Linux proof pair check failed: {error}")
