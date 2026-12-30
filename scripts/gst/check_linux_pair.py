#!/usr/bin/env python3
"""Offline Linux x86_64 GNU smoke gate for two already built proof workers.

python3 -B scripts/gst/check_linux_pair.py BIN_DIR --pin APPROVED.json \
    --pin-sha256 PIN_HEX --elaborator ELABORATOR_HEX [--stage NEW_DIR] \
    [--require-gst-policy GST_GIT --preparation PREPARATION.json \
     --preparation-sha256 PREPARATION_HEX --source-revision VERUM_COMMIT]

Obtain both digests, the source revision and elaborator from independent review.
Requires Python 3.11+, readelf and an executable temporary filesystem on
Ubuntu 24.04 x86_64. This checks the pair and the selected probes only.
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
import linux_pair_policy as policy
from check_external import TYPE, app, binder, binding, pi, term
from check_replay import encode, require, same, sha
from linux_pair_policy import NATIVE, SOURCE, TARGET

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ci"))
from check_aot_dependencies import InspectionError, parse_elf, run_inspector
from check_release_assets import binary_identity

UBUNTU_GLIBC = (2, 39)
MAX_WORKER_BYTES = 32 << 20
MAX_PIN_BYTES = 64 << 10
LOADER = "/lib64/ld-linux-x86-64.so.2"
LIBRARIES = {"libc.so.6", "libgcc_s.so.1", "libm.so.6", "libpthread.so.0",
             "libdl.so.2", "librt.so.1", "ld-linux-x86-64.so.2"}


def host_version():
    require(sys.platform == "linux" and platform.machine() == "x86_64"
            and struct.calcsize("P") == 8 and sys.byteorder == "little", f"requires {TARGET}")
    require(not any(os.environ.get(k) for k in ("LD_PRELOAD", "LD_AUDIT", "LD_LIBRARY_PATH")),
            "requires unmodified system loader paths")
    release = platform.freedesktop_os_release()
    require(release.get("ID") == "ubuntu" and release.get("VERSION_ID") == "24.04",
            "requires Ubuntu 24.04")
    value = os.confstr("CS_GNU_LIBC_VERSION") or ""
    require(value == "glibc " + ".".join(map(str, UBUNTU_GLIBC)), "Ubuntu 24.04 GNU libc required")
    return value.split()[1]


def load_pin(path, expected, label="manifest"):
    require(isinstance(expected, str) and re.fullmatch("[0-9a-f]{64}", expected),
            f"invalid {label} SHA-256")
    require(path.is_file(), f"expected a regular {label} file")
    with path.open("rb") as stream:
        raw = stream.read(MAX_PIN_BYTES + 1)
    require(len(raw) <= MAX_PIN_BYTES, f"{label} exceeds 64 KiB")
    require(sha(raw) == expected, f"{label} SHA-256 mismatch")
    return gate.decode(raw)


def glibc_requirement(text, dependencies):
    # The version-symbol table alone may contain definitions. Require a
    # complete set of imports, including a versioned libc dependency.
    section = re.search(r"^Version needs section .* contains (\d+) entr(?:y|ies):", text, re.M)
    require(section is not None and "(VERNEED)" in text
            and re.findall(r"\(VERNEEDNUM\)\s+(\d+)", text) == [section[1]],
            "missing or inconsistent ELF version needs")
    records = re.split(r"^\s*\S+:\s+Version:\s+1\s+File:\s+", text[section.end():], flags=re.M)[1:]
    require(len(records) == int(section[1]), "incomplete ELF version needs")
    versions = set()
    for record in records:
        library = re.match(r"(\S+)\s+Cnt:\s+(\d+)", record)
        names = re.findall(r"\bName:\s+(\S+)", record)
        require(library and library[1] in dependencies and names and len(names) == int(library[2]),
                "incomplete ELF import versions")
        prefix = "GCC_" if library[1] == "libgcc_s.so.1" else "GLIBC_"
        for name in names:
            require(re.fullmatch(prefix + r"\d+\.\d+(?:\.\d+)?", name),
                    f"unsupported import version {name}")
            if prefix == "GLIBC_":
                versions.add(name)
    require(versions and any(r.startswith("libc.so.6 ") for r in records),
            "missing versioned libc imports")
    return versions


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
    versions = glibc_requirement(text, libs)
    same(sorted(versions), abi["versions"], "ELF version requirements")
    needed = max(tuple(map(int, v[6:].split("."))) for v in versions)
    require(needed <= UBUNTU_GLIBC, "requires newer glibc than Ubuntu 24.04")
    require(needed <= tuple(map(int, host.split("."))), "requires newer glibc than runner")
    abi["required_glibc"] = ".".join(map(str, needed))
    abi["bytes"] = path.stat().st_size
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
        require(0 < path.stat().st_size <= MAX_WORKER_BYTES,
                f"{name} must be nonempty and at most 32 MiB")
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


def gst_controls(root, manifest, pin, elaborator):
    """Read four fixed legacy vectors from reviewed blobs without running corpus code."""
    policy = "canon/verum-toolchain.json"
    require(not manifest.samefile(root / policy), "supply a separate Linux manifest")

    def read(path):
        return gate.read(root, path, gate.MODULE_GST)

    canonical = gate.decode(read(policy))
    for key in ("schema", "profile", "checker"):
        same(pin[key], canonical[key], f"GST {key}")
    same(elaborator, gate.GST_ELABORATOR, "GST elaborator")
    name = "balance_excess"
    source = read("tests/Bridges.vr").decode("utf-8")
    controls = []
    for positive, suffix in ((True, "original"), (False, "mutant")):
        fixture = gate.decode(read(f"tests/fixtures/verum/{name}.{suffix}.json"))
        query = dict(profile=gate.PI, declaration=name, source=source)
        controls.append((query, gate.expected_report(fixture, canonical, None), positive))
        if positive:
            source = gate.mutate_declaration(source, name, fixture["source"],
                                             gate.CORPORA[gate.MODULE_GST][name])
    for body in ("x", "false"):
        fixture = gate.decode(read(f"noesis/crates/noesis-core/tests/fixtures/finite-{body}.json"))
        source = "fn bounded(x: Bool) -> Bool requires x ensures result { " + body + " }"
        query = dict(profile=gate.FINITE, declaration="bounded", source=source)
        controls.append((query, gate.expected_report(fixture, canonical, None), body == "x"))
    return controls


def replay_evidence(native, checker, judgment):
    """Retain the precise source-produced input to the independent checker."""
    report = gate.replay(native, checker, judgment)
    same(report["judgment_sha256"], sha(encode(judgment)), "native judgment")
    same(report["statement_sha256"], sha(encode(judgment["statement"])), "native statement")
    return dict(report, judgment=judgment, term_sha256=sha(encode(judgment["certificate"]["term"])))


def check_legacy(source, checker, controls):
    traces = []
    for query, expected, positive in controls:
        mode = "--worker" if query["profile"] == gate.PI else "--check-requires"
        status, report, digest = gate.invoke([source, mode], query, 4 * gate.ADMISSION["max_bytes"])
        require(status == 0, f"source worker exited {status}")
        jobs = gate.check_direct(query, report, expected, positive, checker)
        traces.append(dict(mode=mode, status=report["status"], source=report["source"],
                           profile=report["profile"], request_sha256=sha(encode(query)),
                           receipt_sha256=digest, supervised_native={
                               role: replay_evidence(source.with_name(NATIVE), checker, proof)
                               for role, proof in jobs.items()
                           }))
    return traces


def qualify(directory, manifest, pin_sha256, elaborator, stage=None, gst=None, *,
            preparation=None, preparation_sha256=None, source_revision=None):
    provenance = (preparation, preparation_sha256, source_revision)
    legacy = gst is not None
    require(all((value is not None) == legacy for value in provenance),
            "--require-gst-policy, --preparation, --preparation-sha256 and --source-revision "
            "must be supplied together")
    pin = load_pin(manifest, pin_sha256)
    record = load_pin(preparation, preparation_sha256, "preparation") if legacy else None
    host = host_version()
    check_inputs(directory, pin, elaborator)
    binding = {}
    if legacy:
        policy.check_preparation(record, source_revision, pin, pin_sha256, elaborator)
        binding = dict(preparation_schema=record["schema"], preparation_sha256=preparation_sha256,
                       source_revision=source_revision)
    controls = gst_controls(gst, manifest, pin, elaborator) if legacy else None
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

        def confirm_inputs():
            check_inputs(pair, pin, elaborator)
            check_inputs(directory, pin, elaborator)
            load_pin(manifest, pin_sha256)
            if legacy:
                load_pin(preparation, preparation_sha256, "preparation")

        if legacy:
            same(record["abi"], abi, "preparation ELF metadata")
            confirm_inputs()
        checker = pin["checker"]
        if controls is not None:
            sources = check_legacy(pair / SOURCE, checker, controls)
        else:
            sources = check_source(pair / SOURCE, checker, elaborator)
        positive = judgment()
        invalid = dict(positive, certificate=dict(positive["certificate"], term=TYPE))
        native = [gate.replay(pair / NATIVE, checker, positive),
                  gate.replay(pair / NATIVE, checker, invalid, "rejected", "type_mismatch"),
                  gate.replay(pair / NATIVE, checker, dict(positive, statement=TYPE),
                              "rejected", "statement_mismatch"),
                  gate.replay(pair / NATIVE, checker, positive, "resource_exhausted", "wall_limit", wall=0)]
        modules = None if legacy else check_modules(pair / SOURCE, checker, elaborator, scratch)
        confirm_inputs()
        if stage:
            pair.rename(stage)
    return dict(schema="verum-linux-pair-smoke/1", target=TARGET, host_glibc=host, abi=abi,
                host_os="ubuntu-24.04", manifest_sha256=pin_sha256,
                scope="gst-direct-controls" if legacy else "supervised-and-modules",
                gst_revision=gate.MODULE_GST if legacy else None,
                pin=pin, elaborator=elaborator, source=sources, native=native, modules=modules, **binding)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--pin", type=Path, required=True)
    parser.add_argument("--pin-sha256", required=True, help="independently approved SHA-256 of the raw manifest")
    parser.add_argument("--elaborator", required=True)
    parser.add_argument("--require-gst-policy", type=Path, metavar="GST_GIT",
                        help="check the pinned GST direct protocol and four fixtures instead of newer modules")
    parser.add_argument("--preparation", type=Path, help="preparation.json required for GST")
    parser.add_argument("--preparation-sha256", help="independently approved SHA-256 of raw preparation.json")
    parser.add_argument("--source-revision", help="independently approved full Verum worker commit for GST")
    parser.add_argument("--stage", type=Path, help="retain the two checked executables in a new directory")
    args = parser.parse_args()
    try:
        result = qualify(args.directory, args.pin, args.pin_sha256, args.elaborator,
                         args.stage, args.require_gst_policy, preparation=args.preparation,
                         preparation_sha256=args.preparation_sha256, source_revision=args.source_revision)
        print(json.dumps(result, allow_nan=False))
    except (InspectionError, OSError, ValueError, TypeError, KeyError, RecursionError,
            subprocess.SubprocessError) as error:
        sys.exit(f"Linux proof pair check failed: {error}")
