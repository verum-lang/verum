"""Instantiate checked Verum judgments on a pinned GST model in Lean 4.35.0."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
EXPORTS = (
    ("period", "period", "Orbit"),
    ("period", "pair_delays", "Delays"),
    ("witnesses", "three_windows", "Three"),
    ("witnesses", "no_joint", "JointTest"),
    ("incidence", "incidence_factor", "FactorTest"),
    ("incidence", "pair_witness", "PairTest"),
)


def once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"expected one occurrence of {old!r}")
    return text.replace(old, new)


def declarations(root):
    """Slice only the pinned definitions and the classification header."""
    def take(path, digest, *spans):
        data = (root / path).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"stale source ranges in {path}")
        lines = data.decode().splitlines(keepends=True)
        return "".join("".join(lines[a - 1:b]) for a, b in spans)

    system = take("formal/math-foundations/lean4-mf-kernel/MathFoundations/Autogeny/ActionObservation.lean",
                  "ee6cb0059306e6ddf212971831632bdba686f0a0398daf0bd269f03c5b95242e", (9, 9), (13, 22))
    probe = take("formal/diakrisis/verification/ActicaSymmetry.lean",
                 "2823917d1f461ab167c77f84259d33096e8d8255b8ac9bc6ca282a9853748a36",
                 (21, 23), (26, 27), (200, 204), (507, 509), (540, 562), (606, 609), (636, 638))
    uhm = "formal/uhm/verification/operational-reconstruction/"
    driver = take(uhm + "ActicaBranchDriver.lean",
                  "dd68cd934e9393d8a5f12a85efebaaa23313fbf7a4f214a9d44689348928c342",
                  (9, 15), (23, 25), (46, 55))
    signal = take(uhm + "network/checks/BranchInterface.lean",
                  "7e07928aecdbd2bf75611fb7bc489d1b158d5a2bf9d5f7ae1ce60574b284dc1a", (12, 18))
    category = take("formal/msfs/proofs/BoundedStageSites.lean",
                    "7fe45f3fc3d7ebb454bedd6f84275a7b9a77803b9a4a6b396e79bdcc6cf1154a",
                    (9, 11), (17, 25))
    site = take("formal/msfs/proofs/CommonFactorNerve.lean",
                "85a8307e73a525f3124d1e79e177f341709d1fabfcf9895656c02f5469b30778",
                (12, 22), (131, 157))
    goal_file = "tests/GSTPort.lean"
    digest = "9613b5aa49b930bb9ad04a23b2c606eed127688416a1d70c82c076c1ba76f464"
    model = take(goal_file, digest, (9, 16), (38, 40), (49, 64))
    header = take(goal_file, digest, (153, 153)).strip()
    bridge = (HERE / "Bridge.lean.in").read_text(encoding="utf-8")
    return f"""
{system}
end MathFoundations.Autogeny.ActionObservation
{probe}
end Branch
end Diakrisis.ActicaSymmetry
namespace UHM.BranchDriver
{driver}
end UHM.BranchDriver
namespace UHM.BranchInterface
open Diakrisis.ActicaSymmetry Diakrisis.ActicaSymmetry.Branch
open MathFoundations.Autogeny.ActionObservation UHM.BranchDriver
{signal}
end UHM.BranchInterface
{category}
end MSFS.BoundedStageSites
namespace MSFS.CommonFactorNerve
open MSFS.BoundedStageSites
{site}
end Incidence
end MSFS.CommonFactorNerve
{model}
{once(bridge, "{{classification}}", header)}
"""


def output(data, *command):
    return subprocess.run(command, input=data, stdout=subprocess.PIPE,
                          timeout=30, check=True).stdout


def export(binaries, stem, name, namespace, *, source_dir=HERE.parent / "gst_port"):
    source = (source_dir / (stem + ".vr")).read_bytes()
    request = dict(profile="verum-source-pi-id/1", source=source.decode(), declaration=name)
    report = json.loads(output(json.dumps(request).encode(),
                               binaries / "verum-source-replay", "--worker"))
    binding = report["source"]
    span = binding["span"]
    if (report["status"] != "verified" or report["profile"] != request["profile"]
            or binding["declaration"] != name or binding["sha256"] != sha256(source).hexdigest()
            or not 0 <= span["start"] < span["end"] <= len(source)
            or span["sha256"] != sha256(source[span["start"]:span["end"]]).hexdigest()):
        raise ValueError(f"{name} lacks verified source evidence")
    closed = report["conclusion"]
    for binder in reversed(report["telescope"]):
        closed = {"Pi": [binder["domain"], closed]}
    goal = report["judgment"]
    if closed != goal["statement"] or closed != goal["certificate"]["claimed_type"]:
        raise ValueError(f"{name} closed type mismatch")
    data = json.dumps(goal, separators=(",", ":")).encode()
    checker = binaries / "verum-proof"
    native = json.loads(output(data, checker))
    worker = native.pop("worker")
    if (not worker or not worker["installed"] or native["accepted"] is not True
            or native["outcome"] != "accepted" or native["profile"] != "verum-native/1"
            or dict(native, worker=None) != report["native"]):
        raise ValueError(f"{name} inconsistent native evidence")
    # Each export declares its own intensional Identity. Keep the six
    # declarations disjoint, sharing only the import at the start of the file.
    code = output(data, checker, "export-lean").decode()
    header, body = code.split("\n", 1)
    if header != "import Init":
        raise ValueError(f"{name} unexpected export header")
    term = f"namespace {namespace}\n{body}\nend {namespace}\n"
    return term, (report["elaborator"], native["checker"])


def lean(source):
    process = subprocess.run(["lean", "-j1", "--json", "--stdin"],
                             input=source.encode(), stdout=subprocess.PIPE, timeout=60)
    return process.returncode, [json.loads(line) for line in process.stdout.splitlines()]


def check_positive(source):
    status, messages = lean(source)
    if status or any(m["severity"] != "information" for m in messages):
        raise ValueError(f"Lean failed ({status}): {messages}")
    # Any drift in the axiom lists or absence of the audit is a failure.
    required = {f"{ns}.VerumCertificate.checked": () for _, _, ns in EXPORTS}
    required.update({
        "GSTPort.cycle": (),
        "GSTPort.period": (),
        "GSTPort.reading": ("propext",),
        "GSTPort.selected": ("propext",),
        "GSTPort.delayed": ("propext",),
        "GSTPort.windows_periodic": ("Quot.sound",),
        "GSTPort.classification": ("propext", "Quot.sound"),
    })
    observed = {m["data"] for m in messages}
    for name, axioms in required.items():
        detail = (f"depends on axioms: [{', '.join(axioms)}]" if axioms
                  else "does not depend on any axioms")
        line = f"'{name}' {detail}"
        if line not in observed:
            raise ValueError(f"missing audit {line!r} in {observed}")
        print(line)


def check_negative(source, old, new, location, reason):
    changed = once(source, old, new)
    if changed.count(location) != 1:
        raise ValueError(f"ambiguous negative control location {location!r}")
    line = changed[:changed.index(location)].count("\n") + 1
    status, messages = lean(changed)
    if status != 1 or not any(m["severity"] == "error" and m["pos"]["line"] == line
                              and reason in m["data"] for m in messages):
        raise ValueError(f"expected rejection at {location!r}, got {status}: {messages}")
    print(f"Rejected {old!r} → {new!r} at {location!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("gst", type=Path)
    parser.add_argument("bin_dir", type=Path)
    args = parser.parse_args()
    if output(b"", "lean", "--short-version").strip() != b"4.35.0":
        raise ValueError("use Lean 4.35.0")
    model = declarations(args.gst)
    source = "import Std\nset_option autoImplicit false\nset_option warningAsError true\n"
    versions = set()
    for spec in EXPORTS:
        term, identity = export(args.bin_dir.resolve(), *spec)
        source += term
        versions.add(identity)
    if len(versions) != 1:
        raise ValueError(f"inconsistent Verum tools across declarations: {versions}")
    elaborator, checker = versions.pop()
    print("Elaborator", elaborator, "checker", checker)
    source += model
    print("Lean input SHA-256", sha256(source.encode()).hexdigest())
    check_positive(source)
    check_negative(source, "=> mirror (debit s.right s.left s.store)",
                   "=> debit s.right s.left s.store", "have ret :", "Type mismatch")
    check_negative(source, "if a = b then first xs else some a",
                   "if a = b then first xs else some b", "have small :", "is false")
    check_negative(source, "allFromWindows (windows 1) 0 1 3",
                   "allFromWindows (windows 1) 0 0 3", "allFromWindows (windows 1)", "is false")
    check_negative(source, "Nat.add_mod_right n 2", "Nat.add_mod_right n 3",
                   "Nat.add_mod_right n 3", "type mismatch")
    check_negative(source, "(AllPairs (windows d) ↔ d % 2 = 1)",
                   "(AllPairs (windows d) ↔ d % 2 = 0)", "exact ⟨⟨fun a => (c.1", "d % 2 = 0")


if __name__ == "__main__":
    main()
