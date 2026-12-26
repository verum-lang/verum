"""Run the GSTPort fixtures through a matching pair of binaries and Lean."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess


GOALS = {
    "period": ("period", "pair_delays"),
    "witnesses": ("three_windows", "no_joint"),
    "incidence": ("incidence_factor", "pair_witness"),
    "residues": ("residues", "zero_lag"),
}


def run(data, *command):
    return subprocess.run(command, input=data, stdout=subprocess.PIPE,
                          timeout=30, check=True).stdout


def check(source_worker, checker, stem, name):
    data = Path(__file__).with_name(stem + ".vr").read_bytes()
    finite = stem == "residues"
    profile = "verum-source-finite/1" if finite else "verum-source-pi-id/1"
    request = dict(profile=profile, declaration=name, source=data.decode())
    report = json.loads(run(json.dumps(request).encode(), source_worker, "--worker"))
    binding = report["source"]
    span = binding["span"]
    if (report["profile"] != profile or report["status"] != "verified"
            or binding["declaration"] != name or binding["sha256"] != sha256(data).hexdigest()
            or not 0 <= span["start"] < span["end"] <= len(data)
            or span["sha256"] != sha256(data[span["start"]:span["end"]]).hexdigest()):
        raise ValueError(f"{name} lacks verified source evidence")

    judgment = report["judgment"]
    if judgment["statement"] != judgment["certificate"]["claimed_type"]:
        raise ValueError(f"{name} type mismatch")
    if finite:
        if report["implementation"]["input_cases"] != 4:
            raise ValueError(f"{name} must cover four inputs")
    else:
        closed = report["conclusion"]
        for binder in reversed(report["telescope"]):
            closed = {"Pi": [binder["domain"], closed]}
        if closed != judgment["statement"]:
            raise ValueError(f"{name} closed type mismatch")

    payload = json.dumps(judgment, separators=(",", ":")).encode()
    native = json.loads(run(payload, checker))
    worker = native.pop("worker")
    if (not worker or not worker["installed"] or native["profile"] != "verum-native/1"
            or native["accepted"] is not True or native["outcome"] != "accepted"
            or dict(native, worker=None) != report["native"]):
        raise ValueError(f"{name} native checker or verdict mismatch")
    print(name, native["checker"], "finite, 4 inputs" if finite else "Pi/Id")
    if not finite:
        code = run(payload, checker, "export-lean")
        result = run(code, "lean", "-j1", "--stdin").decode().strip()
        if result != "'VerumCertificate.checked' does not depend on any axioms":
            raise ValueError(f"{name} Lean audit failed: {result}")
        print(result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bin_dir", type=Path)
    binaries = parser.parse_args().bin_dir.resolve()
    for stem, names in GOALS.items():
        for name in names:
            check(binaries / "verum-source-replay", binaries / "verum-proof", stem, name)
