"""Check the complete responses of the externally pinned pre-ACK admission client."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess


def unique(items):
    obj = dict(items)
    if len(obj) != len(items):
        raise ValueError("duplicate field")
    return obj


def decode(raw):
    return json.loads(raw, object_pairs_hook=unique)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)


def check(name, actual, expected):
    if canonical(actual) != canonical(expected):
        raise ValueError(f"{name} mismatch\n{actual!r}\nexpected {expected!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    parser.add_argument("vectors", type=Path)
    parser.add_argument("--sha256", required=True)
    parser.add_argument("--checker", required=True)
    opts = parser.parse_args()
    client = opts.client.resolve(strict=True)
    check("client", hashlib.sha256(client.read_bytes()).hexdigest(), opts.sha256)

    def invoke(*argv, data=b""):
        proc = subprocess.run(
            [client, *argv], input=data, capture_output=True, timeout=10, check=False
        )
        if proc.stderr:
            raise ValueError(proc.stderr[:512])
        return {"rc": proc.returncode, "expected": decode(proc.stdout)}

    identity = {"profile": "verum-paid-admission/1", "checker": opts.checker}
    check("identity", invoke("--identity"), {"rc": 0, "expected": identity})
    cases = decode((opts.vectors / "expected.json").read_bytes())
    check("case list", sorted(cases), sorted(p.name for p in opts.vectors.iterdir() if p.is_dir()))
    required = {"exact", "optional", "moved-d-and-p", "replayed-admission", "changed-raw"}
    if not required.issubset(cases):
        raise ValueError("incomplete control corpus")
    results = {}
    for name, case in sorted(cases.items()):
        if not re.fullmatch(r"[A-Za-z0-9-]+", name):
            raise ValueError("invalid case name")
        path = opts.vectors / name
        check(name, decode((path / "expected.json").read_bytes()), case)
        argv = []
        for source in ("request", "D", "P", "RULES", "REGISTRY", "ATTEMPTS"):
            argv.extend([path / (source + ".json"), (path / (source + ".pin")).read_text().strip()])
        actual = {"freeze": invoke("--freeze", *argv)}
        check(name + "/freeze", actual["freeze"], case["freeze"])
        if actual["freeze"]["rc"] == 0:
            actual["slot"] = invoke(
                "--slot", *argv, (path / "ADMISSION").read_text().strip(),
                (path / "OBSERVED").read_text().strip(), data=(path / "RAW").read_bytes()
            )
        check(name, actual, case)
        results[name] = {mode: {"rc": entry["rc"], "response": entry["expected"]}
                         for mode, entry in actual.items()}
    first, second = (results[k]["slot"]["response"] for k in ("exact", "optional"))
    check("observation", first["observed_sha256"], second["observed_sha256"])
    check("attempts", first["attempts_blake3"], second["attempts_blake3"])
    check("applicability", [r["applicability"] for r in (first, second)],
          ["outside_frame", "inside_frame"])
    if first["admission_blake3"] == second["admission_blake3"]:
        raise ValueError("tail absent from admission")
    print(canonical({"identity": identity, "sha256": opts.sha256, "results": results}))


if __name__ == "__main__":
    main()
