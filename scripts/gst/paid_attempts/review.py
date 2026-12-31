"""Check the complete responses of the externally pinned serial attempt client."""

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

    identity = {"profile": "verum-paid-attempts/1", "checker": opts.checker}
    check("identity", invoke("--identity"), {"rc": 0, "expected": identity})
    cases = decode((opts.vectors / "expected.json").read_bytes())
    check("case list", sorted(cases), sorted(p.name for p in opts.vectors.iterdir() if p.is_dir()))
    required = {"equal", "pre-key", "post-key", "duplicate-key", "duplicate-id",
                "no-commit", "open", "read-boundary", "invalid-prior-pin", "invalid-prior-gap"}
    if not required.issubset(cases):
        raise ValueError("incomplete control corpus")
    results = {}
    for name, expected in sorted(cases.items()):
        if not re.fullmatch(r"[a-z0-9-]+", name):
            raise ValueError("invalid case name")
        path = opts.vectors / name
        check(name, decode((path / "expected.json").read_bytes()), expected)
        prior = path / "P.json", (path / "PPIN").read_text().strip()
        freeze = invoke("--freeze", *prior)
        check(name + "/freeze", freeze, expected["freeze"])
        replay = invoke(
            "--replay", *prior, path / "J.json", (path / "JPIN").read_text().strip(),
            data=(path / "E.json").read_bytes(),
        )
        check(name + "/replay", replay, expected["replay"])
        results[name] = {mode: {"rc": entry["rc"], "response": entry["expected"]}
                         for mode, entry in (("freeze", freeze), ("replay", replay))}
    print(canonical({"identity": identity, "sha256": opts.sha256, "results": results}))


if __name__ == "__main__":
    main()
