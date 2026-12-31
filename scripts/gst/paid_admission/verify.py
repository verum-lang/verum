"""Sequential functional comparison with the three independently pinned clients."""
import json
import re
from pathlib import Path
import subprocess
import sys

if len(sys.argv) != 6:
    raise SystemExit("verify.py VECTORS ADMISSION DOMAIN PROVENANCE ATTEMPTS")
root, admission, domain, provenance, attempts = map(Path, sys.argv[1:])
names = ("request", "D", "P", "RULES", "REGISTRY", "ATTEMPTS")
cases = json.loads((root / "expected.json").read_bytes())
if len(cases) != 24:
    raise ValueError("incomplete cross-check")
total = 0
for label, check in cases.items():
    if not re.fullmatch(r"[A-Za-z0-9-]+", label):
        raise ValueError("invalid case name")
    folder = root / label
    args = [(folder / (name + ".json"), (folder / (name + ".pin")).read_text().strip()) for name in names]
    _, d, p, rules, _, a = args
    for argv, data, need in zip(
        ((domain, "--freeze", *d), (provenance, "--replay", *p, rules[1]), (attempts, "--freeze", *a)),
        (b"", rules[0].read_bytes(), b""), check["independent"], strict=True,
    ):
        result = subprocess.run(argv, input=data, capture_output=True, timeout=15, check=False)
        row = json.loads(result.stdout)
        match = need in ("matched", "frozen")
        if (result.stderr or result.returncode != int(not match) or row.get("outcome") != (need if match else "unknown")
                or (not match and row.get("reason") != need)):
            raise ValueError((label, argv[0], need, row))
        total += 1
    expected = check["freeze"]
    result = subprocess.run([admission, "--freeze", *[a for pair in args for a in pair]],
                            input=b"", capture_output=True, timeout=15, check=False)
    if result.stderr or result.returncode != expected["rc"] or json.loads(result.stdout) != expected["expected"]:
        raise ValueError((label, result.returncode, result.stdout, expected))
    total += 1
print(json.dumps({"cases": len(cases), "calls": total}))
