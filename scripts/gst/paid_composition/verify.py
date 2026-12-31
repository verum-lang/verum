"""Check native response classes, the two-layer controls, and profile bounds."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def need(v, *why):
    if not v:
        raise ValueError(why)


if len(sys.argv) != 4:
    raise SystemExit("python3 -IB verify.py ATTEMPTS EXPOSURE CASES")

attempts, exposure, base = map(Path, sys.argv[1:])
adapter = Path(__file__).with_name("compose.py")
manifest = json.loads((base/"expected.json").read_bytes())
reg = manifest["register"]
calls = []


def check(name, mode, digest, want, evidence=b"", registration=reg):
    args = [sys.executable, "-IB", adapter, mode, attempts, exposure, base/name, registration]
    if mode != "freeze":
        args.append(digest)
    proc = subprocess.run(args, input=evidence, capture_output=True, timeout=100, check=False)
    result = json.loads(proc.stdout)
    expected = want if want in ("frozen", "approved", "matched") else "unknown"
    need(proc.returncode == int(expected == "unknown") and not proc.stderr, name, mode, proc)
    need(result["outcome"] == expected and result.get("reason", expected) == want,
         name, mode, want, result)
    need(result["decision"] is None and result["transfer"] is None and
         result["payment"] == result["execution"] == "not_checked", name, result)
    calls.append(dict(name=name, mode=mode, rc=proc.returncode, receipt=result))
    return result


need(len(manifest["cases"]) == 12, "fixture count")
sample = "identical-replies"
check(sample, "freeze", None, "frozen")
check(sample, "freeze", None, "registration_mismatch", registration="0"*64)
check(sample, "approve", "0"*64, "approval_mismatch")
for name, spec in manifest["cases"].items():
    check(name, "approve", spec["approval"], spec["pre"])
    e = (base/name/"E.json").read_bytes()
    r = check(name, "replay", spec["approval"], spec["result"], e)
    if spec["pre"] != "approved":
        need("receiver_sha256" not in r and "attempts" not in r, name, r)
        continue
    need(r["receiver_sha256"] == hashlib.sha256(e).hexdigest(), name, "receiver")
    for field, expectation in (("attempts",spec["a"]), ("redelivery",spec["x"])):
        component = r[field]
        need(component.get("reason",component["outcome"]) == expectation, name, field, r)
    if spec["a"] in ("raw_mismatch","observation_mismatch","signal_mismatch"):
        need(r["attempts"]["attempt"] == 0 and r["redelivery"]["outcome"] == "matched", name, r)
    if spec["x"] == "wrong_delivery":
        need(r["redelivery"]["event"] == 10, name, r)
    if spec["result"] == "matched":
        need(r["projected"] == 2 and r["redelivery"]["executions"] == 2 and
             r["redelivery"]["deliveries"] == (3 if name == "retry-same-key" else 2), name, r)
        need(r["attempts"]["rows"] == [
            {"key":"west","commit":"store-1","result":"projected"},
            {"key":"east","commit":"store-2","result":"projected"}], name, r)
unchanged = manifest["cases"][sample]["approval"]
check(sample, "replay", unchanged, "receiver_mismatch", (base/"repinned-signal"/"E.json").read_bytes())
check(sample, "replay", unchanged, "receiver_mismatch", (base/sample/"E.json").read_bytes()+b"\n")
print(json.dumps(dict(count=len(calls),calls=calls),ensure_ascii=False,separators=(",",":")))
