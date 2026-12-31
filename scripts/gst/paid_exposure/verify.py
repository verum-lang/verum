"""Run the separately pinned client against the independent capture."""
import hashlib
import re
import json
from pathlib import Path
import subprocess
import sys

if len(sys.argv)!=3:
    raise SystemExit("python3 -IB verify.py NEW_OUTPUT /path/to/paid-exposure")
folder, cmd = map(Path, sys.argv[1:])
def data(label, name):
    return (folder / label / name).read_bytes()
def digest(label, name):
    return hashlib.sha256(data(label, name)).hexdigest()
for label in ("two","one","two-open","one-open"):
    if digest(label,"P.json")!="60e61a6a35d01ca309467bba71f78da833de819b6d3fe64232b3d7b2f82cc97f":
        raise ValueError((label,"P changed"))
    if digest(label,"E.json")!="f60cb41d0ac127a869f6324a58b06e6d61250b252aae38063ad33e8bde907b38":
        raise ValueError((label,"E changed"))
a,b = (json.loads(data(k,"J.json")) for k in ("two","one"))
if [k for k in a if a[k]!=b[k]]!=["closed_pin","events"] or a["events"][:10]!=b["events"][:10]:
    raise ValueError("the independent records differ outside the log")
manifest = json.loads((folder/"expected.json").read_bytes())
if len(manifest) != 21 or not {"two", "one", "two-open", "one-open"} <= manifest.keys():
    raise ValueError("incomplete controls")
for case, tests in manifest.items():
    if not re.fullmatch("[A-Za-z0-9-]+", case):
        raise ValueError("invalid case name")
    p=folder/case
    args=["redelivery",p/"PLAN.json",(p/"ROOT").read_text().strip(),p/"P.json",(p/"PPIN").read_text().strip()]
    for stage in ("freeze","replay"):
        saved=tests[stage]
        extra=[p/"J.json",(p/"JPIN").read_text().strip()] if stage=="replay" else []
        request=data(case,"E.json") if stage=="replay" else b""
        proc=subprocess.run([cmd,"--"+stage,*args,*extra],input=request,capture_output=True,timeout=15,check=False)
        if (proc.stderr or proc.returncode != saved["rc"]
                or json.dumps(json.loads(proc.stdout), sort_keys=True) != json.dumps(saved["expected"], sort_keys=True)):
            raise ValueError((case,stage,proc.returncode,proc.stdout,proc.stderr,saved))
print(json.dumps({"cases":len(manifest),"calls":2*len(manifest)}))
