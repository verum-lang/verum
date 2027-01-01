"""Exercise accept.py with disposable fixture snapshots from fact_masks.py --save."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from subprocess import PIPE, Popen, run
import sys
from tempfile import TemporaryDirectory


def check(ok, why):
    if not ok:
        raise ValueError(why)


parser = argparse.ArgumentParser()
parser.add_argument("support")
parser.add_argument("joint")
parser.add_argument("cases", type=Path)
args = parser.parse_args()
accept = Path(__file__).with_name("accept.py")
calls = []


def case(name, directory, raw=None, *, pin=None, failure=None, site=None):
    # Only fixture generation may get its expected pin from the same folder.
    # Real acceptance requires a separate externally registered digest.
    digest = pin or (directory/"approval.sha256").read_text("ascii").strip()
    command = [sys.executable, "-IB", accept, args.support, args.joint, directory, digest]
    if raw is None:
        # Keep the write end open. Reading stdin on this refusal would hang.
        with Popen(command, stdin=PIPE, stdout=PIPE, stderr=PIPE) as p:
            try:
                p.wait(timeout=15)
            finally:
                if p.poll() is None:
                    p.kill()
            out, err = p.communicate()
    else:
        p = run(command, input=raw, capture_output=True, timeout=30)
        out, err = p.stdout, p.stderr
    check(not err and p.returncode == int(failure is not None), (name, out, err))
    got = json.loads(out)
    check(got["profile"] == "verum-ascii-support-with-facts/1", (name,got))
    if failure:
        check((got["stage"],got["reason"]) == failure and got["outcome"] == "unknown", (name,got))
        check(got.get("site") == site, (name,got))
        check(set(got) <= {"profile","outcome","stage","reason","site","client_stage"}, (name,got))
    else:
        check(got["outcome"] == "checked_support_facts" and got["approval_sha256"] == digest
              and got["evidence_sha256"] == sha256(raw).hexdigest()
              and got["contacts"] == [2,6] and got["pivot_mentions"] == [1,1]
              and got["embedding"] == [0,1,4] and got["slots"] == [2]
              and got["pivot"] == {"slot":0,"positions":[2,4],"mask_ranks":[1,3],
                                   "spans":[[9,12],[17,20]]}, (name,got))
    calls.append([name,p.returncode,got.get("reason",got["outcome"])])
    return got


base, fresh, omitted = [args.cases/key for key in ("baseline","new-plan","omitted-tags")]
a, b, c = [(d/"evidence.jsonl").read_bytes() for d in (base,fresh,omitted)]
x, y = case("two",base,a), case("same-facts",fresh,b)
check(x["root"] == y["root"] and x["anchor_pin"] != y["anchor_pin"], "different registrations")
case("deleted-tags",omitted,c, failure=("facts","mask_mismatch"), site={"side":0,"position":1})
first, last = a.splitlines(keepends=True)
case("foreign-support",base,first+b.splitlines(keepends=True)[1], failure=("evidence","anchor_mismatch"))
case("incomplete",base,first, failure=("evidence","incomplete"))
case("third",base,a+last, failure=("evidence","extra_packet"))
case("extra-field",base,b'{"closed":true,'+a[1:], failure=("evidence","duplicate_field"))
case("limit",base,b"x"*(2**20+1), failure=("evidence","resource_exhausted"))
case("stale-support",base,first+last.replace(x["support_pin"].encode(), y["support_pin"].encode()),
     failure=("support","approval_mismatch"))
case("stale-facts",base,first.replace(x["facts_pin"].encode(), y["facts_pin"].encode())+last,
     failure=("facts","input_mismatch"))

case("wrong-manifest",base,pin="0"*64, failure=("registration","approval_mismatch"))
with TemporaryDirectory() as tmp:
    d = Path(tmp)
    for path in base.glob("*.json"):
        (d/path.name).write_bytes(path.read_bytes())
    old = json.loads((base/"approval.json").read_bytes())
    for key, stage, reason in [
        ("support_sha256","identity","binary_mismatch"), ("joint_sha256","identity","binary_mismatch"),
        ("support_checker","identity","checker_mismatch"), ("joint_checker","identity","checker_mismatch"),
        ("RPIN","freeze_support","approval_mismatch"), ("LPIN","freeze_support","approval_mismatch"),
        ("PPIN","freeze_facts","approval_mismatch"), ("SPIN","freeze_facts","approval_mismatch"),
        ("HPIN","freeze_facts","approval_mismatch"), ("DPIN","freeze_facts","approval_mismatch"),
        ("APIN","freeze_facts","receipt_mismatch"), ("FPIN","freeze_facts","receipt_mismatch"),
        ("BPIN","freeze_support","receipt_mismatch"), ("closed","registration","incomplete")]:
        raw = json.dumps(dict(old, **{key:False if key=="closed" else "0"*64})).encode()
        (d/"approval.json").write_bytes(raw)
        case("early-"+key,d,pin=sha256(raw).hexdigest(),failure=(stage,reason))
print(json.dumps(dict(count=len(calls), calls=calls), sort_keys=True, separators=(",",":")))
