"""Small independent fixtures for accept_joint.py. Only the test needs a hash helper."""
from argparse import ArgumentParser
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import re
from subprocess import run, Popen, PIPE
import sys
from tempfile import TemporaryDirectory


def check(ok, where):
    if not ok:
        raise ValueError(where)


def wire(x):
    return (json.dumps(x,sort_keys=True,separators=(",",":"))+"\n").encode()


def text(x):
    return len(x).to_bytes(8,"little")+x.encode("ascii")


p = ArgumentParser()
for name in ("support","joint","helper","baseline"):
    p.add_argument(name,type=Path)
p.add_argument("baseline_sha256")
p.add_argument("helper_sha256")
p.add_argument("--save",type=Path)
a = p.parse_args()
raw = (a.baseline/"approval.json").read_bytes()
check(sha256(raw).hexdigest()==a.baseline_sha256, "baseline")
check(sha256(a.helper.read_bytes()).hexdigest()==a.helper_sha256, "helper")
base = json.loads(raw)
files = {key:(a.baseline/(key+".json")).read_bytes() for key in
         ("registry","lessons","plan","scope","anchor","sources")}
pair = (a.baseline/"evidence.jsonl").read_bytes()
original, support = pair.splitlines(keepends=True)
profile = "verum-ascii-embedding-joint-rows/1"
recorder = []


def digest(raw, domain=None):
    command = [a.helper,"hash"] if domain is None else [a.helper,"derive",domain]
    r = run(command,input=raw,capture_output=True,check=True,timeout=10)
    h = r.stdout.decode("ascii").strip()
    check(not r.stderr and re.fullmatch("[a-f0-9]{64}",h), "hash")
    return h


def fixture(d, kind):
    d.mkdir()
    src = json.loads(files["sources"])
    f = json.loads(original)
    check(src["sources"]==[["short","A tags box.",True],["long","B tags red red lid.",True]], "fixture")
    rows = [[0,0,0,10,[0,1]]]
    if kind=="baseline":
        rows.append([1,0,0,18,[2,3,6,7]])
    elif kind=="double":
        # Same letters and order twice, separated by 20 physical bytes.
        src["sources"][1][1] = "B tags red red lid. B tags red red lid."
        first = f["contacts"]
        second = [[*r[:4],1,r[5]+20,r[6]+20] for r in first[2:]]
        f["contacts"] = (first[:3]+second[:1]+first[3:5]+second[1:3]+first[5:7]+second[3:5]
                         +first[7:]+second[5:])
        rows += [[1,0,0,18,[2,4,9,12]], [1,1,20,38,[3,6,11,13]]]
    else:
        src["sources"][1][1] = "B tags red red. B lifts lid."
        f["contacts"][-1][4:] = [1,24,27]
    dp = digest(wire(src))
    fp = digest(bytes.fromhex(base["APIN"])+b"".join(text(owner)+text(value)
                for owner,value,_ in src["sources"]), "verum-ascii-embedding-fact-masks/1")
    jp = digest(bytes.fromhex(fp), profile)
    approved = wire(dict(base, DPIN=dp, FPIN=fp))
    f.update(sources_blake3=dp,approval=fp)
    both = wire(f)+support
    if kind=="baseline":
        check(approved == raw and pair == both, "original bytes")
    proof = dict(profile=profile, checker=base["joint_checker"], closed=True, approval=jp,
                 id=f["id"], facts=f, rows=rows)
    for k,data in dict(files,sources=wire(src),approval=approved).items():
        (d/(k+".json")).write_bytes(data)
    pin = sha256(approved).hexdigest()
    (d/"evidence.jsonl").write_bytes(both)
    (d/"joint.json").write_bytes(wire(proof))
    (d/"test-pins.json").write_bytes(wire(dict(approval_sha256=pin,joint_pin=jp)))
    return [sys.executable,"-IB",Path(__file__).with_name("accept_joint.py"),
            a.support,a.joint,d,pin,jp,d/"evidence.jsonl"], proof


def case(name, cmd, proof, *, error=None, site=None, covered=(1,1)):
    if proof is None:  # keep stdin open; registration or pair must fail first
        with Popen(cmd,stdin=PIPE,stdout=PIPE,stderr=PIPE) as proc:
            try:
                proc.wait(timeout=20)
            finally:
                if proc.poll() is None:
                    proc.kill()
            out,err = proc.communicate()
    else:
        packet = proof if isinstance(proof,bytes) else wire(proof)
        proc = run(cmd,input=packet,capture_output=True,timeout=30)
        out,err = proc.stdout,proc.stderr
    check(not err,(name,err))
    result = json.loads(out)
    rc = 1 if error else 3 if 0 in covered else 0
    check(rc == proc.returncode and result["profile"]=="verum-ascii-support-with-joint/1", (name,result))
    if error:
        check((result["outcome"],result["stage"],result["reason"])==("unknown",*error)
              and result.get("site")==site and not result.keys() & {"coverage","contacts","pivot","support_pin"},
              (name,result))
    else:
        expected = [{"kind":"covered","rows":n} if n else {"kind":"split"} for n in covered]
        check(result["coverage"]==expected and result["outcome"]==("split" if rc else "checked_support_joint")
              and result["joint_pin"]==cmd[-2] and result["approval_sha256"]==cmd[-3]
              and result["evidence_sha256"]==sha256(cmd[-1].read_bytes()).hexdigest()
              and result["joint_evidence_sha256"]==sha256(packet).hexdigest()
              and result["contacts"]==[2, 12 if covered[1]==2 else 6], (name,result))
    recorder.append([name,rc,result.get("reason",result["outcome"])])


with TemporaryDirectory() as tmp:
    d = a.save or Path(tmp)
    if a.save:
        d.mkdir()
    # Generate all three registrations before any client call.
    b, two, split = [fixture(d/name,name) for name in ("baseline","double","split")]
    case("baseline",*b)
    cmd, proof = two
    case("two-identical-rows",cmd,proof,covered=(1,2))
    case("split",*split,covered=(1,0))
    case("missing-second",cmd,dict(proof,rows=proof["rows"][:-1]),
         error=("joint","missing_row"),site={"side":1,"row":1})
    changed = deepcopy(proof)
    changed["rows"][2][-1] = proof["rows"][1][-1]
    case("reuse-first",cmd,changed,error=("joint","row_address"),site={"index":2,"rank":0})
    case("duplicate-row",cmd,dict(proof,rows=proof["rows"]+[proof["rows"][-1]]),
         error=("joint","row_order"),site={"index":3})
    case("foreign-facts",cmd,dict(proof,facts=b[1]["facts"]),error=("joint","facts_mismatch"))
    case("open",cmd,dict(proof,closed=False),error=("joint","incomplete"))
    case("cut",cmd,wire(proof)[:-3],error=("joint","incomplete"))
    case("old-jpin",[*cmd[:-2],b[0][-2],cmd[-1]],None,error=("freeze_joint","receipt_mismatch"))
    short = Path(tmp)/"cut-pair.jsonl"
    short.write_bytes(original)
    case("cut-pair",[*b[0][:-1],short],None,error=("pair","incomplete"))
print(wire(dict(count=len(recorder),calls=recorder)).decode(),end="")
