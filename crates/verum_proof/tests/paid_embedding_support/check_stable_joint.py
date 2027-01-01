"""Independent fixed addresses on the retained-variable registration from review_stable.py."""
import argparse
from copy import deepcopy
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import re
from subprocess import PIPE, Popen, run
import sys
from tempfile import TemporaryDirectory


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def wire(x):
    return (json.dumps(x,sort_keys=True,separators=(",",":"))+"\n").encode("ascii")


def text(x):
    return len(x).to_bytes(8,"little")+x.encode("ascii")


parser = argparse.ArgumentParser()
for name in ("stable","joint","helper","vectors"):
    parser.add_argument(name,type=Path)
parser.add_argument("--save",type=Path)
parser.add_argument("--pins",nargs=3,metavar=("STABLE_SHA256","JOINT_SHA256","HELPER_SHA256"))
parser.add_argument("--joint-source", type=Path, help="approved verum_proof source tree for joint checker v2")
parser.add_argument("--stable-checker", help="independently approved shared stable checker")
args = parser.parse_args()
binaries = [sha256(x.read_bytes()).hexdigest() for x in (args.stable,args.joint,args.helper)]
if args.pins:
    require(binaries==args.pins,"binary pins")
profile = "verum-ascii-embedding-stable-joint/1"
facts = "verum-ascii-embedding-fact-masks/1"
joint = "verum-ascii-embedding-joint-rows/1"
sc = "31644bd8093c06983cd0d637be9c8a2773440884c6441c848f1d5d69e21a16fe"
jc = "0fdffab99d58fb193cdb816f285baf27adb2d8a939b27151fa983de98ec17138"
if args.stable_checker is not None:
    require(args.pins and re.fullmatch("[0-9a-f]{64}",args.stable_checker),
            "--stable-checker requires --pins and lowercase hex")
    sc = args.stable_checker
consumer = Path(__file__).resolve().with_name("accept_stable_joint.py")
calls = []


@lru_cache(maxsize=128)
def digest(data,context=None):
    command = [args.helper,"derive",context] if context else [args.helper,"hash"]
    proc = run(command,input=data,capture_output=True,check=True,timeout=10)
    out = proc.stdout.strip().decode("ascii")
    require(not proc.stderr and re.fullmatch("[0-9a-f]{64}",out),"BLAKE3")
    return out


if args.joint_source:
    # The pinned anchor checker input is unchanged. Recompute the new joint
    # identity from this separately approved source snapshot before any
    # client call, including --identity.
    require(args.pins is not None, "--joint-source requires --pins")
    previous = jc
    anchor_checker = "0f0e869408d083095eda2951aec0748ded4e2055cecca19afd80cc681595e2f1"
    parts = [joint.encode("ascii"), facts.encode("ascii"), anchor_checker.encode("ascii")]
    for filename in ("examples/paid-embedding-joint.rs", "examples/embedding_joint/mod.rs",
                     "src/paid_domain.rs", "src/paid_embedding_facts.rs", "src/paid_embedding_joint.rs"):
        parts.append((args.joint_source / filename).read_bytes())
    jc = digest(b"".join(len(x).to_bytes(8,"little")+x for x in parts),
                "Verum ASCII embedding joint checker v2")
    require(jc != previous, "joint checker was not revised")


def all_positions(directory,pins,packet,anchor):
    # Selecting Who on both axes changes neither the matrix nor the complete
    # path. Rebuild the independent scope, projection, ranks and file pins.
    def u(n):
        return n.to_bytes(8,"little")

    def seq(xs,pack=u):
        return u(len(xs))+b"".join(map(pack,xs))

    def atom(x):
        return b"\0"+text(x) if type(x) is str else b"\1"+u(x)

    s = json.loads((directory/"scope.json").read_bytes())
    for mask,counts in zip(s["masks"],s["counts"]):
        mask.insert(0,0)
        counts[0][2]=1
    s["projected"].insert(0,0)
    (directory/"scope.json").write_bytes(wire(s))
    pins["SPIN"] = digest(wire(s))
    ext = anchor["extension"]
    xp = digest(u(7)+bytes.fromhex(pins["PPIN"]+pins["SPIN"]+ext["root"])+u(10)
                +b"".join(seq(x) for x in (*s["masks"],s["embedding"],s["projected"]))
                +seq(s["pattern"],atom)+seq(s["expanded"],atom),s["profile"])
    a = json.loads((directory/"anchor.json").read_bytes())
    a["extension_pin"] = ext["approval"] = xp
    (directory/"anchor.json").write_bytes(wire(a))
    anchor["anchor_blake3"] = pins["HPIN"] = digest(wire(a))
    anchor["approval"] = ap = digest(bytes.fromhex(xp)+seq([1,2])+u(1),a["profile"])
    anchor["bindings"] = [[1,1,1,1,4,8,4,8],[2,4,2,4,9,12,17,20]]
    sp = json.loads(packet)
    sp["goal_pin"] = pins["G"] = digest(b"\1"+bytes.fromhex(pins["R"]+ap),sp["profile"])
    sp["approval"] = pins["WPIN"] = digest(b"\2"+bytes.fromhex(sc+pins["RPIN"]+pins["LPIN"]
                                                              +pins["HPIN"]+pins["G"]),sp["profile"])
    return wire(dict(sp,anchor=anchor)),ap


def fixture(directory,name):
    directory.mkdir()
    source = args.vectors/(name if name in ("one","both") else "wide")
    pins = json.loads((source/"pins.json").read_bytes())
    for key,tag in zip(("registry","lessons","plan","scope","anchor"),("RPIN","LPIN","PPIN","SPIN","HPIN")):
        raw = (source/(key+".json")).read_bytes()
        require(digest(raw)==pins[tag],tag)
        (directory/(key+".json")).write_bytes(raw)
    packet = (source/"packet.json").read_bytes()
    anchor = json.loads(packet)["anchor"]
    ap = anchor["approval"]
    require(digest(b"\1"+bytes.fromhex(pins["R"]+ap),"verum-ascii-embedding-support/2")==pins["G"],"G")
    left,right = "A tags box.", "B tags RED red lid."
    # Every equal question/fact pair in position-major order. The two red
    # tokens still require different physical mentions in the selected row.
    c = [[0,1,4,8,0,2,6],[0,2,9,12,0,7,10],
         [1,1,4,8,0,2,6],[1,2,9,12,0,7,10],[1,2,9,12,0,11,14],
         [1,3,13,16,0,7,10],[1,3,13,16,0,11,14],[1,4,17,20,0,15,18]]
    rows = [[0,0,0,10,[0,1]],[1,0,0,18,[2,3,6,7]]]
    if name=="all":
        packet,ap = all_positions(directory,pins,packet,anchor)
        left,right = "A tags box Who.", "B tags RED red lid Who."
        c = [[0,0,0,3,0,11,14],*c[:2],[1,0,0,3,0,19,22],*c[2:]]
        rows = [[0,0,0,14,[0,1,2]],[1,0,0,22,[3,4,5,8,9]]]
    elif name=="other-row":
        right += " C tags."
        c.insert(3,[1,1,4,8,1,22,26])
        rows[1][-1] = [2,4,7,8]
    elif name=="empty":
        right = " \t"
    elif name=="double":
        right += " B tags RED red lid."
        extra = [[*r[:4],1,r[5]+20,r[6]+20] for r in c[2:]]
        c = c[:3]+extra[:1]+c[3:5]+extra[1:3]+c[5:7]+extra[3:5]+c[7:]+extra[5:]
        rows[1:] = [[1,0,0,18,[2,4,9,12]],[1,1,20,38,[3,6,11,13]]]
    elif name=="outside":
        right += " C lifts lid!"
        c.append([1,4,17,20,1,28,31])
    elif name=="split":
        right = "B tags RED red. B lifts lid."
        c[-1][4:] = [1,24,27]
        rows.pop()
    elif name=="left":
        left="A sees box."
    elif name=="right":
        right="B sees RED red lid."
    elif name=="one":
        right="B tags red lid."
        c=c[:4]+[[1,3,13,16,0,11,14]]
        rows[1]=[1,0,0,14,[2,3,4]]
    sources = [["short",left,True],["long",right,True]]
    src = wire(dict(profile=facts,checker=jc,id=7,closed=True,anchor_blake3=pins["HPIN"],
                    anchor_pin=ap,sources=sources))
    (directory/"sources.json").write_bytes(src)
    dp = digest(src)
    fp = digest(bytes.fromhex(ap)+b"".join(text(k)+text(v) for k,v,_ in sources),facts)
    jp = digest(bytes.fromhex(fp),joint)
    prior = dict(pins,profile=profile,closed=True,APIN=ap,DPIN=dp,FPIN=fp,JPIN=jp,
                 stable_checker=sc,joint_checker=jc,stable_sha256=binaries[0],joint_sha256=binaries[1])
    contacts = dict(profile=facts,checker=jc,id=7,closed=True,approval=fp,sources_blake3=dp,
                    anchor=anchor,contacts=c)
    proof = dict(profile=joint,checker=jc,id=7,closed=True,approval=jp,facts=contacts,rows=rows)
    raw = wire(prior)
    (directory/"approval.json").write_bytes(raw)
    expected = sha256(raw).hexdigest()
    header = wire(dict(profile=profile,approval_sha256=expected))
    (directory/"evidence.jsonl").write_bytes(header+packet+wire(proof))
    (directory/"test-pins.json").write_bytes(wire(dict(RPIN=pins["RPIN"],R=pins["R"],
        approval_sha256=expected,typed_pin=digest(bytes.fromhex(pins["G"]+jp),profile))))
    return [directory,pins["RPIN"],pins["R"],expected], header, packet, proof


def case(name, data, *, mode="--replay", status="checked_stable_joint", failure=None,
         site=None, proof=None, raw=None, hold=False, counts=(1,1), mentions=(1,1),
         contacts=(2,6), ranks=(1,3)):
    argv,header,stable,j = data
    command=[sys.executable,"-IB",consumer,mode,args.stable,args.joint,*argv]
    if hold:
        with Popen(command,stdin=PIPE,stdout=PIPE,stderr=PIPE) as proc:
            try:
                proc.wait(timeout=45)
            finally:
                if proc.poll() is None:
                    proc.kill()
            out,err=proc.communicate()
    else:
        if raw is None:
            raw = header+stable+wire(j if proof is None else proof)
        proc = run(command,input=raw,capture_output=True,timeout=60)
        out,err=proc.stdout,proc.stderr
    require(not err,(name,err))
    got=json.loads(out)
    status="unknown" if failure else status
    code={"frozen":0,"checked_stable_joint":0,"split":3,"ambiguous_pivot":4,"unknown":1}[status]
    require(proc.returncode==code and got["profile"]==profile and got["outcome"]==status,(name,got))
    if failure:
        require((got["stage"],got["reason"])==failure and got.get("site")==site and
                not got.keys() & {"coverage","contacts","embedding","pivot","joint_pin"},(name,got))
    else:
        require(got["approval_sha256"]==argv[-1] and got["registry_pin"]==argv[-2],(name,got))
        if mode=="--replay":
            expected=[{"kind":"covered","rows":n} if n else {"kind":"split"} for n in counts]
            require(got["coverage"]==expected and got["pivot_mentions"]==list(mentions)
                    and got["evidence_sha256"]==sha256(raw).hexdigest(),(name,got))
            if code==0:
                require(got["slots"]==[1,2] and got["embedding"]==[0,1,4] and got["contacts"]==list(contacts)
                        and got["pivot"]==dict(slot=1,positions=[2,4],mask_ranks=list(ranks),spans=[[9,12],[17,20]]),
                        (name,got))
            else:
                require("pivot" not in got and "embedding" not in got,(name,got))
    calls.append([name,code,got.get("reason",status)])


with TemporaryDirectory() as tmp:
    root=args.save or Path(tmp)
    if args.save:
        root.mkdir()
    # All approvals precede the first consumer request.
    baseline,double,outside,split,left,right,one,both=[fixture(root/k,k) for k in
            ("baseline","double","outside","split","left","right","one","both")]
    full,other,empty=[fixture(root/k,k) for k in ("all","other-row","empty")]
    old,now = [x[-1]["facts"]["anchor"] for x in (baseline,full)]
    require(old["extension"]["root"]==now["extension"]["root"] and
            old["extension"]["extrema"]==now["extension"]["extrema"] and
            old["approval"]!=now["approval"] and baseline[0][2]==full[0][2],"fixture pins")
    if args.joint_source:
        stale = fixture(Path(tmp)/"old-source","baseline")
        directory = stale[0][0]
        path = directory/"sources.json"
        src = wire(dict(json.loads(path.read_bytes()),checker=previous))
        path.write_bytes(src)
        path = directory/"approval.json"
        changed = wire(dict(json.loads(path.read_bytes()),DPIN=digest(src)))
        path.write_bytes(changed)
        stale[0][-1] = sha256(changed).hexdigest()
        case("old-source-header",stale,hold=True,failure=("freeze_joint","checker_mismatch"))
        for layer in ("joint", "facts"):
            bad = deepcopy(baseline[-1])
            block = bad if layer == "joint" else bad["facts"]
            block["checker"] = previous
            case("old-"+layer+"-header",baseline,proof=bad,failure=("joint","checker_mismatch"))
    case("freeze",baseline,mode="--freeze",hold=True,status="frozen")
    case("replay",baseline)
    case("same-two-rows",double,status="ambiguous_pivot",counts=(1,2),mentions=(1,2))
    case("incomplete-row-still-counts",outside,status="ambiguous_pivot",mentions=(1,2))
    case("split",split,status="split",counts=(1,0))
    for side,fixture_data in enumerate((left,right)):
        case("non-contact-"+str(side),fixture_data,failure=("joint","mask_mismatch"),
             site={"side":side,"position":1})
    case("one-red",one,failure=("stable","ambiguous"))
    case("two-possible-supports",both,hold=True,failure=("freeze_stable","ambiguous_support"),
         site={"first":0,"second":1})
    bad=deepcopy(double[-1])
    bad["rows"].pop()
    case("omit-second-row",double,proof=bad,failure=("joint","missing_row"),site={"side":1,"row":1})
    bad=deepcopy(outside[-1])
    bad["facts"]["contacts"].pop()
    case("omit-last-mention",outside,proof=bad,failure=("joint","missing_contact"),site={"contact":8})
    bad=deepcopy(baseline[-1])
    bad["rows"][1][-1][2]=5
    case("reuse-red",baseline,proof=bad,failure=("joint","row_address"),site={"index":1,"rank":2})
    bad=deepcopy(baseline[-1])
    bad["facts"]["anchor"]["bindings"][0][1]=2
    case("different-anchor",baseline,proof=bad,failure=("evidence","anchor_mismatch"))
    case("different-header",baseline,raw=double[1],failure=("evidence","approval_mismatch"))
    case("different-facts",baseline,proof=outside[-1],failure=("joint","input_mismatch"))
    case("truncated",baseline,raw=baseline[1]+baseline[2],failure=("evidence","incomplete"))
    case("limit",baseline,raw=baseline[1]+b"x"*(2**20+1),failure=("evidence","resource_exhausted"))
    case("full-scope",full,contacts=(3,7),ranks=(2,4))
    case("wrong-scope",full,raw=full[1]+baseline[2]+wire(baseline[-1]),
         failure=("stable","approval_mismatch"))
    changed = deepcopy(full[-1])
    changed["facts"]["anchor"]["bindings"]=old["bindings"]
    moved_packet = wire(dict(json.loads(full[2]),anchor=changed["facts"]["anchor"]))
    case("old-ranks-both",full,raw=full[1]+moved_packet+wire(changed),
         failure=("stable","rank_mismatch"),site={"slot":0,"side":0})
    case("repeated-nonpivot",other,contacts=(2,7))
    wrong = deepcopy(other[-1])
    wrong["rows"][1][-1][0]=3
    case("other-row-same-word",other,proof=wrong,failure=("joint","row_address"),site={"index":1,"rank":0})
    swapped = dict(other[-1],rows=other[-1]["rows"][::-1])
    case("row-swap",other,proof=swapped,failure=("joint","row_order"),site={"index":1})
    case("empty-facts",empty,hold=True,failure=("freeze_joint","unsupported"))
    zero="0"*64
    for i in (1,2):
        bad=deepcopy(baseline)
        bad[0][i]=zero
        case("stale-registry-"+str(i),bad,hold=True,failure=("registration","registry_mismatch"))
    directory=Path(tmp)/"changed"
    directory.mkdir()
    for file in baseline[0][0].glob("*.json"):
        (directory/file.name).write_bytes(file.read_bytes())
    old=json.loads((directory/"approval.json").read_bytes())
    for key,stage in [("WPIN","freeze_stable"),("G","freeze_stable"),("JPIN","freeze_joint")]:
        changed=wire(dict(old,**{key:zero}))
        (directory/"approval.json").write_bytes(changed)
        bad=deepcopy(baseline)
        bad[0][0]=directory
        bad[0][-1]=sha256(changed).hexdigest()
        case("foreign-"+key,bad,hold=True,failure=(stage,"receipt_mismatch"))
print(wire(dict(count=len(calls),calls=calls,binary_sha256=binaries,externally_pinned=bool(args.pins))).decode(),end="")
