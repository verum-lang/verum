"""Independent two-phase Sol controls for paid-embedding-joint."""
import argparse
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


def require(ok, detail):
    if not ok:
        raise SystemExit(str(detail))


def wire(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)+"\n").encode()


def u(n):
    return n.to_bytes(8,"little")


def string(x):
    b=x.encode("ascii") if isinstance(x,str) else x
    return u(len(b))+b


def seq(xs, encode=u):
    return u(len(xs))+b"".join(map(encode,xs))


def sha(b):
    return sha256(b).hexdigest()


def unique(pairs):
    require(len(pairs)==len(dict(pairs)), "duplicate JSON field")
    return dict(pairs)


parser=argparse.ArgumentParser(description=__doc__)
for name in ("client","helper","client_sha256","helper_sha256"):
    parser.add_argument(name)
parser.add_argument("--source",type=Path,required=True)
parser.add_argument("--version",default="0.1.0")
parser.add_argument("--goals",type=Path)
parser.add_argument("--approval-sha256")
parser.add_argument("--examples",type=Path,help="new directory for standalone input examples")
args=parser.parse_args()
client,helper=[Path(x).resolve(strict=True) for x in (args.client,args.helper)]
pins=[args.client_sha256,args.helper_sha256]
require(pins==[sha(x.read_bytes()) for x in [client,helper]],"unapproved binary")


def digest(raw,domain=None):
    cmd=[helper,"hash"] if domain is None else [helper,"derive",domain]
    p=subprocess.run(cmd,input=raw,capture_output=True,check=True,timeout=10)
    require(not p.stderr and re.fullmatch(rb"[0-9a-f]{64}\n?",p.stdout),"hash helper")
    return p.stdout.decode("ascii").strip()


# Recompute the nested identities from the frozen issuer source tree.
source_sha256={}
def files(*names):
    out=[]
    for name in names:
        data=(args.source/name).read_bytes()
        require(data,name)
        source_sha256[name]=sha(data)
        out.append(data)
    return out


def pack(*fields):
    return b"".join(map(string,fields))


def layer(name, *fields, prefix=b"", domain=None):
    profile="verum-ascii-embedding-"+name+"/1"
    return dict(profile=profile,checker=digest(prefix+pack(profile,*fields),domain))


suffix=digest(pack("verum-paid-suffix/1",args.version,*files(
    "src/paid_suffix.rs","src/one_loss_source.rs","src/one_loss_utf16.rs",
    "src/one_loss_execution.rs"))+u(1<<20),"Verum checked paid suffix v1")
X=layer("extension",*files("examples/paid-embedding-extension.rs","src/paid_embedding.rs",
    "src/paid_embedding_scope.rs","src/paid_embedding_slots.rs","src/paid_embedding_relation.rs",
    "src/paid_embedding_extension.rs","src/paid_provenance/renaming.rs",
    "examples/credit_wire/mod.rs","examples/graph_replay/wire.rs"),
    prefix=bytes.fromhex(suffix),domain="Verum ASCII embedding extension checker v1")
A=layer("anchor",X["checker"],*files("examples/paid-embedding-anchor.rs",
    "examples/embedding_anchor/mod.rs","src/paid_embedding_anchor.rs"),
    domain="Verum ASCII embedding anchor checker v2")
facts_profile="verum-ascii-embedding-fact-masks/1"
J=layer("joint-rows",facts_profile,A["checker"],*files("examples/paid-embedding-joint.rs",
    "examples/embedding_joint/mod.rs","src/paid_domain.rs","src/paid_embedding_facts.rs",
    "src/paid_embedding_joint.rs"),domain="Verum ASCII embedding joint checker v2")
F=dict(profile=facts_profile,checker=J["checker"])
legacy=dict(J,anchor=dict(A,extension=X),facts=F)
P=dict(legacy,profile="verum-ascii-embedding-joint-pivots/1",joint_profile=J["profile"])
tests=[]
examples={}
names=("plan","scope","anchor","sources")


def add(label, flag, expected, files=None, pin=None, body=None):
    tests.append(dict(name=label,flag=flag,expected=expected,files=files,pin=pin,body=body))


add("identity","--identity",legacy)
add("pivot-identity","--identity-pivots",P)


def pivot_pin(jp,dp,targets):
    return digest(bytes.fromhex(J["checker"]+jp+dp)
                  +b"".join(seq(axis,lambda c:b''.join(map(u,c))) for axis in targets),P["profile"])


def register(kind, short=False):
    budget=5 if short else 6
    axes=[["short","Who Sol?"],["long","Who ships Sol?"]]
    masks=[[1],[1,2]]
    counts=[[["Who",1,0],["Sol",1,1]],[["Who",1,0],["ships",1,1],["Sol",1,1]]]
    image,projected=[0,2],[2]
    pattern,expanded=["Who","Sol"],["Who","ships","Sol"]
    sources=[["short","Mira Sol.",True],["long",{
        "separate":"Kira Sol ships. Sol!", "joined":"Kira Sol ships  Sol!",
        "other-case":"Kira SOL ships. Sol!", "split":"Kira Sol. ships. Sol!",
    }[kind],True]]
    cells=bytes([1,0,0,0,0,1])
    root=digest(b"".join(string(x) for pair in axes for x in pair)+cells,
                "verum-ascii-monotone-embedding/1")
    plan=dict(X,id=7,closed=True,axes=axes,budget=budget)
    pp=digest(wire(plan))
    scope=dict(X,id=7,closed=True,plan_blake3=pp,masks=masks,counts=counts,
               embedding=image,projected=projected,pattern=pattern,expanded=expanded)
    sp=digest(wire(scope))
    atom=lambda value:b"\0"+string(value)
    xp=digest(u(7)+bytes.fromhex(pp+sp+root)+u(budget)
              +b"".join(seq(values) for values in (*masks,image,projected))
              +seq(pattern,atom)+seq(expanded,atom),X["profile"])
    anchor=dict(A,id=7,closed=True,extension_pin=xp,slots=[1],pivot=0)
    hp=digest(wire(anchor))
    ap=digest(bytes.fromhex(xp)+seq([1])+u(0),A["profile"])
    src=dict(F,id=7,closed=True,anchor_blake3=hp,anchor_pin=ap,sources=sources)
    dp=digest(wire(src))
    fp=digest(bytes.fromhex(ap)+b"".join(string(t) for owner,text,_ in sources
              for t in (owner,text)),F["profile"])
    jp=digest(bytes.fromhex(fp),J["profile"])
    # The two target sides are specified before any witness, including
    # every pivot in a row without enough matching contacts.
    row,end={"joined":(0,16),"separate":(1,16),"other-case":(1,16),"split":(2,17)}[kind]
    targets=[[[0,1,4,7,0,5,8]],[[1,2,10,13,0,5,8],[1,2,10,13,row,end,end+3]]]
    vp=pivot_pin(jp,dp,targets)
    registered=dict(zip(names,[plan,scope,anchor,src]))
    doc=dict(P,id=7,files=[pp,sp,hp],root=root,extension_pin=xp,anchor_pin=ap,
             sources_blake3=dp,facts_pin=fp,joint_pin=jp,approval=vp)
    return registered,doc,targets


def witness(kind,reg,doc,targets):
    # The joint layer retains its independent profile and JPIN.
    images=[[0,3,0,3],[4,7,10,13]]
    ex=dict(X,id=7,closed=True,root=doc["root"],approval=doc["extension_pin"],
            extrema=[[images,None],[images,None]])
    an=dict(A,id=7,closed=True,anchor_blake3=doc["files"][2],approval=doc["anchor_pin"],
            extension=ex,bindings=[[1,2,0,1,4,7,10,13]])
    ships=[1,1,4,9,1,10,15] if kind=="split" else [1,1,4,9,0,9,14]
    contacts=[targets[0][0],ships,*targets[1]]
    facts=dict(F,id=7,closed=True,sources_blake3=doc["sources_blake3"],approval=doc["facts_pin"],
               anchor=an,contacts=contacts)
    end=19 if kind=="joined" else 14
    rows=[[0,0,0,8,[0]]]
    if kind!="split":
        rows.append([1,0,0,end,[1,2]])
    pkt=dict(J,id=7,closed=True,approval=doc["joint_pin"],facts=facts,rows=rows)
    sites=[dict(index=0,contact=contacts[0],status="possible",event=[0,8],indices=[0])]
    for i in (2,3):
        item=dict(index=i,contact=contacts[i],status="no_full_row")
        if kind=="joined" or (i==2 and kind!="split"):
            item.update(status="possible",event=[0,end],indices=[1,i])
        sites.append(item)
    covered=dict(kind="covered",rows=1)
    checked=dict(doc,stage="evidence",outcome="checked_pivots",contacts=[1,3],
                 pivot_mentions=[1,2],coverage=[covered,dict(kind="split") if kind=="split" else covered],
                 steps=6,sites=sites,evidence_blake3=digest(wire(pkt)))
    return pkt,checked


for kind in ("separate","joined","other-case","split"):
    reg,doc,targets=register(kind)
    vp=doc["approval"]
    frozen=dict(doc,stage="pivots",outcome="frozen_pivots")
    add(kind+"/freeze","--freeze-pivots",frozen,reg,vp)
    pkt,checked=witness(kind,reg,doc,targets)
    add(kind+"/replay","--replay-pivots",checked,reg,vp,wire(pkt).decode())
    examples[kind]=dict(reg,targets=targets,packet=pkt,checked=checked,frozen=frozen)


def early(label,reg,pin,stage="pivots",reason="approval_mismatch",site=None):
    result=dict(P,stage=stage,outcome="unknown",reason=reason)
    if site is not None:
        result["site"]=site
    add(label,"--replay-pivots",result,reg,pin)


def late(label,reg,doc,packet,reason,site=None):
    body=packet if isinstance(packet,bytes) else wire(packet)
    result=dict(doc,stage="evidence",outcome="unknown",reason=reason,evidence_blake3=digest(body))
    if site is not None:
        result["site"]=site
    add(label,"--replay-pivots",result,reg,doc["approval"],body.decode())


reg,doc,targets=register("separate")
pkt,checked=witness("separate",reg,doc,targets)
jp,vp,dp=doc["joint_pin"],doc["approval"],doc["sources_blake3"]
early("wrong-obligation",reg,jp)
early("omitted-site",reg,pivot_pin(jp,dp,[targets[0],targets[1][:1]]))
early("repeated-site",reg,pivot_pin(jp,dp,[targets[0],targets[1][:1]*2]))
early("swapped-sites",reg,pivot_pin(jp,dp,[targets[0],targets[1][::-1]]))
early("same-bytes-different-row",register("joined")[0],vp)
early("same-address-different-source",register("other-case")[0],vp)
less=deepcopy(reg)
less["scope"]["counts"][1].pop()
early("missing-inventory",less,vp,"scope","inventory_mismatch",{"side":1})
early("open-scope",dict(reg,scope=dict(reg["scope"],closed=False)),vp,"scope","incomplete")
open_source=deepcopy(reg)
open_source["sources"]["sources"][1][2]=False
early("open-source",open_source,vp,"sources","open_source",{"side":1})
late("open-proof",reg,doc,dict(pkt,closed=False),"incomplete")
late("truncated",reg,doc,wire(pkt)[:-5],"malformed")
late("missing-row",reg,doc,dict(pkt,rows=pkt["rows"][:1]),"missing_row",{"side":1,"row":0})
late("missing-contact",reg,doc,dict(pkt,facts=dict(pkt["facts"],contacts=pkt["facts"]["contacts"][:-1])),
     "missing_contact",{"contact":3})
bad=deepcopy(pkt)
bad["rows"][1][-1]=[1,3]
late("wrong-occurrence",reg,doc,bad,"row_address",{"index":1,"rank":1})
bad=deepcopy(pkt)
bad["facts"]["contacts"][3][5:]=[5,8]
late("same-spelling",reg,doc,bad,"contact_mismatch",{"contact":3})
bad=deepcopy(pkt)
bad["facts"]["anchor"]["bindings"][0][1]=1
late("wrong-pivot",reg,doc,bad,"position_mismatch",{"slot":0,"side":1})
bad=deepcopy(pkt)
bad["facts"]["anchor"]["extension"]["extrema"][1]=[[],None]
late("missing-extremum",reg,doc,bad,"incomplete")
late("substituted-goal",reg,doc,dict(pkt,approval=vp),"input_mismatch")
late("extra-sites",reg,doc,dict(pkt,sites=[]),"malformed")
r,d,t=register("separate",True)
late("budget",r,d,witness("separate",r,d,t)[0],"budget_exhausted")
old={k:v for k,v in checked.items() if k not in ("joint_profile","joint_pin","sites")}
old.update(legacy,approval=jp,outcome="checked_joint")
add("legacy-joint","--replay",old,reg,jp,wire(pkt).decode())
old={k:v for k,v in old.items() if k!="coverage"}
old.update(profile=F["profile"],approval=doc["facts_pin"],outcome="checked_facts",
           evidence_blake3=digest(wire(pkt["facts"])))
add("legacy-facts","--replay-facts",old,reg,doc["facts_pin"],wire(pkt["facts"]).decode())
require(len(tests)==len({t["name"] for t in tests})==32,"case count")
goals=wire(dict(binary_sha256=pins,version=args.version,source_sha256=source_sha256,tests=tests))
if not args.goals and not args.approval_sha256:
    if args.examples:
        args.examples.mkdir()
        for label,fileset in examples.items():
            directory=args.examples/label
            directory.mkdir()
            for key,value in fileset.items():
                (directory/(key+".json")).write_bytes(wire(value))
            frozen=fileset["frozen"]
            for key,pin in zip(("PPIN","SPIN","HPIN","DPIN","VPIN","JPIN"),
                               [*frozen["files"],frozen["sources_blake3"],frozen["approval"],frozen["joint_pin"]]):
                (directory/key).write_text(pin+"\n",encoding="ascii")
    sys.stdout.buffer.write(goals)
    sys.exit()
require(args.goals and not args.examples and args.goals.read_bytes()==goals and
        sha(goals)==args.approval_sha256,"unapproved plan")
calls=[]
with TemporaryDirectory() as tmp:
    for t in tests:
        cmd=[client,t["flag"]]
        if t["files"]:
            for name in names:
                path=Path(tmp)/(name+".json")
                data=wire(t["files"][name])
                path.write_bytes(data)
                cmd+=[path,digest(data)]
            cmd.append(t["pin"])
        body=t["body"].encode() if t["body"] is not None else None
        with subprocess.Popen(cmd,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE) as child:
            try:
                if body is None:
                    child.wait(timeout=10)  # leave stdin open during a required preflight refusal
                out,err=child.communicate(body,timeout=10)
            except BaseException:
                child.kill()
                child.communicate()
                raise
        expected=t["expected"]
        require(not err and child.returncode==int(expected.get("outcome")=="unknown"),(t["name"],child.returncode,err[:200]))
        require(out.endswith(b"\n") and out.count(b"\n")==1 and
                wire(json.loads(out,object_pairs_hook=unique))==wire(expected),(t["name"],out[:1500]))
        calls.append([t["name"],child.returncode,sha(out)])
require(pins==[sha(x.read_bytes()) for x in (client,helper)],"binary drift")
sys.stdout.buffer.write(wire(dict(approval_sha256=sha(goals),count=len(calls),calls=calls)))
