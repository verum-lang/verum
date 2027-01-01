"""Independent /2 lesson registration, approval and replay. Uses a BLAKE3 hash/derive helper."""
import argparse
from copy import deepcopy
from hashlib import sha256
from functools import lru_cache
import json
from pathlib import Path
import re
from subprocess import PIPE, Popen, run
from tempfile import TemporaryDirectory


def check(ok, why):
    if not ok:
        raise ValueError(why)


def wire(obj):
    return (json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n").encode()


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


parser = argparse.ArgumentParser()
parser.add_argument("client", type=Path)
parser.add_argument("helper", type=Path)
parser.add_argument("--save", type=Path)
parser.add_argument("--vectors-only",action="store_true",help="Generate primary vectors without running a client")
parser.add_argument("--pins", nargs=3, metavar=("CLIENT_SHA256", "HELPER_SHA256", "CHECKER"))
parser.add_argument("--stable-checker", metavar="SC", help="External /2 checker for --vectors-only")
parser.add_argument("--helper-sha256", help="Expected hash helper SHA-256 for --vectors-only")
args = parser.parse_args()
if args.vectors_only and args.pins:
    parser.error("--pins requires a client run")
if args.stable_checker is not None or args.helper_sha256 is not None:
    if not args.vectors_only:
        parser.error("--stable-checker and --helper-sha256 require --vectors-only")
    if args.stable_checker is None or not re.fullmatch("[0-9a-f]{64}", args.stable_checker):
        parser.error("expected --stable-checker with 64 lowercase hexadecimal digits")
client, helper = args.client.resolve(), args.helper.resolve(strict=True)
binary_pins = [None if args.vectors_only else sha(client), sha(helper)]
if args.pins:
    check(binary_pins == args.pins[:2], "binary_mismatch")
if args.helper_sha256 is not None and args.helper_sha256 != binary_pins[1]:
    parser.error("hash helper SHA-256 mismatch")
if args.save:
    args.save.mkdir(exist_ok=False)
# Computed from the independently supplied source and approved headers.
# Never take a checker, version or candidate commitment from a client response.
version = {
  "anchor": {
    "checker": "0f0e869408d083095eda2951aec0748ded4e2055cecca19afd80cc681595e2f1",
    "extension": {
      "checker": "03e63f5e9ae991a8bb702008ba9f8e44e206e3335b196df0f1a71679b955ff88",
      "profile": "verum-ascii-embedding-extension/1"
    },
    "profile": "verum-ascii-embedding-anchor/1"
  },
  "checker": "31644bd8093c06983cd0d637be9c8a2773440884c6441c848f1d5d69e21a16fe",
  "profile": "verum-ascii-embedding-support/2"
}
if args.pins:
    check(re.fullmatch("[0-9a-f]{64}",args.pins[2]),"invalid checker pin")
    version["checker"] = args.pins[2]
elif args.stable_checker is not None:
    version["checker"] = args.stable_checker
if not args.vectors_only:
    identity = run([client,"--identity"],capture_output=True,check=True,timeout=10)
    check(not identity.stderr and json.loads(identity.stdout)==version,"checker_mismatch")
PROFILE = "verum-ascii-embedding-support/2"
ANCHOR = "verum-ascii-embedding-anchor/1"
EXT = "verum-ascii-embedding-extension/1"
H = {k: version[k] for k in ("profile", "checker")}
A = {k: version["anchor"][k] for k in H}
X = version["anchor"]["extension"]
check([H["profile"], A["profile"], X["profile"]] == [PROFILE, ANCHOR, EXT], "profiles")
check(all(re.fullmatch("[0-9a-f]{64}", t["checker"]) for t in (H, A, X)), "checker")
Z = "0"*64


@lru_cache(maxsize=256)
def digest(data, domain=None):
    command = [helper, "derive", domain] if domain else [helper, "hash"]
    r = run(command, input=data, capture_output=True, check=True, timeout=10)
    d = r.stdout.decode("ascii").strip()
    check(not r.stderr and re.fullmatch("[0-9a-f]{64}", d), "hash")
    return d


def u(n):
    return n.to_bytes(8, "little")


def text(s):
    return u(len(s)) + s.encode("ascii")


def seq(xs, pack=u):
    return u(len(xs)) + b"".join(map(pack, xs))


def atom(x):
    return b"\x00" + text(x) if isinstance(x, str) else b"\x01" + u(x)


def entry(rows, slots, pattern):
    """The independent fixtures use a single fixed-left-edge program."""
    pivot = len(slots) - 1
    rule = dict(pivot=pivot, width=1, offset=0, edge=0, via=None)
    program = dict(id="first", rule_json=wire(rule).decode().rstrip())
    lessons, records, words, copies = [], [], [], []

    def span(m):
        return dict(start=m.start(), end=m.end())

    for side, (owner, facts, question, mask) in enumerate(rows):
        value = facts[0]
        raw = facts + " " + question + " " + value + "."
        lessons.append(dict(owner=owner, text=raw, mask=mask))
        all_words = list(re.finditer("[A-Za-z]+", raw))
        source, q = all_words[:-4], all_words[-4:-1]
        words.append([list(m.span()) for m in q])
        records.append(dict(kind="row", window=side, row=0, event=dict(start=0, end=len(facts)-1)))
        for i in mask:
            matches = [m for m in source if m.group().lower() == q[i].group().lower()]
            check(len(matches) == 1, "fixture")
            records.append(dict(kind="contact", slot=i, query=span(q[i]), anchor=span(matches[0])))
        records.append(dict(records[-1], kind="copy", program="first", source=span(source[0]),
                            value=value.lower()))
        copies.append(list(source[-1].span()))
    data = u(0) + b"".join(text(s["owner"]) + text(s["text"]) + seq(s["mask"]) for s in lessons)
    # Pair::pin serializes lesson atom discriminants as u64.
    # Extension::pin on the new questions uses single-byte tags instead.
    def lesson_atom(x):
        return u(0) + text(x) if isinstance(x, str) else u(1) + u(x)

    data += seq(slots) + seq(pattern, lesson_atom) + u(1) + text(program["id"]) + text(program["rule_json"])
    root = digest(data, "verum-ascii-contact-renaming/1")
    ranks = [r["mask"].index(2) for r in lessons]
    return dict(closed=True, root=root, lessons=lessons, slots=slots, pattern=pattern, programs=[program],
                records=records, words=[a+b for a, b in zip(*words)],
                pivots=[[pivot, 2, *ranks, *copies[0], *copies[1], 0, 1, 0, 1]])


narrow = entry([("a","A tags box.","Who tags box?",[1,2]),
                ("b","B lifts lid.","Who tags lid?",[2])],[2],["who","tags",2])
wide = entry([("j","J who read pan.","Who read pan?",[0,1,2]),
              ("k","K sees cup.","Who sees cup?",[1,2])],[1,2],["who",1,2])
forged = entry([("j","J who read pan.","Who read pan?",[0,1,2]),
                ("k","K read cup.","Who read cup?",[1,2])],[1,2],["who",1,2])


def scene(n, budget=10, slots=(2,)):
    # The relation is listed independently, without a call to the producer.
    axes = [["short", "Who tags box?"], ["long", "Who tags " + "red "*n + "lid?"]]
    cells = [1,0,0,0,0, 0,1,0,0,0, 0,0,0,0,1] if n == 2 else [1,0,0,0, 0,1,0,0, 0,0,1,1]
    root = digest(b"".join(text(x) for pair in axes for x in pair) + bytes(cells),
                  "verum-ascii-monotone-embedding/1")
    p = wire(dict(X, id=7, closed=True, axes=axes, budget=budget))
    pp = digest(p)
    j = 2+n
    masks = [[1, 2], list(range(1, j+1))]
    counts = [[["Who",1,0], ["tags",1,1], ["box",1,1]],
              [["Who",1,0], ["tags",1,1], ["red",n,n], ["lid",1,1]]]
    embedding, projected = [0,1,j], [1,j]
    pattern, expanded = ["Who","tags",2], ["Who","tags"] + ["red"]*n + [j]
    s = wire(dict(X, id=7, closed=True, plan_blake3=pp, masks=masks, counts=counts, embedding=embedding,
                  projected=projected, pattern=pattern, expanded=expanded))
    sp = digest(s)
    xp = digest(u(7)+bytes.fromhex(pp+sp+root)+u(budget)
                +b"".join(seq(x) for x in (*masks, embedding, projected))
                +seq(pattern, atom)+seq(expanded, atom), EXT)
    pivot = len(slots)-1
    a = wire(dict(A, id=7, closed=True, extension_pin=xp, slots=slots, pivot=pivot))
    hp = digest(a)
    ap = digest(bytes.fromhex(xp)+seq(slots)+u(pivot), ANCHOR)
    header = dict(id=7, files=[pp,sp,hp], root=root, extension_pin=xp, anchor_pin=ap)
    prefix = [[0,3,0,3],[4,8,4,8]]
    hi = [9,12,9+4*n,12+4*n]
    lo = hi if n == 2 else [9,12,9,12]
    extrema = [[prefix+[list(image)],None] for image in [lo,hi]]
    ev = dict(X, closed=True, id=7, root=root, approval=xp, extrema=extrema)
    bindings = [[1,1,0,0,*prefix[1]]] if len(slots) == 2 else []
    bindings.append([2,j,1,j-1,*hi])
    packet = dict(A, id=7, closed=True, anchor_blake3=hp, approval=ap, extension=ev, bindings=bindings)
    return [p,s,a], header, packet


def registry(entries, pair=0, program=0, closed=True):
    eps = [digest(bytes.fromhex(e["root"]), "verum-ascii-equal-question-bindings/1") for e in entries]
    doc = wire(dict(H, closed=closed, lesson_pins=eps, pair=pair, program=program))
    registered = digest(b"\0" + seq(eps,bytes.fromhex) + u(pair) + u(program),PROFILE)
    return dict(docs=[doc], pins=dict(RPIN=digest(doc),R=registered),
                meta=dict(pair=pair,program=program,entries=len(entries)))


def wpin(p):
    return digest(b"\2"+bytes.fromhex(H["checker"]+p["RPIN"]+p["LPIN"]+p["HPIN"]+p["G"]),PROFILE)


def goal(reg, entries, scene_data):
    case = deepcopy(reg)
    p = case["pins"]
    l = wire(dict(H,closed=True,registry_blake3=p["RPIN"],entries=entries))
    files, header, anchor = scene_data
    case["docs"] += [l,*files]
    p["LPIN"] = digest(l)
    p["PPIN"],p["SPIN"],p["HPIN"] = header["files"]
    p["G"] = digest(b"\1"+bytes.fromhex(p["R"]+header["anchor_pin"]),PROFILE)
    p["WPIN"] = wpin(p)
    case["packet"] = dict(H,closed=True,approval=p["WPIN"],goal_pin=p["G"],anchor=anchor)
    case["meta"].update(header)
    return case


calls = []
names = ["registry","lessons","plan","scope","anchor"]
keys = ["RPIN","LPIN","PPIN","SPIN","HPIN"]


def call(name, case, mode="replay", failure=None, raw=None, save=False, **site):
    p = case["pins"]
    if raw is None and mode=="replay":
        raw = wire(case["packet"])
    with TemporaryDirectory() as tmp:
        d = Path(tmp)
        if save and args.save:
            d = args.save/name
            d.mkdir()
            (d/"pins.json").write_bytes(wire(p))
            if "packet" in case:
                (d/"packet.json").write_bytes(wire(case["packet"]))
        command = [client, "--"+mode]
        for i,b in enumerate(case["docs"]):
            f = d/(names[i]+".json")
            f.write_bytes(b)
            command.extend([f,p[keys[i]]])
            if i==0 and mode!="register":
                command.append(p["R"])
        if mode=="replay":
            command.extend([p["G"],p["WPIN"]])
        if args.vectors_only:
            return
        early = mode!="replay" or (failure and failure[0]!="evidence")
        if early:
            # Keep the write side open and empty. Admission must not wait for EOF.
            with Popen(command,stdin=PIPE,stdout=PIPE,stderr=PIPE) as child:
                try:
                    child.wait(timeout=10)
                finally:
                    if child.poll() is None:
                        child.kill()
                out,err = child.communicate()
                rc = child.returncode
        else:
            proc = run(command,input=raw,capture_output=True,timeout=10)
            out,err,rc = proc.stdout,proc.stderr,proc.returncode
    check(not err and rc==int(bool(failure)), (name,rc,out,err))
    actual = json.loads(out)
    check(all(actual.get(k)==v for k,v in version.items()), (name,actual))
    if failure:
        stage, reason = failure
        check((actual["stage"],actual["outcome"],actual["reason"])==(stage,"unknown",reason),(name,actual))
        check(all(actual.get(k)==v for k,v in site.items()), (name,actual,site))
        check(not actual.keys() & {"embedding","slots","pivot","steps","projected","inserted"}, (name,actual))
        if early:
            check("evidence_blake3" not in actual, (name,actual))
        elif len(raw)<=2**20:
            check(actual["evidence_blake3"]==digest(raw), (name,actual))
    else:
        expected = dict(version,**case["meta"],registry_blake3=p["RPIN"],registry_pin=p["R"],
                        stage="registry",outcome="registered")
        if mode!="register":
            expected.update(lessons_blake3=p["LPIN"],goal_pin=p["G"],approval=p["WPIN"],
                            stage="support",outcome="frozen")
        if mode=="replay":
            slots = json.loads(case["docs"][-1])["slots"]
            expected.update(stage="evidence",outcome="checked_stable_support",evidence_blake3=digest(raw),
                            steps=10,slots=slots,embedding=[0,1,4],projected=[1,4],inserted=[2,3],
                            pivot=dict(slot=len(slots)-1,positions=[2,4],mask_ranks=[1,3],spans=[[9,12],[17,20]]))
        check(actual==expected,(name,actual,expected))
    calls.append([name,rc,actual.get("stage"),actual.get("reason",actual["outcome"])])


# No new question, anchor or path enters R.
r = registry([wide])
short = registry([narrow])
both = registry([narrow,wide],pair=1)
call("register",r,"register",save=True)
call("other",short,"register")
call("full",both,"register")
call("empty",registry([]),"register",("registry","incomplete"))
call("open",registry([wide],closed=False),"register",("registry","incomplete"))
call("invalid-choice",registry([wide],pair=1),"register",("registry","unsupported_choice"))

two = scene(2,slots=(1,2))
one = scene(1,slots=(1,2))
normal = goal(r,[wide],two)
single = goal(r,[wide],one)
control = goal(short,[narrow],scene(2))
competing = goal(both,[narrow,wide],two)
call("freeze",normal,"freeze")
call("wide",normal,save=True)
call("narrow",control,save=True)
call("one-freeze",single,"freeze")
call("one",single,failure=("evidence","ambiguous"),save=True)
conflict = ("support","ambiguous_support")
call("both",competing,failure=conflict,site={"first":0,"second":1},save=True)
call("prefer-narrow",goal(registry([wide,narrow],pair=1),[wide,narrow],scene(2)),
     failure=conflict,site={"first":0,"second":1})
call("invented-variable",goal(registry([forged]),[forged],two),
     failure=("support","pattern_mismatch"),entry=0,slot=1,save=True)
call("omit-pair",goal(both,[wide],two),failure=("support","entry_count"))
call("permute",goal(both,[wide,narrow],two),failure=("support","lesson_pin_mismatch"),entry=0)
bad = deepcopy(wide)
bad["pivots"][0][4] += 1
call("false-support",goal(r,[bad],two),failure=("support","seed_address"),entry=0,site={"side":0,"program":0})
bad = deepcopy(wide)
bad["records"].pop()
call("incomplete-tail",goal(both,[narrow,bad],two),failure=("support","missing_record"),entry=1)
call("loss-of-slot",goal(r,[wide],scene(2)),failure=("support","slots_mismatch"))
for i,stage in enumerate(names):
    bad=deepcopy(normal)
    bad["docs"][i] += b" "
    call("changed-"+stage,bad,failure=(stage,"approval_mismatch"))
for i in (1,4):
    # Preserve the typed R, APIN and G. Even with the new file hash supplied,
    # a receiver must not accept an approval for a distinct raw serialization.
    bad=deepcopy(normal)
    bad["docs"][i] += b" "
    bad["pins"][keys[i]]=digest(bad["docs"][i])
    check(wpin(bad["pins"])!=normal["pins"]["WPIN"],"raw fingerprint")
    call("stale-wire-"+names[i],bad,failure=("support","approval_mismatch"))
for k,stage in [("R","registry"),("G","support"),("WPIN","support")]:
    bad=deepcopy(normal)
    bad["pins"][k]=control["pins"][k]
    if k=="G":
        # A consistent wire hash does not make a foreign typed goal admissible.
        bad["pins"]["WPIN"]=wpin(bad["pins"])
    call("foreign-"+k,bad,failure=(stage,"approval_mismatch"))
old="verum-ascii-embedding-support/1"
for field,value,reason in [("profile",old,"profile_mismatch"),("checker",Z,"checker_mismatch")]:
    bad=deepcopy(normal)
    bad["docs"][0]=wire(dict(json.loads(bad["docs"][0]),**{field:value}))
    bad["pins"]["RPIN"]=digest(bad["docs"][0])
    call("registry-"+field,bad,failure=("registry",reason))
    packet=dict(normal["packet"],**{field:value})
    call("packet-"+field,normal,raw=wire(packet),failure=("evidence",reason))
for field in ("approval","goal_pin"):
    call("bad-"+field,normal,raw=wire(dict(normal["packet"],**{field:Z})),
         failure=("evidence","approval_mismatch"))
for k,value,reason in [(1,2,"position_mismatch"),(3,1,"rank_mismatch"),(6,5,"span_mismatch")]:
    bad=deepcopy(normal)
    bad["packet"]["anchor"]["bindings"][0][k]=value
    call(reason,bad,failure=("evidence",reason),site={"slot":0,"side":1})
bad=deepcopy(normal)
bad["packet"]["anchor"]["bindings"].pop()
call("lost-binding",bad,failure=("evidence","missing_binding"),site={"slot":1})
bad=deepcopy(normal)
bad["packet"]["anchor"]["extension"]["extrema"][0][0][-1][2:]=[9,12]
call("first-red",bad,failure=("evidence","earliest_mismatch"))
bad=deepcopy(normal)
bad["packet"]["anchor"]=single["packet"]["anchor"]
call("replace-anchor",bad,failure=("evidence","input_mismatch"))
call("open-evidence",normal,raw=wire(dict(normal["packet"],closed=False)),failure=("evidence","incomplete"))
call("truncated",normal,raw=wire(normal["packet"])[:-2],failure=("evidence","malformed"))
call("oversize",normal,raw=b"x"*(2**20+1),failure=("evidence","resource_exhausted"))
call("duplicate",normal,raw=b'{"closed":true,'+wire(normal["packet"])[1:],failure=("evidence","malformed"))
call("low-budget",goal(r,[wide],scene(2,9,slots=(1,2))),failure=("evidence","budget_exhausted"))
# Keep the archived report identical. A pinned vector helper is not a client run.
extra = {} if args.stable_checker is None else {"vector_helper_pinned": args.helper_sha256 is not None}
print(wire(dict(count=len(calls),calls=calls,profile=PROFILE,checker=H["checker"],binary_sha256=binary_pins,
                externally_pinned=bool(args.pins),vectors_only=args.vectors_only,pins=normal["pins"],**extra)).decode(),end="")
