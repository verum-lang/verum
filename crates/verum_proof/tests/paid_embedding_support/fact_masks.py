"""Cross-check support with raw fact masks, using the two/ fixture from review.py."""
import argparse
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import re
from subprocess import run
from tempfile import TemporaryDirectory


def check(ok, where):
    if not ok:
        raise ValueError(where)


def wire(obj):
    return (json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n").encode("ascii")


def u(n):
    return n.to_bytes(8, "little")


def text(s):
    return u(len(s)) + s.encode("ascii")


def seq(xs, pack=u):
    return u(len(xs)) + b"".join(map(pack, xs))


def atom(x):
    # In the extension, unlike a lesson, this tag occupies one byte.
    return b"\0" + text(x) if isinstance(x, str) else b"\1" + u(x)


parser = argparse.ArgumentParser()
for key in ("support", "joint", "helper", "two"):
    parser.add_argument(key, type=Path)
parser.add_argument("--pins", nargs=4, metavar=("SUPPORT_SHA", "JOINT_SHA", "HELPER_SHA", "TWO_BPIN"))
parser.add_argument("--save", type=Path, help="write handoff test registrations to a fresh directory")
args = parser.parse_args()
if args.save:
    args.save.mkdir(exist_ok=False)
support, joint, helper = [p.resolve(strict=True) for p in (args.support, args.joint, args.helper)]
tools = [sha256(p.read_bytes()).hexdigest() for p in (support, joint, helper)]
if args.pins:
    check(tools == args.pins[:3], "unapproved binaries")


def digest(raw, domain=None):
    cmd = [helper, "derive", domain] if domain else [helper, "hash"]
    r = run(cmd, input=raw, capture_output=True, timeout=10, check=True)
    value = r.stdout.decode("ascii").strip()
    check(not r.stderr and re.fullmatch("[0-9a-f]{64}", value), "helper")
    return value


def identity(binary):
    r = run([binary, "--identity"], input=b"", capture_output=True, timeout=10, check=True)
    check(not r.stderr, "identity")
    return json.loads(r.stdout)


S, J = identity(support), identity(joint)
F, A, X = J["facts"], S["anchor"], S["anchor"]["extension"]
check(J["anchor"] == A and F["checker"] == J["checker"], "different checkers")
for layer, suffix in zip((S, J, F, A, X), ("support", "joint-rows", "fact-masks", "anchor", "extension")):
    check(layer["profile"] == "verum-ascii-embedding-" + suffix + "/1", suffix)

# These registrations are fixed independently of the paths and contact stream.
sources = [["short", "A tags box.", True], ["long", "B tags red red lid.", True]]
axes = [["short", "Who tags box?"], ["long", "Who tags red red lid?"]]
cells = bytes([1,0,0,0,0, 0,1,0,0,0, 0,0,0,0,1])
root = digest(b"".join(text(x) for pair in axes for x in pair) + cells,
              "verum-ascii-monotone-embedding/1")
source_bytes = b"".join(text(owner) + text(facts) for owner, facts, _ in sources)
contacts = [[0,1,4,8,0,2,6], [0,2,9,12,0,7,10], [1,1,4,8,0,2,6],
            [1,2,9,12,0,7,10], [1,2,9,12,0,11,14],
            [1,3,13,16,0,7,10], [1,3,13,16,0,11,14], [1,4,17,20,0,15,18]]
original = {k: (args.two / (k+".json")).read_bytes()
            for k in ("registry", "lessons", "plan", "scope", "anchor", "pins", "packet")}
rp, lp = digest(original["registry"]), digest(original["lessons"])
calls = []


def expect(name, cmd, packet, expected):
    raw = b"" if packet is None else wire(packet)
    if packet is not None:
        expected = dict(expected, evidence_blake3=digest(raw))
    p = run(cmd, input=raw, capture_output=True, timeout=10)
    check(not p.stderr and p.returncode == int(expected["outcome"] == "unknown"), (name, p))
    result = json.loads(p.stdout)
    check(wire(result) == wire(expected), (name, result, expected))
    calls.append([name, p.returncode, result.get("reason", result["outcome"])])
    return result


def exercise(name, directory, budget, omit):
    masks = [[2], [2,3,4]] if omit else [[1,2], [1,2,3,4]]
    selected = int(not omit)
    counts = [[["Who",1,0], ["tags",1,selected], ["box",1,1]],
              [["Who",1,0], ["tags",1,selected], ["red",2,2], ["lid",1,1]]]
    embedding, projected = [0,1,4], [4] if omit else [1,4]
    pattern, expanded = ["Who","tags",2], ["Who","tags","red","red",4]
    plan = wire(dict(X, id=7, closed=True, axes=axes, budget=budget))
    pp = digest(plan)
    scope = wire(dict(X, id=7, closed=True, plan_blake3=pp, masks=masks, counts=counts,
                      embedding=embedding, projected=projected, pattern=pattern, expanded=expanded))
    sp = digest(scope)
    xp = digest(u(7)+bytes.fromhex(pp+sp+root)+u(budget)
                + b"".join(seq(x) for x in (*masks, embedding, projected))
                + seq(pattern, atom)+seq(expanded, atom), X["profile"])
    anchor = wire(dict(profile=A["profile"], checker=A["checker"], closed=True, id=7,
                       extension_pin=xp, slots=[2], pivot=0))
    hp = digest(anchor)
    ap = digest(bytes.fromhex(xp)+seq([2])+u(0), A["profile"])
    bp = digest(bytes.fromhex(S["checker"]+rp+lp+hp+ap), S["profile"])
    src = wire(dict(F, id=7, closed=True, anchor_blake3=hp, anchor_pin=ap, sources=sources))
    dp = digest(src)
    fp = digest(bytes.fromhex(ap)+source_bytes, F["profile"])
    jp = digest(bytes.fromhex(fp), J["profile"])
    if name == "baseline":
        check([plan,scope,anchor] == [original[k] for k in ("plan","scope","anchor")], "scene")
        check(json.loads(original["pins"]) == dict(RPIN=rp, LPIN=lp, PPIN=pp, SPIN=sp, HPIN=hp, BPIN=bp),
              "saved registration")
        if args.pins:
            check(bp == args.pins[3], "external registration")
    base = dict(id=7, files=[pp,sp,hp], root=root, extension_pin=xp, anchor_pin=ap)
    jbase = dict(J, **base, sources_blake3=dp, facts_pin=fp)

    def file(key, raw, pin):
        path = directory / (key+".json")
        path.write_bytes(raw)
        return [path, pin]

    common = file("plan",plan,pp) + file("scope",scope,sp) + file("anchor",anchor,hp)
    facts_args = common + file("sources",src,dp)
    expect(name+"/freeze", [joint, "--freeze", *facts_args], None,
           dict(jbase, stage="sources", outcome="frozen", approval=jp))

    # No data from --freeze is used to construct or approve either packet.
    packet = json.loads(original["packet"])
    if omit:
        packet["anchor"]["bindings"][0][2:4] = [0,2]
    if name != "baseline":
        packet["approval"] = bp
        packet["anchor"].update(approval=ap, anchor_blake3=hp)
        packet["anchor"]["extension"]["approval"] = xp
    evidence = dict(F, id=7, closed=True, sources_blake3=dp, approval=fp,
                    anchor=packet["anchor"], contacts=contacts)
    fbase = dict(jbase, profile=F["profile"], stage="evidence", approval=fp)
    fcmd = [joint,"--replay-facts",*facts_args,fp]
    ok = dict(fbase, outcome="checked_facts", steps=10, contacts=[2,6], pivot_mentions=[1,1])
    bad = dict(fbase, outcome="unknown", reason="mask_mismatch", site={"side":0,"position":1})
    f = expect(name+"/facts", fcmd, evidence, bad if omit else ok)
    if name == "baseline":
        moved = deepcopy(evidence)
        moved["contacts"][4][-2:] = [7,10]
        expect("aliased-red", fcmd, moved,
               dict(fbase, outcome="unknown", reason="contact_mismatch", site={"contact":4}))
        expect("missing-tail", fcmd, dict(evidence, contacts=contacts[:-1]),
               dict(fbase, outcome="unknown", reason="missing_contact", site={"contact":7}))

    # Deliberate negative control: run the independent support checker even
    # after a mask rejection. A consumer must stop at a failed facts check.
    cmd = [support,"--replay", *file("registry",original["registry"],rp),
           *file("lessons",original["lessons"],lp), *common, bp]
    s = expect(name+"/support", cmd, packet, dict(
        S, **base, stage="evidence", outcome="checked_support", approval=bp,
        registry_blake3=rp, lessons_blake3=lp, pair=0, program=0, entries=1,
        steps=10, slots=[2], embedding=embedding, projected=projected, inserted=[2,3],
        pivot=dict(slot=0, positions=[2,4], mask_ranks=[selected,2+selected], spans=[[9,12],[17,20]])))
    if args.save:
        out = args.save/name
        out.mkdir()
        for key in ("registry","lessons","plan","scope","anchor","sources"):
            (out/(key+".json")).write_bytes((directory/(key+".json")).read_bytes())
        approval = wire(dict(profile="verum-ascii-support-with-facts/1", closed=True,
                             support_sha256=tools[0], joint_sha256=tools[1],
                             support_checker=S["checker"], joint_checker=J["checker"],
                             RPIN=rp, LPIN=lp, PPIN=pp, SPIN=sp, HPIN=hp, APIN=ap,
                             DPIN=dp, FPIN=fp, BPIN=bp))
        (out/"approval.json").write_bytes(approval)
        (out/"approval.sha256").write_text(sha256(approval).hexdigest()+"\n", encoding="ascii")
        (out/"evidence.jsonl").write_bytes(wire(evidence)+wire(packet))
    return f, s


def same_scene(f, s):
    # expect() already checked both complete messages against external inputs.
    return (f["outcome"] == "checked_facts" and s["outcome"] == "checked_support"
            and all(f[k] == s[k] for k in ("anchor","id","files","root","extension_pin","anchor_pin")))


with TemporaryDirectory() as tmp:
    f, s = exercise("baseline", Path(tmp), 10, False)
    fresh, new = exercise("new-plan", Path(tmp), 11, False)
    bad, other = exercise("omitted-tags", Path(tmp), 11, True)
check(same_scene(f,s) and same_scene(fresh,new), "missing valid composition")
check(s["root"] == new["root"] == other["root"] and s["files"][0] != other["files"][0]
      and new["files"][0] == other["files"][0] and new["files"][1] != other["files"][1],
      "distinct pins with identical matrix")
check(not any(same_scene(a,b) for a,b in [(bad,other),(f,new),(fresh,s),(f,other),(fresh,other)]),
      "crossed receipt")
print(wire(dict(count=len(calls), calls=calls, binary_sha256=tools, externally_pinned=bool(args.pins),
                root=root, approvals=[[x["facts_pin"], y["approval"]]
                for x, y in [(f,s),(fresh,new),(bad,other)]])).decode(), end="")
