"""Independent ASCII support wire examples. Uses a BLAKE3 hash/derive helper."""
import argparse
from copy import deepcopy
from hashlib import sha256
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
parser.add_argument("--pins", nargs=3, metavar=("CLIENT_SHA256", "HELPER_SHA256", "CHECKER"))
args = parser.parse_args()
client, helper = (x.resolve(strict=True) for x in (args.client, args.helper))
binary_pins = [sha(client), sha(helper)]
if args.pins:
    check(binary_pins == args.pins[:2], "binary_mismatch")
if args.save:
    args.save.mkdir(exist_ok=False)
version = json.loads(run([client, "--identity"], capture_output=True, check=True, timeout=10).stdout)
if args.pins:
    check(version["checker"] == args.pins[2], "checker_mismatch")
PROFILE = "verum-ascii-embedding-support/1"
ANCHOR = "verum-ascii-embedding-anchor/1"
EXT = "verum-ascii-embedding-extension/1"
H = {k: version[k] for k in ("profile", "checker")}
A = {k: version["anchor"][k] for k in H}
X = version["anchor"]["extension"]
check([H["profile"], A["profile"], X["profile"]] == [PROFILE, ANCHOR, EXT], "profiles")
check(all(re.fullmatch("[0-9a-f]{64}", t["checker"]) for t in (H, A, X)), "checker")
Z = "0"*64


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


def entry(rows, slots):
    """The independent fixtures use a single fixed-left-edge program."""
    pivot = len(slots) - 1
    rule = dict(pivot=pivot, width=1, offset=0, edge=0, via=None)
    program = dict(id="first", rule_json=wire(rule).decode().rstrip())
    lessons, records, words, copies = [], [], [], []

    def span(m):
        return dict(start=m.start(), end=m.end())

    for side, (owner, facts, noun, mask) in enumerate(rows):
        value = facts[0]
        raw = facts + " Who tags " + noun + "? " + value + "."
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
    pattern = ["who", "tags", 2]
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


narrow = entry([("a", "A tags box.", "box", [1, 2]), ("b", "B lifts lid.", "lid", [2])], [2])
wide = entry([("j", "J who tags pan.", "pan", [0, 1, 2]), ("k", "K tags cup.", "cup", [1, 2])], [1, 2])
constant = entry([("a", "A tags box.", "box", [1, 2]), ("b", "B lifts BOX.", "BOX", [2])], [2])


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


def inputs(entries, scene_data, pair=0, program=0, supplied=None, closed=True):
    eps = [digest(bytes.fromhex(e["root"]), "verum-ascii-equal-question-bindings/1") for e in entries]
    r = wire(dict(H, closed=closed, lesson_pins=eps, pair=pair, program=program))
    rp = digest(r)
    entries = entries if supplied is None else supplied
    l = wire(dict(H, closed=True, registry_blake3=rp, entries=entries))
    lp = digest(l)
    docs, header, anchor = scene_data
    hp, ap = header["files"][2], header["anchor_pin"]
    bp = digest(bytes.fromhex(H["checker"]+rp+lp+hp+ap), PROFILE)
    packet = dict(H, closed=True, approval=bp, anchor=anchor)
    expected = dict(version, **header, registry_blake3=rp, lessons_blake3=lp, approval=bp,
                    pair=pair, program=program, entries=len(entries))
    return [r,l,*docs], [rp,lp,*header["files"]], expected, packet


calls = []


def call(name, data, *, replay=False, refusal=None, packet=None, override=None, hold=False, save=False):
    docs, pins, expected, original = data
    bp = override or expected["approval"]
    raw = wire(original) if packet is None else packet
    with TemporaryDirectory() as tmp:
        d = args.save / name if save and args.save else Path(tmp)
        if d != Path(tmp):
            d.mkdir()
        cmd = [client, "--replay" if replay else "--freeze"]
        for base, contents, identifier in zip(["registry","lessons","plan","scope","anchor"], docs, pins):
            path = d / (base+".json")
            path.write_bytes(contents)
            cmd += [path, identifier]
        if replay:
            cmd.append(bp)
        if save and args.save:
            (d/"pins.json").write_bytes(wire(dict(zip(["RPIN","LPIN","PPIN","SPIN","HPIN","BPIN"], pins+[bp]))))
            (d/"packet.json").write_bytes(raw)
        if hold:
            # A refusal at admission cannot wait for a byte or EOF on stdin.
            with Popen(cmd, stdin=PIPE, stdout=PIPE, stderr=PIPE) as process:
                try:
                    process.wait(timeout=10)
                finally:
                    if process.poll() is None:
                        process.kill()
                out, err = process.communicate()
                rc = process.returncode
        else:
            p = run(cmd, input=raw if replay else b"", capture_output=True, timeout=10)
            rc, out, err = p.returncode, p.stdout, p.stderr
    check(not err and rc == int(refusal is not None), (name, rc, out, err))
    actual = json.loads(out)
    if refusal:
        stage, reason, more = refusal
        check((actual["stage"], actual["outcome"], actual["reason"]) == (stage, "unknown", reason), (name, actual))
        check(all(actual.get(k) == v for k,v in more.items()), (name, actual))
        check(not actual.keys() & {"slots","pivot","steps","inserted","projected","embedding"}, (name, actual))
        if hold:
            check("evidence_blake3" not in actual, (name, actual))
    elif not replay:
        check(actual == dict(expected, stage="support", outcome="frozen"), (name, actual, expected))
    else:
        check(actual == dict(expected, stage="evidence", evidence_blake3=digest(raw), outcome="checked_support",
                             steps=10, slots=[2], embedding=[0,1,4], projected=[1,4], inserted=[2,3],
                             pivot=dict(slot=0,positions=[2,4],mask_ranks=[1,3],spans=[[9,12],[17,20]])),
              (name,actual))
    calls.append([name, rc, actual.get("reason", actual["outcome"])])


two, one = scene(2), scene(1)
normal = inputs([narrow], two)
single = inputs([narrow], one)
conflict = inputs([narrow,wide], two)
call("freeze", normal)
call("two", normal, replay=True, save=True)
call("one-freeze", single)
call("one", single, replay=True, refusal=("evidence","ambiguous",{}), save=True)
call("conflict", conflict, replay=True, refusal=("support","ambiguous_support",{"site":{"first":0,"second":1}}), hold=True, save=True)
call("prefer-wide", inputs([narrow,wide],scene(2,slots=(1,2)),pair=1), replay=True, hold=True,
     refusal=("support","ambiguous_support",{"site":{"first":0,"second":1}}))
call("constant", inputs([constant],two), replay=True, hold=True,
     refusal=("support","pattern_mismatch",{"entry":0,"slot":2}))
call("open", inputs([narrow], two, closed=False), replay=True, hold=True, refusal=("registry","incomplete",{}))
call("omitted", inputs([narrow,wide],two,supplied=[narrow]), replay=True, hold=True,
     refusal=("support","entry_count",{}))
call("order", inputs([narrow,wide],two,supplied=[wide,narrow]), replay=True, hold=True,
     refusal=("support","lesson_pin_mismatch",{"entry":0}))
bad = deepcopy(wide)
bad["records"].pop()
call("missing-tail", inputs([narrow,wide],two,supplied=[narrow,bad]), replay=True, hold=True,
     refusal=("support","missing_record",{"entry":1}))
bad = deepcopy(narrow)
bad["pivots"][0][4] += 1
call("lesson-address", inputs([bad],two), replay=True, hold=True,
     refusal=("support","seed_address",{"entry":0,"site":{"side":0,"program":0}}))
call("unknown-program", inputs([narrow],two,program=1), replay=True, hold=True,
     refusal=("support","unsupported_choice",{}))
call("changed-registration", normal, replay=True, override=single[2]["approval"], hold=True,
     refusal=("support","approval_mismatch",{}))
for i, stage in enumerate(["registry","lessons","plan","scope","anchor"]):
    moved = deepcopy(normal)
    moved[0][i] += b" "
    call(stage+"-raw", moved, replay=True, hold=True, refusal=(stage,"approval_mismatch",{}))
bad = deepcopy(normal[3])
bad["anchor"]["bindings"][0][1] = 2
call("replace-position", normal, replay=True, packet=wire(bad), refusal=("evidence","position_mismatch",{}))
bad = deepcopy(normal[3])
bad["anchor"]["extension"]["extrema"][0][0][-1][2:] = [9,12]
call("replace-earliest", normal, replay=True, packet=wire(bad), refusal=("evidence","earliest_mismatch",{}))
call("foreign-packet", normal, replay=True, packet=wire(single[3]), refusal=("evidence","approval_mismatch",{}))
call("budget", inputs([narrow],scene(2,9)), replay=True, refusal=("evidence","budget_exhausted",{}))
call("oversize", normal, replay=True, packet=b"x"*(2**20+1), refusal=("evidence","resource_exhausted",{}))
call("duplicate", normal, replay=True, packet=b'{"closed":true,'+wire(normal[3])[1:], refusal=("evidence","malformed",{}))
print(wire(dict(binary_sha256=binary_pins, checker=H["checker"], externally_pinned=bool(args.pins),
                count=len(calls), calls=calls, approval=normal[2]["approval"])).decode(), end="")
