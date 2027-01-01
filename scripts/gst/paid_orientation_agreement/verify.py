"""python3 -IB verify.py AGREEMENT HASH [PAID_ORIENTATION]"""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import re
import subprocess as sp
import sys

client, helper, *old = [Path(arg).resolve(strict=True) for arg in sys.argv[1:]]
PROFILE = "verum-ascii-orientation-agreement/1"
INNER = "verum-direct-ascii-orientation/1"
ZERO = "0" * 64
log = []


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def encode(obj):
    return (json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n").encode()


def digest(data, domain=None):
    flags = ["derive", domain] if domain else ["hash"]
    x = sp.check_output([helper, *flags], input=data, timeout=10).decode().strip()
    check(re.fullmatch("[a-f0-9]{64}", x), x)
    return x


def identity(binary, profile):
    result = json.loads(sp.check_output([binary, "--identity"], timeout=10))
    check(set(result) == {"profile", "checker"} and result["profile"] == profile, result)
    check(re.fullmatch("[a-f0-9]{64}", result["checker"]), result)
    return result


def u64(n):
    return n.to_bytes(8, "little")


def fields(values):
    return b"".join(u64(len(s)) + s.encode("ascii") for s in values)


def root(plan):
    pairs = [r[k] for r in plan["programs"] for k in ("id", "rule_json")]
    return digest(u64(len(plan["programs"])) + fields(
        [*plan["lessons"], plan["facts"], plan["question"], *pairs]), INNER)


def approval(plan):
    return digest(fields(plan["owners"]) + bytes.fromhex(plan["root"]), PROFILE)


def call(name, binary, plan, pp, expected, ap=None, body=None):
    with TemporaryDirectory() as tmp:
        file = Path(tmp) / "plan"
        file.write_bytes(encode(plan))
        args = [binary, "--freeze", file, pp] if ap is None else [binary, "--replay", file, pp, ap]
        # On all plan failures and freezes the writing end deliberately stays open.
        with sp.Popen(args, stdin=sp.PIPE, stdout=sp.PIPE, stderr=sp.PIPE) as p:
            try:
                if body is None:
                    p.wait(timeout=8)
                out, err = p.communicate(input=body, timeout=8)
            except sp.TimeoutExpired:
                p.kill()
                p.communicate()
                raise
    check(p.returncode == int(expected["outcome"] == "unknown") and not err, (name, err, out))
    reply = json.loads(out)
    check(encode(expected) == encode(reply), (name, expected, reply))
    log.append([name, p.returncode, reply.get("reason", reply.get("agreement", reply["outcome"]))])


version = identity(client, PROFILE)
status = dict(decision=None, payment="not_checked", execution="not_checked")
edge = dict(id="edge", rule_json='{"slots":[1,2],"pivot":0,"axis":1,"edge":0,"offset":0,"width":2,"via":null}')
near = dict(id="near", rule_json='{"pivot":1,"axis":2,"offset":-2,"width":2,"via":null}')


def register(facts, programs):
    p = dict(version, closed=True, owners=["lesson-a", "lesson-b", "trial"],
             lessons=["A B X Y. Ask X Y? A B.", "Y X D E. Ask X Y? D E."],
             facts=facts, question="Ask X Y?", programs=programs)
    p["root"] = root(p)
    return p


def span(i, n=1):
    return {"start": i, "end": i+n}


def row(w, pivot, ref, event, source, sign, text):
    ref = dict(query=span(15 if w < 2 else 6), anchor=span(ref))
    return dict(window=w, program="edge", query=span(13 if w < 2 else 4), anchor=span(pivot),
                event=span(*event), orientation=dict(sign=sign, reference=ref),
                mention=span(source, 3), source=span(source, 3), value=list(text))


a = row(0, 4, 6, (0, 7), 0, 1, "ab")
b = row(1, 2, 0, (0, 7), 4, -1, "de")
c = row(2, 4, 6, (0, 7), 0, 1, "cf")
d = row(2, 11, 9, (9, 7), 13, -1, "cf")
f = row(2, 20, 18, (18, 7), 22, -1, "fc")


def preflight(name, plan, stage, reason, pp=None, ap=None, **site):
    actual = digest(encode(plan))
    expected = dict(version, **status, plan_blake3=actual, outcome="unknown", stage=stage,
                    reason=reason, **site)
    call(name, client, plan, pp or actual, expected, ap or approval(plan))


def accept(name, plan, paths, agreement, repeated=None, witness=None):
    pp, ap = digest(encode(plan)), approval(plan)
    base = dict(version, **status, plan_blake3=pp, root=plan["root"], approval=ap)
    call(name + "/freeze", client, plan, pp, dict(base, outcome="frozen", stage="freeze"))
    packet = dict(version, plan_blake3=pp, root=plan["root"], approval=ap, closed=True, paths=paths)
    body = encode(packet)
    expected = dict(base, stage="verify", outcome="checked_agreement", evidence_blake3=digest(body),
                    paths=len(paths), scene_paths=len(paths) - 2*len(plan["programs"]),
                    agreement=agreement, repeated_pivot=repeated, witness=witness)
    call(name + "/replay", client, plan, pp, expected, ap, body)
    return packet


def deny(name, plan, packet, reason, stage="evidence", **site):
    body = packet if type(packet) is bytes else encode(packet)
    pp, ap = digest(encode(plan)), approval(plan)
    expected = dict(version, **status, plan_blake3=pp, root=plan["root"], approval=ap,
                    evidence_blake3=digest(body), stage=stage, outcome="unknown", reason=reason, **site)
    call(name, client, plan, pp, expected, ap, body)


pair = register("C F X Y.", [edge, near])
both = [p for r in (a, b, c) for p in (r, dict(r, program="near"))]
same = accept("two rules", pair, both, "single_address")
x = row(2, 4, 8, (0, 9), 0, 1, "cf")
y = dict(x, anchor=span(6))
repeated = register("C F X X Y.", [edge])
rep = accept("two pivots", repeated, [a, b, x, y], "single_address", [2, 3])
accept("two addresses", register("C F X Y. Y X c f.", [edge]), [a, b, c, d],
       "competing_addresses", [2, 3], [2, 3])
triple = register("C F X Y. Y X c f. Y X F C.", [edge])
full = accept("conflict after address", triple, [a, b, c, d, f],
              "conflicting_text", [2, 3], [2, 4])
for text, verdict in [("cf", "competing_addresses"), ("fc", "conflicting_text")]:
    two = register("C F " + " ".join(text.upper()) + " X Y.", [edge, near])
    outer = row(2, 8, 10, (0, 11), 0, 1, "cf")
    inner = dict(row(2, 8, 10, (0, 11), 4, 1, text), program="near")
    accept("one pivot/" + text, two, both[:4]+[outer, inner], verdict, witness=[4, 5])

other = dict(pair, owners=["lesson-a", "lesson-b", "new"])
preflight("old file", other, "plan", "approval_mismatch", pp=same["plan_blake3"])
preflight("old owners", other, "freeze", "approval_mismatch", ap=same["approval"])
preflight("owner collision", dict(pair, owners=["a", "b", "a"]), "freeze", "invalid_owner", window=2)
preflight("open registration", dict(pair, closed=False), "plan", "open_plan")
preflight("unapproved scene", dict(pair, facts="C F X Y. "), "freeze", "root_mismatch")
preflight("unoriented", register("C F X Y Y.", [edge]), "freeze", "unoriented", window=2, program=0)
preflight("old profile", dict(pair, profile=INNER), "plan", "profile_mismatch")
preflight("wrong checker", dict(pair, checker=ZERO), "plan", "checker_mismatch")
preflight("future answer", dict(pair, answer="c f"), "plan", "malformed")
deny("stale owners", other, dict(same, plan_blake3=digest(encode(other))), "evidence_approval_mismatch")
deny("wrong file", pair, dict(same, plan_blake3=ZERO), "evidence_plan_mismatch")
deny("wrong inner", pair, dict(same, root=ZERO), "evidence_root_mismatch")
deny("open journal", pair, dict(same, closed=False), "open_journal")
deny("forged judgment", pair, dict(same, agreement="single_address"), "malformed")
deny("duplicate field", pair, b'{"closed":true,' + encode(same)[1:], "malformed")
deny("truncated", pair, encode(same)[:-3], "malformed")
bad = deepcopy(rep)
del bad["paths"][2]["orientation"]["reference"]
deny("omitted reference", repeated, bad, "malformed")
deny("one pivot hidden", repeated, dict(rep, paths=[a, b, x]), "missing_path", "verify", path=3)
deny("one pivot duplicated", repeated, dict(rep, paths=[a, b, x, x]), "position_mismatch", "verify", path=3)
deny("same source extra path", repeated, dict(rep, paths=[a, b, x, y, y]), "extra_path", "verify", path=4)
deny("changed order", pair, dict(same, paths=both[:4]+both[4:][::-1]), "position_mismatch", "verify", path=4)
for name, change, reason in [
    ("second contact", dict(orientation=dict(d["orientation"], reference=c["orientation"]["reference"])), "reference_mismatch"),
    ("sign", dict(orientation=dict(d["orientation"], sign=1)), "sign_mismatch"),
    ("same text wrong address", dict(source=c["source"]), "copy_mismatch"),
]:
    deny(name, triple, dict(full, paths=[a, b, c, dict(d, **change), f]), reason, "verify", path=3)
deny("tampered tail", triple, dict(full, paths=[a, b, c, d, dict(f, value=["c", "f"])]),
     "copy_mismatch", "verify", path=4)

if old:
    [original] = old
    v1 = identity(original, INNER)
    orig = {k: pair[k] for k in ("closed", "lessons", "facts", "question", "programs")}
    orig.update(v1)
    pp = digest(encode(orig))
    base = dict(v1, **status, plan_blake3=pp, root=pair["root"])
    call("legacy/freeze", original, orig, pp, dict(base, stage="freeze", outcome="frozen"))
    body = encode(dict(v1, closed=True, plan_blake3=pp, root=pair["root"], paths=both))
    expected = dict(base, stage="verify", outcome="matched", paths=6, scene_paths=2,
                    evidence_blake3=digest(body))
    call("legacy/replay", original, orig, pp, expected, pair["root"], body)

print(json.dumps(dict(version, count=len(log), calls=log), sort_keys=True))
