"""check.py (--prepare|--replay) EXTENSION HASH REQUEST SHA256

Pre-forecast consumer of paid-embedding-extension. External registration
owns both complete masks. Supplied spans cover *all* words, including every
insertion. A prepared envelope is a proposal only. No answer is an input.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import re
import subprocess as sp
import sys

PROFILE = "verum-ascii-question-admission/1"
EXT = "verum-ascii-embedding-extension/1"
LIMIT = 1 << 20

def require(ok, reason):
    if not ok:
        raise ValueError(reason)

def unique(items):
    obj = dict(items)
    require(len(items) == len(obj), "duplicate_key")
    return obj

def decode(data):
    require(len(data) <= LIMIT, "limit")
    return json.loads(data, object_pairs_hook=unique)

def wire(obj):
    return (json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False)+"\n").encode()

def uint(n):
    return n.to_bytes(8, "little")

def field(word):
    return uint(len(word)) + word.encode("ascii")

def array(values):
    return uint(len(values)) + b"".join(map(uint, values))

def atoms(values):
    return uint(len(values)) + b"".join(
        b"\x00"+field(x) if type(x) is str else b"\x01"+uint(x) for x in values)

def read(stream):
    data = stream.read(LIMIT + 1)
    require(data, "incomplete")
    return decode(data)

def binary_id(path):
    digest = sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            digest.update(chunk)
    return digest.hexdigest()

def axis(pair, mask):
    require(type(pair) is list and len(pair) == 2, "axis")
    owner, raw = pair
    require(type(owner) is str and owner.isascii() and owner.strip() and len(owner) <= 1024, "owner")
    require(type(raw) is str and len(raw) <= 4096 and
            re.fullmatch(r"[A-Za-z \t\n\r\f]+\?[ \t\n\r\f]*", raw), "unsupported")
    sites = list(re.finditer("[A-Za-z]+", raw))
    require(1 <= len(sites) <= 128, "width")
    require(type(mask) is list and 1 <= len(mask) <= len(sites)
            and all(type(i) is int and 0 <= i < len(sites) for i in mask)
            and sorted(set(mask)) == mask, "mask_mismatch")
    return [m.group() for m in sites], [list(m.span()) for m in sites]

def proposal(goal, digest, h):
    axes, masks = goal["axes"], goal["masks"]
    require(type(axes) is list and type(masks) is list and len(axes) == len(masks) == 2, "shape")
    (a, sa), (b, sb) = [axis(*row) for row in zip(axes, masks)]
    require(axes[0][0] != axes[1][0], "owner")
    left, right = map(set, masks)
    require(len(a) < len(b) and len(a)-len(left) == len(b)-len(right), "unsupported_shape")
    ca, cb = Counter(a), Counter(b)
    cells = [[(i in left) == (j in right) and ca[x] == cb[y] and
              (x == y or (i in left and x not in cb and y not in ca))
              for j,y in enumerate(b)] for i,x in enumerate(a)]
    root = h(b"".join(field(t) for row in axes for t in row) +
             bytes(c for row in cells for c in row), "verum-ascii-monotone-embedding/1")

    # Construct candidate extrema. The native replay rederives every cell
    # and compares both complete witnesses before any admission.
    def path(reverse):
        direction = -1 if reverse else 1
        j = len(b)-1 if reverse else 0
        result = [0] * len(a)
        for i in (reversed(range(len(a))) if reverse else range(len(a))):
            while 0 <= j < len(b) and not cells[i][j]:
                j += direction
            require(0 <= j < len(b), "no_candidate")
            result[i] = j
            j += direction
        return result

    lo, hi = path(False), path(True)
    counts = [[[x,n,sum(words[i] == x for i in mask)] for x,n in count.items()]
              for words,mask,count in [(a,left,ca),(b,right,cb)]]
    short, long = list(a), list(b)
    for i,j in enumerate(lo):
        if a[i] != b[j]:
            k = a.index(a[i])
            short[i], long[j] = k, lo[k]
    projected = [lo[i] for i in masks[0]]
    header = dict(profile=EXT, checker=goal["checker"], id=goal["id"], closed=True)
    plan = wire(dict(header, axes=axes, budget=goal["budget"]))
    pp = h(plan)
    scope = wire(dict(header, plan_blake3=pp, counts=counts, masks=masks,
                      pattern=short, expanded=long, embedding=lo, projected=projected))
    ss = h(scope)
    xp = h(uint(goal["id"]) + bytes.fromhex(pp+ss+root) + uint(goal["budget"]) +
           b"".join(array(x) for x in [*masks,lo,projected]) + atoms(short) + atoms(long), EXT)
    extrema = [[[sa[i]+sb[j] for i,j in enumerate(path)], None] for path in [lo,hi]]
    packet = dict(header, root=root, approval=xp, extrema=extrema)
    envelope = dict(request_sha256=digest, sites=[sa,sb], masks=masks, evidence=packet)
    return plan, scope, pp, ss, envelope, lo, hi, projected

def handle(mode, client, helper, request, digest):
    require(mode in ("--prepare", "--replay"), "mode")
    with request.open("rb") as f:
        raw = f.read(LIMIT + 1)
    require(len(raw) <= LIMIT and sha256(raw).hexdigest() == digest, "request_mismatch")
    g = decode(raw)
    require(type(g) is dict and set(g) == {"profile","checker","client_sha256","hash_sha256",
            "id","budget","closed","axes","masks"}, "schema")
    require(g["profile"] == PROFILE, "profile_mismatch")
    require(g["closed"] is True, "incomplete")
    require(all(type(g[k]) is int and 0 <= g[k] < 2**64 for k in ["id","budget"]), "integer")
    require(binary_id(client) == g["client_sha256"] and binary_id(helper) == g["hash_sha256"],
            "binary_mismatch")
    def h(data, domain=None):
        op = ["derive",domain] if domain is not None else ["hash"]
        result = sp.check_output([helper,*op], input=data, timeout=10).decode().strip()
        require(re.fullmatch("[0-9a-f]{64}", result), "hash")
        return result
    def run(*args, data=b""):
        p = sp.run([client,*args], input=data, capture_output=True, timeout=10)
        require(not p.stderr and p.returncode in (0,1), "process")
        return p.returncode, decode(p.stdout)

    version = dict(profile=EXT, checker=g["checker"])
    require(run("--identity") == (0,version), "checker_mismatch")
    plan, scope, pp, ss, env, lo, hi, projected = proposal(g,digest,h)
    evidence = env["evidence"]
    xp = evidence["approval"]
    common = dict(version, id=g["id"], root=evidence["root"], approval=xp, files=[pp,ss])
    with TemporaryDirectory(prefix="question-") as tmp:
        p, s = Path(tmp)/"plan", Path(tmp)/"scope"
        p.write_bytes(plan)
        s.write_bytes(scope)
        args = [p,pp,s,ss]
        rc, frozen = run("--freeze", *args)
        require(rc == 0 and wire(frozen) == wire(dict(common,stage="scope",outcome="frozen")), "preflight")
        if mode == "--prepare":
            return dict(outcome="proposed", packet=env)
        supplied = read(sys.stdin.buffer)
        require(type(supplied) is dict and supplied.keys() == env.keys(), "schema")
        for key in ("request_sha256","sites","masks"):
            require(wire(supplied[key]) == wire(env[key]), key+"_mismatch")
        payload = wire(supplied["evidence"])
        require(len(payload) <= LIMIT, "limit")
        rc, reply = run("--replay", *args, xp, data=payload)
        base = dict(common, stage="evidence", evidence_blake3=h(payload))
        if rc == 1:
            why = reply.get("reason")
            if "site" in reply:
                base["site"] = reply["site"]
            require(type(why) is str and wire(reply) == wire(dict(base, outcome="unknown", reason=why)), "reply_mismatch")
            require(why != "ambiguous" or (lo != hi and payload == wire(evidence)), "reply_mismatch")
            return dict(outcome="unknown", reason=why)
        inserted = [j for j in range(len(env["sites"][1])) if j not in lo]
        steps = lo[-1] + 1 + len(env["sites"][1]) - hi[0]
        expected = dict(base, outcome="checked_extension", inserted=inserted, projected=projected, steps=steps)
        require(lo == hi and payload == wire(evidence) and wire(reply) == wire(expected), "reply_mismatch")
        return dict(outcome="unique", request_sha256=digest, embedding=lo, receipt=reply)

if __name__ == "__main__":
    try:
        mode, client, helper, request, digest = sys.argv[1:]
        result = handle(mode, Path(client).resolve(), Path(helper).resolve(), Path(request), digest)
    except (ValueError, KeyError, TypeError, RecursionError, AttributeError, OSError, sp.SubprocessError) as e:
        reason = str(e) if type(e) is ValueError and re.fullmatch("[a-z0-9_]+",str(e)) else "invalid_input_or_process"
        result = dict(outcome="unknown", reason=reason)
    sys.stdout.buffer.write(wire(result))
    sys.exit(int(result["outcome"] == "unknown"))
