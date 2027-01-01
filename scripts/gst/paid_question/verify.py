"""Run as python3 -IB verify.py EXTENSION HASH. Only local public examples."""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess as sp
import sys


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def wire(obj):
    return (json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n").encode()


client, helper = [Path(x).resolve(strict=True) for x in sys.argv[1:]]
adapter = Path(__file__).with_name("check.py")
version = json.loads(sp.check_output([client, "--identity"], timeout=10))
check(version["profile"] == "verum-ascii-embedding-extension/1", version)
goal = dict(profile="verum-ascii-question-admission/1", checker=version["checker"],
            client_sha256=sha256(client.read_bytes()).hexdigest(),
            hash_sha256=sha256(helper.read_bytes()).hexdigest(),
            id=7, budget=10, closed=True, masks=[[1, 2], [1, 2, 3, 4]],
            axes=[["short", "Who tags box?"], ["long", "Who tags red red lid?"]])
calls = []


def call(name, request, packet=None, *, reason=None, pin=None):
    mode = "--prepare" if packet is None else "--replay"
    raw = wire(request)
    digest = pin or sha256(raw).hexdigest()
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "request.json"
        path.write_bytes(raw)
        data = b"" if packet is None else packet if isinstance(packet, bytes) else wire(packet)
        p = sp.run([sys.executable, "-IB", adapter, mode, client, helper, path, digest],
                   input=data, capture_output=True, timeout=30)
    check(not p.stderr and p.returncode == int(reason is not None), (name, p))
    result = json.loads(p.stdout)
    if reason:
        check(result == {"outcome": "unknown", "reason": reason}, (name, result))
    elif mode == "--prepare":
        check(result["outcome"] == "proposed" and result["packet"]["request_sha256"] == digest, result)
    else:
        check(result["outcome"] == "unique" and result["request_sha256"] == digest, result)
        check(result["receipt"]["outcome"] == "checked_extension", result)
        check(result["receipt"]["approval"] == packet["evidence"]["approval"], result)
        check(result["receipt"]["checker"] == version["checker"], result)
    calls.append([name, p.returncode, reason or result["outcome"]])
    return result


packet = call("two/propose", goal)["packet"]
left = [[0, 3], [4, 8], [9, 12]]
right = [[0, 3], [4, 8], [9, 12], [13, 16], [17, 20]]
prefix = [[0, 3, 0, 3], [4, 8, 4, 8]]
double = [prefix + [[9, 12, 17, 20]], None]
check(packet["sites"] == [left, right] and packet["masks"] == goal["masks"], packet)
check(packet["evidence"]["extrema"] == [double, double], packet)
check(packet["evidence"]["root"] == "a22b91505f10636584c6cd96f635de259600cf43dd254a4f63601d17720f67b0", packet)
accepted = call("two/replay", goal, packet)
check(accepted["embedding"] == [0, 1, 4] and accepted["receipt"]["inserted"] == [2, 3]
      and accepted["receipt"]["projected"] == [1, 4] and accepted["receipt"]["steps"] == 10, accepted)

bad = deepcopy(packet)
bad["sites"][1][2] = right[3]
call("first red moved to second", goal, bad, reason="sites_mismatch")
bad = deepcopy(packet)
bad["sites"][1].pop(2)
call("one insertion omitted", goal, bad, reason="sites_mismatch")
bad = deepcopy(packet)
bad["masks"][1].pop(1)
call("mask omitted first red", goal, bad, reason="masks_mismatch")
bad = deepcopy(packet)
bad["evidence"]["extrema"][0][0][2][2:] = right[2]
call("box mapped to first red", goal, bad, reason="earliest_mismatch")
bad = deepcopy(packet)
bad["evidence"]["extrema"][1][0][2][3] -= 1
call("wrong last boundary", goal, bad, reason="latest_mismatch")
bad = deepcopy(packet)
bad["evidence"]["extrema"][0][0].pop()
call("truncated earliest", goal, bad, reason="incomplete")
bad = deepcopy(packet)
bad["evidence"]["closed"] = False
call("open evidence", goal, bad, reason="incomplete")
call("missing packet", goal, b"", reason="incomplete")
call("duplicate sites", goal, b'{"sites":[],' + wire(packet)[1:], reason="duplicate_key")
call("open request", dict(goal, closed=False), reason="incomplete")
call("partial registration", dict(goal, masks=[[1, 2], [1, 3, 4]]), reason="unsupported_shape")
call("repeated mask position", dict(goal, masks=[[1, 2], [1, 2, 2, 4]]), reason="mask_mismatch")
call("missing first red despite unchanged width", dict(goal, masks=[[1, 2], [0, 1, 3, 4]]),
     reason="no_candidate")
call("changed checker", dict(goal, checker="0"*64), reason="checker_mismatch")

changed = deepcopy(goal)
changed["axes"][1][1] = "Who tags Red red lid?"
call("first spelling altered", changed, packet, pin=packet["request_sha256"], reason="request_mismatch")
changed["axes"][1][1] = "Who tags red  red lid?"
call("old sites on new source", changed, packet, reason="request_sha256_mismatch")
fresh = call("shift/propose", changed)["packet"]
check(fresh["sites"][1][3:] == [[14, 17], [18, 21]], fresh)
check(fresh["evidence"]["approval"] != packet["evidence"]["approval"], fresh)
call("shift/replay", changed, fresh)
low = dict(goal, budget=9)
call("budget", low, call("budget/propose", low)["packet"], reason="budget_exhausted")

single = deepcopy(goal)
single["axes"][1][1] = "Who tags red lid?"
single["masks"][1] = [1, 2, 3]
one = call("one/propose", single)["packet"]
bounds = [[prefix + [[9, 12, j, j+3]], None] for j in (9, 13)]
check(one["evidence"]["extrema"] == bounds, one)
call("one/replay", single, one, reason="ambiguous")
for index, reason in enumerate(("earliest_mismatch", "latest_mismatch")):
    bad = deepcopy(one)
    bad["evidence"]["extrema"][index] = bounds[1-index]
    call("one/hide ambiguity " + str(index), single, bad, reason=reason)
print(json.dumps({"calls": calls, "count": len(calls)}, sort_keys=True))
