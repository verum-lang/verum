"""External /2 rule checks with a fresh, separately pinned baseline from check_stable_joint."""
import argparse
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import re
from subprocess import PIPE, Popen, run
from tempfile import TemporaryDirectory


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def wire(obj):
    return (json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n").encode("ascii")


parser = argparse.ArgumentParser()
for key in ("client", "helper", "baseline"):
    parser.add_argument(key, type=Path)
parser.add_argument("--pins", nargs=4, required=True,
                    metavar=("CLIENT_SHA256", "HELPER_SHA256", "APPROVAL_SHA256", "RULE_CHECKER"))
parser.add_argument("--save", type=Path)
args = parser.parse_args()
client, helper, base = args.client.resolve(), args.helper.resolve(), args.baseline
ck = args.pins[3]
require([sha256(p.read_bytes()).hexdigest() for p in
         (client, helper, base / "approval.json")] == args.pins[:3], "foreign input")
require(re.fullmatch("[0-9a-f]{64}", ck), "invalid checker")


def digest(raw, domain=None):
    cmd = [helper, "derive", domain] if domain else [helper, "hash"]
    proc = run(cmd, input=raw, capture_output=True, timeout=10, check=True)
    value = proc.stdout.strip().decode("ascii")
    require(not proc.stderr and re.fullmatch("[0-9a-f]{64}", value), "hash")
    return value


def derive(domain, *pins):
    return digest(bytes.fromhex("".join(pins)), domain)


def file(key, pin):
    path = base / (key + ".json")
    require(digest(path.read_bytes()) == a[pin], ("file", key))
    return [path, a[pin]]


profile = "verum-ascii-embedding-stable-rule/1"
link = "verum-ascii-embedding-stable-joint/1"
a = json.loads((base / "approval.json").read_bytes())
require(a["profile"] == link and a["closed"] is True, "approval")
b = derive(link, a["G"], a["JPIN"])
p = derive(profile, b)
common = [*file("registry", "RPIN"), a["R"], *file("lessons", "LPIN"),
          *file("plan", "PPIN"), *file("scope", "SPIN"), *file("anchor", "HPIN"),
          a["G"], a["WPIN"], *file("sources", "DPIN"), a["JPIN"], p, ck]
ap = json.loads((base / "anchor.json").read_bytes())
require(ap["slots"] == [1, 2] and ap["pivot"] == 1, "wrong baseline")
root = digest(b"".join(len(v).to_bytes(8, "little") + v for v in
                       [b"short", b"Who tags box?", b"long", b"Who tags red red lid?"])
              + bytes([1,0,0,0,0, 0,1,0,0,0, 0,0,0,0,1]), "verum-ascii-monotone-embedding/1")
copies = [
    dict(window=2, owner="short", row=0, event=[0,10], program="first", slot=2, mask_rank=1,
         contact=1, query=[9,12], anchor=[7,10], source=[0,1], value="a"),
    dict(window=3, owner="long", row=0, event=[0,18], program="first", slot=4, mask_rank=3,
         contact=7, query=[17,20], anchor=[15,18], source=[0,1], value="b"),
]
expected = dict(profile=profile, format=1, outcome="checked_rule_copies", registry_pin=a["R"],
                pair=0, program=0, goal_pin=a["G"], rule_pin=p, link_pin=b, joint_pin=a["JPIN"],
                facts_pin=a["FPIN"], anchor_pin=a["APIN"], extension_pin=ap["extension_pin"],
                id=7, root=root, files=[a["PPIN"], a["SPIN"]], steps=10, embedding=[0,1,4],
                inserted=[2,3], slots=[1,2], pivot=1, contacts=[2,6], pivot_mentions=[1,1],
                copies=copies)
receipt = wire(expected)
calls = []


def case(name, command, stage, status="unknown", reason=None, body=None, **fields):
    # Keep the writer open for every failure required before receipt input.
    with Popen([client, *command], stdin=PIPE, stdout=PIPE, stderr=PIPE) as proc:
        try:
            if body is None:
                proc.wait(timeout=10)
            raw, err = proc.communicate(body, timeout=10)
        except BaseException:
            proc.kill()
            proc.communicate()
            raise
    got = json.loads(raw)
    require(not err and raw.count(b"\n") == 1 and raw.endswith(b"\n")
            and proc.returncode == int(reason is not None), (name, raw, err))
    check = dict(profile=profile, checker=ck, stage=stage, outcome=status, **fields)
    if reason is not None:
        check["reason"] = reason
    else:
        check.update(registry_pin=a["R"], stable_pin=a["WPIN"], goal_pin=a["G"],
                     joint_pin=a["JPIN"], link_pin=b, rule_pin=p, anchor_pin=a["APIN"],
                     facts_pin=a["FPIN"], root=root, extension_pin=ap["extension_pin"])
    require(got["stable"]["checker"] == a["stable_checker"]
            and got["joint"]["checker"] == a["joint_checker"]
            and got["joint"]["anchor"] == got["stable"]["anchor"], (name, "siblings"))
    require(all(k in got and wire(got[k]) == wire(v) for k,v in check.items()), (name, check, got))
    require(("confirmed_pin" in got) == (status == "confirmed_rule_receipt"), (name, got))
    calls.append([name, stage, reason or status])


case("freeze", ["--freeze", *common], "rule", status="frozen")
header, _, packet = (base / "evidence.jsonl").read_bytes().splitlines(keepends=True)
require(json.loads(header)["approval_sha256"] == args.pins[2], "evidence header")
joint = json.loads(packet)
require(joint["rows"] == [[0,0,0,10,[0,1]], [1,0,0,18,[2,3,6,7]]], "unexpected rows")
records = json.loads(Path(__file__).with_name("stable_rule_records.json").read_bytes())
ledger = dict(profile=profile, rule_pin=p, closed=True, records=records)
with TemporaryDirectory() as tmp:
    rootdir = Path(tmp)
    jp, lp = rootdir / "joint.json", rootdir / "ledger.json"

    def replay(name, stage, reason=None, *, j=packet, l=wire(ledger), prefix=common, body=None, **fields):
        jp.write_bytes(j)
        lp.write_bytes(l)
        jpin, lpin = digest(j), digest(l)
        if reason is None:
            fields.update(status="confirmed_rule_receipt", confirmed_pin=p,
                          joint_blake3=jpin, ledger_blake3=lpin)
        case(name, ["--replay", *prefix, jp, jpin, lp, lpin], stage,
             reason=reason, body=body, **fields)

    replay("full", "receipt", body=receipt)
    if args.save:
        args.save.mkdir()
        for path in (jp, lp):
            (args.save / path.name).write_bytes(path.read_bytes())
        (args.save / "receipt.json").write_bytes(receipt)
        (args.save / "pins.json").write_bytes(wire(dict(B=b, P=p, checker=ck,
            JFILEPIN=digest(packet), LFILEPIN=digest(wire(ledger)))))
    for index, stage, label in [(2,"registry","R"), (12,"support","WPIN"),
                                 (15,"sources","JPIN"), (16,"rule","P"), (17,"checker","checker")]:
        bad = common.copy()
        bad[index] = "0" * 64
        replay("stale-" + label, stage, "checker_mismatch" if index == 17 else "approval_mismatch",
               prefix=bad)
    replay("cut-joint", "joint", "malformed", j=packet[:-2])
    replay("missing-row", "joint", "missing_row", j=wire(dict(joint, rows=joint["rows"][:1])),
           site=dict(side=1,row=0))
    wrong = deepcopy(joint)
    wrong["rows"][1][4][1] = 4  # second physical red, same row and query position
    replay("other-red", "joint", "row_address", j=wire(wrong), site=dict(index=1,rank=1))
    replay("cut-ledger", "ledger", "malformed", l=wire(ledger)[:-2])
    replay("open-ledger", "ledger", "incomplete", l=wire(dict(ledger,closed=False)))
    replay("missing-copy", "ledger", "missing_record",
           l=wire(dict(ledger,records=records[:-1])), record=11)
    moved = deepcopy(ledger)
    moved["records"][8]["query"] = dict(start=9,end=12)
    replay("other-query", "ledger", "record_mismatch", l=wire(moved), record=8)
    replay("unterminated", "receipt", "receipt_unterminated", body=receipt[:-1])
    replay("extra-LF", "receipt", "receipt_mismatch", body=receipt + b"\n")
    moved = deepcopy(expected)
    moved["copies"][1]["row"] = 1
    replay("other-copy", "receipt", "receipt_mismatch", body=wire(moved))
    replay("over-limit", "receipt", "resource_exhausted", body=b"x" * 65537)
print(wire(dict(count=len(calls), calls=calls, rule_pin=p, checker=ck)).decode(), end="")
