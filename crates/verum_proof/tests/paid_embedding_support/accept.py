"""Closed-world handoff for two pinned clients. No native algorithms here."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
from tempfile import TemporaryDirectory


PROFILE = "verum-ascii-support-with-facts/1"
MAX = 1 << 20
FILES = {"registry": "RPIN", "lessons": "LPIN", "plan": "PPIN", "scope": "SPIN",
         "anchor": "HPIN", "sources": "DPIN"}


class Unknown(Exception):
    pass


def require(ok, stage, reason, **fields):
    if not ok:
        raise Unknown(dict(profile=PROFILE, outcome="unknown", stage=stage, reason=reason, **fields))


def evidence_line(limit):
    line = sys.stdin.buffer.readline(limit + 1)
    require(line is not None, "evidence", "incomplete")
    require(len(line) <= limit, "evidence", "resource_exhausted")
    require(line.endswith(b"\n"), "evidence", "incomplete")
    return line


def require_eof(stage):
    # On a nonblocking pipe None only means that no byte is ready yet.
    try:
        tail = sys.stdin.buffer.read(1)
    except BlockingIOError:
        tail = None
    require(tail is not None, stage, "incomplete")
    require(tail == b"", stage, "extra_packet")


def pin(x):
    return isinstance(x, str) and re.fullmatch(r"[a-f0-9]{64}", x) is not None


def encode(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def decode(raw, stage):
    def unique(pairs):
        out = dict(pairs)
        require(len(out) == len(pairs), stage, "duplicate_field")
        return out

    def reject(_):
        raise ValueError()

    try:
        data = json.loads(raw.decode("utf8"), object_pairs_hook=unique,
                          parse_float=reject, parse_constant=reject)
    except (ValueError, RecursionError):
        require(False, stage, "malformed")
    require(type(data) is dict, stage, "malformed")
    return data


def snapshot(path):
    # Never follow a document link or read a pipe in place of a registration.
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
    with os.fdopen(fd, "rb") as stream:
        require(stat.S_ISREG(os.fstat(fd).st_mode), "registration", "not_regular")
        data = stream.read(MAX+1)
    require(len(data) <= MAX, "registration", "resource_exhausted")
    return data


def binary(path, expected):
    path = Path(path).resolve(strict=True)
    require(path.is_file(), "identity", "not_regular")
    h = sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(65536), b""):
            h.update(block)
    require(h.hexdigest() == expected, "identity", "binary_mismatch")
    return path


def invoke(stage, command, raw=b""):
    # An explicit empty input keeps all subprocesses away from our stdin.
    try:
        proc = subprocess.run(command, input=raw, capture_output=True, timeout=15)
    except subprocess.TimeoutExpired:
        require(False, stage, "timeout")
    require(proc.returncode in (0,1) and not proc.stderr, stage, "client_failure")
    out = decode(proc.stdout, stage)
    if proc.returncode == 1:
        require(out.get("outcome") == "unknown" and isinstance(out.get("reason"), str),
                stage, "invalid_response")
        require(False, stage, out["reason"], **{k: out[k] for k in
                ("site","entry","slot") if k in out}, client_stage=out.get("stage"))
    return out


def matches(actual, expected, stage):
    require(all(k in actual and encode(actual[k]) == encode(v) for k,v in expected.items())
            and "reason" not in actual, stage, "receipt_mismatch")


def accept(support, joint, directory, approved, tmp):
    raw = snapshot(directory/"approval.json")
    require(pin(approved) and sha256(raw).hexdigest() == approved, "registration", "approval_mismatch")
    a = decode(raw, "registration")
    keys = {*FILES.values(), "APIN","BPIN","FPIN","support_sha256","joint_sha256",
            "support_checker","joint_checker"}
    require(set(a) == keys | {"profile","closed"} and all(pin(a[k]) for k in keys),
            "registration", "malformed")
    require(a["profile"] == PROFILE, "registration", "profile_mismatch")
    require(a["closed"] is True, "registration", "incomplete")
    s = binary(support, a["support_sha256"])
    j = binary(joint, a["joint_sha256"])
    sv = invoke("identity", [s,"--identity"])
    jv = invoke("identity", [j,"--identity"])
    require(sv["anchor"] == jv["anchor"] and sv["checker"] == a["support_checker"]
            and jv["checker"] == jv["facts"]["checker"] == a["joint_checker"],
            "identity", "checker_mismatch")
    for layer, suffix in [(sv,"support"), (jv,"joint-rows"), (jv["facts"],"fact-masks"),
                          (sv["anchor"],"anchor"), (sv["anchor"]["extension"],"extension")]:
        require(layer["profile"] == "verum-ascii-embedding-"+suffix+"/1" and pin(layer["checker"]),
                "identity", "profile_mismatch")

    inputs = {}
    for key, name in FILES.items():
        path = tmp/(key+".json")
        path.write_bytes(snapshot(directory/path.name))
        inputs[key] = [path, a[name]]
    common = inputs["plan"] + inputs["scope"] + inputs["anchor"]
    facts_args = common + inputs["sources"]
    support_args = inputs["registry"] + inputs["lessons"] + common
    # Both binaries recompute raw document pins against one private snapshot.
    jf = invoke("freeze_facts", [j,"--freeze",*facts_args])
    sf = invoke("freeze_support", [s,"--freeze",*support_args])
    require(pin(jf["root"]) and pin(jf["extension_pin"]), "admission", "invalid_response")
    base = dict(files=[a[k] for k in ("PPIN","SPIN","HPIN")], id=jf["id"], root=jf["root"],
                extension_pin=jf["extension_pin"], anchor_pin=a["APIN"])
    facts = dict(jv, **base, sources_blake3=a["DPIN"], facts_pin=a["FPIN"])
    lessons = dict(sv, **base, registry_blake3=a["RPIN"], lessons_blake3=a["LPIN"],
                   approval=a["BPIN"], pair=sf["pair"], program=sf["program"], entries=sf["entries"])
    # --freeze on joint returns a separate joint approval. Only facts_pin
    # authenticates replay-facts. No joint rows are asserted by this consumer.
    matches(jf, dict(facts, stage="sources", outcome="frozen"), "freeze_facts")
    matches(sf, dict(lessons, stage="support", outcome="frozen"), "freeze_support")

    packets = [evidence_line(MAX) for _ in range(2)]
    require_eof("evidence")
    c, b = [decode(x, "evidence") for x in packets]
    require("anchor" in c and "anchor" in b and encode(c["anchor"]) == encode(b["anchor"]),
            "evidence", "anchor_mismatch")
    f = invoke("facts", [j,"--replay-facts",*facts_args,a["FPIN"]], packets[0])
    matches(f, dict(facts, profile=jv["facts"]["profile"], approval=a["FPIN"],
                    stage="evidence", outcome="checked_facts"), "facts")
    r = invoke("support", [s,"--replay",*support_args,a["BPIN"]], packets[1])
    matches(r, dict(lessons, stage="evidence", outcome="checked_support", steps=f["steps"]), "support")
    require(all(pin(x["evidence_blake3"]) for x in (f,r)), "evidence", "invalid_response")
    return dict(profile=PROFILE, outcome="checked_support_facts", approval_sha256=approved,
                evidence_sha256=sha256(b"".join(packets)).hexdigest(),
                evidence_blake3=[x["evidence_blake3"] for x in (f,r)],
                facts_pin=a["FPIN"], support_pin=a["BPIN"], **base,
                contacts=f["contacts"], pivot_mentions=f["pivot_mentions"],
                slots=r["slots"], pivot=r["pivot"], embedding=r["embedding"])


def main():
    try:
        require(len(sys.argv) == 5, "arguments", "usage")
        with TemporaryDirectory() as tmp:
            out = accept(sys.argv[1], sys.argv[2], Path(sys.argv[3]), sys.argv[4], Path(tmp))
    except Unknown as e:
        out = e.args[0]
    except (OSError, RuntimeError, TypeError, ValueError, KeyError):
        out = dict(profile=PROFILE, outcome="unknown", stage="consumer", reason="invalid_input_or_io")
    print(encode(out))
    return int(out["outcome"] != "checked_support_facts")


if __name__ == "__main__":
    sys.exit(main())
