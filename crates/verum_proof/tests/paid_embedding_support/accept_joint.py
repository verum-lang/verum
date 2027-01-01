"""Require full native row replay on top of the same support/facts registration."""
from hashlib import sha256
import os
from pathlib import Path
from runpy import run_path
import stat
import subprocess
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace


# Load the adjacent trusted consumer even under python -IB. No new decoder.
ACCEPT = Path(__file__).resolve().with_name("accept.py")
core = SimpleNamespace(**run_path(str(ACCEPT)))
PROFILE = "verum-ascii-support-with-joint/1"
JOINT = "verum-ascii-embedding-joint-rows/1"
require = core.require


def paired(command, path):
    # Let accept.py perform its two preflights before consuming any input.
    # Only after success read back the same file and check its whole digest.
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
    with os.fdopen(fd, "rb") as pair:
        require(stat.S_ISREG(os.fstat(fd).st_mode), "pair", "not_regular")
        proc = subprocess.run(command, stdin=pair, capture_output=True, timeout=105)
        require(proc.returncode in (0,1) and not proc.stderr, "pair", "client_failure")
        out = core.decode(proc.stdout, "pair")
        if proc.returncode:
            require(out.get("outcome") == "unknown", "pair", "invalid_response")
            require(False, "pair", out["reason"], client_stage=out["stage"],
                    **({"site":out["site"]} if "site" in out else {}))
        pair.seek(0)
        data = pair.read(2*core.MAX+1)
    require(len(data) <= 2*core.MAX and out["evidence_sha256"] == sha256(data).hexdigest(),
            "pair", "evidence_mismatch")
    return out, core.decode(data.partition(b"\n")[0], "pair")


def check(support, joint, directory, approved, jp, pair_path, tmp):
    raw = core.snapshot(directory/"approval.json")
    require(sha256(raw).hexdigest() == approved and core.pin(jp), "registration", "approval_mismatch")
    a = core.decode(raw, "registration")
    require(a.get("closed") is True, "registration", "incomplete")
    require(a["profile"] == core.PROFILE, "registration", "profile_mismatch")
    (tmp/"approval.json").write_bytes(raw)
    for key in core.FILES:
        (tmp/(key+".json")).write_bytes(core.snapshot(directory/(key+".json")))
    j = core.binary(joint, a["joint_sha256"])
    args = []
    for k in ("plan","scope","anchor","sources"):
        args.extend([tmp/(k+".json"), a[core.FILES[k]]])
    pre = core.invoke("freeze_joint", [j,"--freeze",*args])
    common = dict(profile=JOINT, checker=a["joint_checker"], approval=jp,
                  anchor_pin=a["APIN"], facts_pin=a["FPIN"], sources_blake3=a["DPIN"],
                  files=[a["PPIN"],a["SPIN"],a["HPIN"]])
    core.matches(pre, dict(common, outcome="frozen", stage="sources"), "freeze_joint")
    prior, facts = paired([sys.executable,"-IB",ACCEPT,support,j,tmp,approved], pair_path)
    shared = {k:pre[k] for k in ("id","files","root","extension_pin","anchor_pin","facts_pin")}
    core.matches(prior, dict(shared, profile=core.PROFILE, outcome="checked_support_facts",
                             approval_sha256=approved, support_pin=a["BPIN"]), "pair")

    # No joint evidence is read on a registration failure or incomplete pair.
    packet = sys.stdin.buffer.read(core.MAX+1)
    require(packet is not None, "joint", "incomplete")
    require(len(packet) <= core.MAX, "joint", "resource_exhausted")
    require(packet.endswith(b"\n"), "joint", "incomplete")
    core.require_eof("joint")
    proof = core.decode(packet, "joint")
    require(core.encode(proof.get("facts")) == core.encode(facts), "joint", "facts_mismatch")
    replay = core.invoke("joint", [j,"--replay",*args,jp], packet)
    core.matches(replay, dict(pre, outcome="checked_joint", stage="evidence",
                              contacts=prior["contacts"], pivot_mentions=prior["pivot_mentions"]), "joint")
    coverage = replay["coverage"]
    require(isinstance(coverage,list) and len(coverage)==2 and core.pin(replay["evidence_blake3"]),
            "joint", "invalid_response")
    for side in coverage:
        require(side == {"kind":"split"} or
                (side.get("kind") == "covered" and type(side.get("rows")) is int and 1 <= side["rows"] <= 128),
                "joint", "invalid_response")
    outcome = "checked_support_joint" if all(s["kind"]=="covered" for s in coverage) else "split"
    return dict(prior, profile=PROFILE, outcome=outcome, coverage=coverage, joint_pin=jp,
                joint_evidence_sha256=sha256(packet).hexdigest(), joint_evidence_blake3=replay["evidence_blake3"])


def main():
    try:
        require(len(sys.argv)==7, "arguments", "usage")
        with TemporaryDirectory() as tmp:
            result = check(sys.argv[1],sys.argv[2],Path(sys.argv[3]),sys.argv[4],
                           sys.argv[5],sys.argv[6],Path(tmp))
    except core.Unknown as e:
        result = dict(e.args[0], profile=PROFILE)
    except subprocess.TimeoutExpired:
        result = dict(profile=PROFILE, outcome="unknown", stage="pair", reason="timeout")
    except (RuntimeError, ValueError, OSError, TypeError, KeyError, AttributeError):
        result = dict(profile=PROFILE, outcome="unknown", stage="consumer", reason="invalid_input_or_io")
    print(core.encode(result))
    return {"checked_support_joint":0,"split":3,"unknown":1}[result["outcome"]]


if __name__ == "__main__":
    sys.exit(main())
