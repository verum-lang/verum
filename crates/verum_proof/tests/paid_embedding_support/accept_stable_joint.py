"""Use the unmodified stable and joint binaries on a single closed snapshot."""
from hashlib import sha256
from pathlib import Path
from runpy import run_path
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace


base = SimpleNamespace(**run_path(str(Path(__file__).resolve().with_name("accept.py"))))
require, matches, invoke = base.require, base.matches, base.invoke
PROFILE = "verum-ascii-embedding-stable-joint/1"
STABLE = "verum-ascii-embedding-support/2"
JOINT = "verum-ascii-embedding-joint-rows/1"


def packet(limit):
    line = sys.stdin.buffer.readline(limit+1)
    require(len(line) <= limit, "evidence", "resource_exhausted")
    require(line.endswith(b"\n"), "evidence", "incomplete")
    return line, base.decode(line, "evidence")


def check(mode, stable, joint, root, rp, registered, digest, tmp):
    require(mode in ("--freeze", "--replay"), "arguments", "usage")
    raw = base.snapshot(root/"approval.json")
    require(sha256(raw).hexdigest() == digest, "registration", "approval_mismatch")
    a = base.decode(raw, "registration")
    keys = {*base.FILES.values(), "R","G","WPIN","APIN","FPIN","JPIN",
            "stable_checker","joint_checker","stable_sha256","joint_sha256"}
    require(set(a) == keys | {"closed","profile"} and all(base.pin(a[k]) for k in keys),
            "registration", "malformed")
    require(a["closed"] is True, "registration", "incomplete")
    require(a["profile"] == PROFILE, "registration", "profile_mismatch")
    require((rp,registered) == (a["RPIN"],a["R"]), "registration", "registry_mismatch")
    s = base.binary(stable, a["stable_sha256"])
    j = base.binary(joint, a["joint_sha256"])
    sv = invoke("identity", [s,"--identity"])
    jv = invoke("identity", [j,"--identity"])
    require(sv["profile"] == STABLE and jv["profile"] == JOINT
            and jv["facts"]["profile"] == "verum-ascii-embedding-fact-masks/1"
            and sv["anchor"]["profile"] == "verum-ascii-embedding-anchor/1"
            and sv["anchor"]["extension"]["profile"] == "verum-ascii-embedding-extension/1",
            "identity","profile_mismatch")
    require(sv["checker"] == a["stable_checker"] and sv["anchor"] == jv["anchor"]
            and jv["checker"] == jv["facts"]["checker"] == a["joint_checker"],
            "identity","checker_mismatch")

    def snapshot(key):
        path = tmp/(key+".json")
        path.write_bytes(base.snapshot(root/path.name))
        return [path,a[base.FILES[key]]]

    # Verify the prior roster before loading either proposed scene.
    reg = snapshot("registry")
    ro = invoke("register",[s,"--register",*reg])
    common = dict(sv,registry_blake3=rp,registry_pin=registered)
    matches(ro,dict(common,stage="registry",outcome="registered"),"register")
    lessons = snapshot("lessons")
    axes = snapshot("plan") + snapshot("scope") + snapshot("anchor")
    sources = snapshot("sources")
    sargs = [*reg,registered,*lessons,*axes]
    jargs = [*axes,*sources]
    sf = invoke("freeze_stable",[s,"--freeze",*sargs])
    jf = invoke("freeze_joint",[j,"--freeze",*jargs])
    shared = dict(id=jf["id"],files=[a[k] for k in ("PPIN","SPIN","HPIN")],
                  anchor_pin=a["APIN"],extension_pin=jf["extension_pin"],root=jf["root"])
    require(base.pin(shared["root"]) and base.pin(shared["extension_pin"]),
            "admission","invalid_response")
    expected = dict(common,**shared,lessons_blake3=a["LPIN"],approval=a["WPIN"],
                    goal_pin=a["G"],pair=ro["pair"],program=ro["program"],entries=ro["entries"])
    matches(sf,dict(expected,outcome="frozen",stage="support"),"freeze_stable")
    joint_goal = dict(jv,**shared,sources_blake3=a["DPIN"],facts_pin=a["FPIN"],approval=a["JPIN"])
    matches(jf,dict(joint_goal,outcome="frozen",stage="sources"),"freeze_joint")
    # These exact files have already passed the bounded native decoders.
    # No owner of an earlier registered lesson may identify either new scene.
    owners = {lesson["owner"] for e in base.decode(lessons[0].read_bytes(),"lessons")["entries"]
              for lesson in e["lessons"]}
    for side,(owner,_,_) in enumerate(base.decode(sources[0].read_bytes(),"sources")["sources"]):
        require(owner not in owners,"sources","owner_reused",site={"side":side})
        owners.add(owner)
    receipt = dict(profile=PROFILE,approval_sha256=digest,registry_pin=registered,goal_pin=a["G"],
                   stable_pin=a["WPIN"],joint_pin=a["JPIN"],facts_pin=a["FPIN"],**shared)
    if mode == "--freeze":
        return dict(receipt,outcome="frozen")

    # Preserve the submitted byte frames. Neither replay supplies an input
    # to the other. The anchor object (including the entire path) must agree.
    h,header = packet(512)
    require(header == {"profile":PROFILE,"approval_sha256":digest},"evidence","approval_mismatch")
    x,sp = packet(base.MAX)
    y,jp = packet(base.MAX)
    require(not sys.stdin.buffer.read(1), "evidence", "extra_packet")
    require(type(sp.get("anchor")) is dict and type(jp.get("facts")) is dict and
            base.encode(sp["anchor"]) == base.encode(jp["facts"].get("anchor")),
            "evidence","anchor_mismatch")
    sr = invoke("stable",[s,"--replay",*sargs,a["G"],a["WPIN"]],x)
    matches(sr, dict(expected,stage="evidence",outcome="checked_stable_support"), "stable")
    jr = invoke("joint",[j,"--replay",*jargs,a["JPIN"]],y)
    matches(jr, dict(joint_goal,stage="evidence",outcome="checked_joint",steps=sr["steps"]), "joint")
    require(all(base.pin(z["evidence_blake3"]) for z in (sr,jr)), "joint","invalid_response")
    coverage,mentions = jr["coverage"],jr["pivot_mentions"]
    require(type(coverage) is list and len(coverage)==2 and type(mentions) is list and len(mentions)==2
            and all(type(n) is int and 1<=n<=128 for n in mentions), "joint","invalid_response")
    for side in coverage:
        require(side == {"kind":"split"} or
                (side.get("kind")=="covered" and type(side["rows"]) is int and 1<=side["rows"]<=128),
                "joint","invalid_response")
    receipt.update(evidence_sha256=sha256(h+x+y).hexdigest(),
                   evidence_blake3=[sr["evidence_blake3"],jr["evidence_blake3"]],
                   coverage=coverage,pivot_mentions=mentions,contacts=jr["contacts"])
    if {"kind":"split"} in coverage:
        return dict(receipt,outcome="split")
    if mentions != [1,1]:
        return dict(receipt,outcome="ambiguous_pivot")
    return dict(receipt,outcome="checked_stable_joint",slots=sr["slots"],pivot=sr["pivot"],
                embedding=sr["embedding"],projected=sr["projected"],inserted=sr["inserted"])


def main():
    try:
        require(len(sys.argv)==8,"arguments","usage")
        with TemporaryDirectory() as tmp:
            out = check(*sys.argv[1:4],Path(sys.argv[4]),*sys.argv[5:],Path(tmp))
    except base.Unknown as err:
        out = dict(err.args[0],profile=PROFILE)
    except (RuntimeError,ValueError,TypeError,OSError,KeyError,AttributeError,IndexError):
        out = dict(profile=PROFILE,outcome="unknown",stage="consumer",reason="invalid_input_or_io")
    print(base.encode(out))
    return {"checked_stable_joint":0,"frozen":0,"unknown":1,"split":3,"ambiguous_pivot":4}[out["outcome"]]


if __name__ == "__main__":
    sys.exit(main())
