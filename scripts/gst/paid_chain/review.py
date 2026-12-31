"""Check an independent two-publication capture and reject malformed continuations."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def require(ok, detail):
    if not ok:
        raise SystemExit(f"paid-chain review failed for {detail}")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("binary", type=Path)
    cli.add_argument("synthetic", type=Path)
    cli.add_argument("external", type=Path)
    cli.add_argument("--sha256", required=True)
    cli.add_argument("--checker", required=True)
    args = cli.parse_args()
    exe = args.binary.resolve()
    require(digest(exe.read_bytes()) == args.sha256, "client pin")
    identity = dict(profile="verum-paid-chain/1", checker=args.checker)
    check = subprocess.run([exe, "--identity"], capture_output=True, timeout=10, check=True)
    require(not check.stderr and json.loads(check.stdout) == identity, "identity")
    results = {}
    parts = ("plan", "first", "one", "second", "two")

    def load(root, name):
        return {k: ((root if k == "plan" else root/name) / (k+".json")).read_bytes()
                for k in parts}

    def run(label, frames, expected, stale=None, stage="verify"):
        pins = {k+"_sha256": digest(v) for k, v in frames.items()}
        argv = [exe, "--replay"]
        with tempfile.TemporaryDirectory() as tmp:
            for k in parts:
                if k != "two":
                    path = Path(tmp) / (k+".json")
                    path.write_bytes(frames[k])
                    argv.append(path)
                argv.append("0"*64 if stale == k else pins[k+"_sha256"])
            p = subprocess.run(argv, input=frames["two"], timeout=10, capture_output=True)
        reply = json.loads(p.stdout)
        accepted = "reason" not in expected
        target = dict(identity, stage=stage, decision=None, execution="not_checked",
                      projection="not_checked", payment="not_checked",
                      outcome="matched" if accepted else "unknown",
                      completion="recorded" if accepted else "unknown")
        for k in parts:
            if k == stage and expected.get("reason") == "resource_exhausted":
                target[k+"_sha256"] = None
                break
            target[k+"_sha256"] = pins[k+"_sha256"]
            if k == stage:
                break
            if k in ("one", "two"):
                target[k+"_kind"] = json.loads(frames[k])["kind"]
        target.update(expected)
        require(not p.stderr and p.returncode == int(not accepted) and reply == target,
                (label, p.returncode, p.stderr, reply, target))
        require(label not in results, label)
        results[label] = dict(rc=p.returncode, receipt_sha256=digest(p.stdout), **reply)

    for root, title, names in [
        (args.synthetic, "synthetic", ("upper", "lower", "interrupted", "first-loss",
                                      "first-empty", "second-loss", "second-empty", "refuted")),
        (args.external, "external", ("upper", "lower", "controls/raw", "controls/splice",
                                    "controls/order", "controls/local", "controls/global")),
    ]:
        for name in names:
            frames = load(root, name)
            expected = json.loads((root/name/"expected.json").read_bytes())
            if name == "interrupted":
                expected.update(reason="interrupted", step=1)
            if title == "external":
                approved = json.loads((root/name/"pins.json").read_bytes())
                require(approved == {k+"_sha256": digest(v) for k, v in frames.items()}, name)
            run(title+"/"+name, frames, expected)

    base = load(args.external, "upper")
    for k in parts:
        run("stale/"+k, base, dict(reason="input_mismatch"), stale=k, stage=k)
    for label, part, change, why, step in [
        ("first-interrupted", "one", dict(kind="interrupted"), "interrupted_prefix", 0),
        ("second-repeated", "second", dict(probe="p0"), "selection_mismatch", 1),
        ("second-session", "second", dict(session="a"*64), "session_mismatch", 1),
        ("second-subset", "second", dict(predictions=[]), "roster_mismatch", 1),
        ("second-loss", "two", dict(kind="loss"), "receipt_mismatch", 1),
        ("bad-local-order", "two", dict(survivors=[2, 1]), "survivors_mismatch", 1),
        ("duplicate-local", "two", dict(survivors=[1, 1]), "survivors_mismatch", 1),
        ("invalid-budget", "plan", dict(budget=2**53), "invalid_plan", None),
    ]:
        doc = json.loads(base[part])
        if "kind" in change:
            doc = {} if part == "one" else dict(observed=doc["observed"])
        doc.update(change)
        want = dict(reason=why)
        if step is not None:
            want["step"] = step
        run(label, dict(base, **{part: json.dumps(doc).encode()}), want)
    for label, data in [
        ("missing", b""), ("truncated", base["two"][:-1]),
        ("duplicate", b'{"kind":"measured",'+base["two"][1:]),
        ("null", b'{"kind":"interrupted","reply":null}'),
        ("unknown-field", b'{"kind":"interrupted","paid":true}'),
        ("oversize", b" "*(2**20+1)),
    ]:
        reason = "resource_exhausted" if label == "oversize" else "malformed"
        run(label, dict(base, two=data), dict(reason=reason), stage="two")
    print(json.dumps(dict(identity, binary_sha256=args.sha256, calls=results), sort_keys=True))


if __name__ == "__main__":
    main()
