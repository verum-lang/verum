"""Check the complete synthetic paid-domain corpus. No generation or writes."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess


def need(ok, message):
    if not ok:
        raise ValueError(message)


def unique(pairs):
    obj = dict(pairs)
    need(len(obj) == len(pairs), "duplicate JSON key")
    return obj


def decode(data):
    return json.loads(data.decode("utf-8"), object_pairs_hook=unique,
                      parse_constant=lambda s: need(False, s))


def encode(value):
    return json.dumps(value, sort_keys=True, ensure_ascii=False, allow_nan=False,
                      separators=(",", ":")).encode()


def equal(got, expected, label):
    # Preserve JSON type distinctions including false versus integer zero.
    need(encode(got) == encode(expected), f"{label}: {got!r} != {expected!r}")


def unknown(stage, reason):
    return dict(outcome="unknown", stage=stage, reason=reason)


def measured(signal_index, start, end, kept):
    return dict(outcome="measured", survivors=kept,
                prediction_status="consistent" if kept else "all_refuted",
                sites=[dict(index=signal_index, start=start, end=end)])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("binary", type=Path)
    ap.add_argument("vectors", type=Path)
    ap.add_argument("blake3_js", type=Path)
    ap.add_argument("--sha256")
    args = ap.parse_args()
    binary = args.binary.resolve(strict=True)
    sha = hashlib.sha256(binary.read_bytes()).hexdigest()
    need(args.sha256 is None or sha == args.sha256, "binary SHA-256 mismatch")
    root = args.vectors
    manifest = decode((root / "expected.json").read_bytes())
    unmeasured = dict(outcome="unmeasured", basis="no_copy", prediction_status="unchanged")
    oracle = {
        "hold-exclamation": measured(3, 22, 28, []), "hold-question": unmeasured,
        "sol": measured(1, 5, 8, [0]), "excluded-word": unmeasured,
        "wrong-cut": unknown("prior", "prefix_end_mismatch"),
        "wrong-support": unknown("prior", "invalid_support"),
        "wrong-order": unknown("prior", "invalid_roster"),
        "another-site": unknown("prior", "unsupported"),
        "wrong-link": unknown("approval", "prior_link_mismatch"),
        "shifted-reply": unknown("evidence", "observation_mismatch"),
        "moved-into-fact": unknown("evidence", "observation_mismatch"),
    }
    for name in ("omitted-copy", "shifted-copy", "include-question", "include-later", "question-key"):
        oracle[name] = unknown("prior", "invalid_inventory")
    need(set(manifest) == set(oracle), "missing or unexpected trial")
    files = {root / name / f: (root / name / f).read_bytes()
             for name in oracle for f in ("P.json", "A.json", "SOURCE", "E.json")}
    script = """
      import { readFileSync } from 'node:fs';
      const {blake3} = await import(process.argv[1]);
      const hashes = JSON.parse(readFileSync(0, 'utf8')).map(
        s => Buffer.from(blake3(Buffer.from(s, 'hex'))).toString('hex'));
      process.stdout.write(JSON.stringify(hashes));
    """
    hashes = decode(subprocess.check_output(
        ["node", "--input-type=module", "-e", script, args.blake3_js.resolve(strict=True).as_uri()],
        input=encode([b.hex() for b in files.values()]), timeout=15))
    digest = dict(zip(files, hashes, strict=True))
    need(all(re.fullmatch("[0-9a-f]{64}", h) for h in hashes), "malformed BLAKE3 output")
    p = root / "hold-exclamation" / "P.json"
    initial = decode(files[p])
    identity = dict(profile="verum-paid-reader-domain/1", checker=initial["checker"])
    need(re.fullmatch("[0-9a-f]{64}", identity["checker"]), "bad checker")
    calls = []

    def check(label, argv, expected, data=b""):
        proc = subprocess.run([binary, *argv], input=data, capture_output=True, timeout=10)
        rc = int(expected.get("outcome") == "unknown")
        need(proc.returncode == rc and not proc.stderr, f"{label}: rc={proc.returncode}, {proc.stderr!r}")
        need(proc.stdout.endswith(b"\n") and proc.stdout.count(b"\n") == 1, label + ": bad framing")
        equal(decode(proc.stdout), expected, label)
        calls.append(dict(label=label, rc=rc, stdout_sha256=hashlib.sha256(proc.stdout).hexdigest()))

    check("identity", ["--identity"], identity)
    base = dict(**identity, decision=None, execution="not_checked", payment="not_checked")
    for name, outcome in oracle.items():
        folder = root / name
        p, a, s, e = [folder / f for f in ("P.json", "A.json", "SOURCE", "E.json")]
        prior, approval = decode(files[p]), decode(files[a])
        for doc in (prior, approval):
            equal({k: doc[k] for k in identity}, identity, name + "/identity")
        for file, pin in ((p, "PPIN"), (a, "PIN")):
            equal((folder / pin).read_bytes().decode("ascii"), digest[file] + "\n", name + "/" + pin)
        equal(approval["suffix"]["source_blake3"], digest[s], name + "/source")
        early = outcome.get("stage") == "prior"
        freeze = outcome if early else {"outcome": "frozen"}
        equal(manifest[name], dict(prior_blake3=digest[p], approval_blake3=digest[a],
                                   freeze=freeze, replay=outcome), name + "/manifest")
        response = dict(base, prior_blake3=digest[p], stage="prior")
        if not early:
            response.update(prefix_end=prior["prefix_end"], copies=len(prior["copies"]),
                            predictions=len(prior["predictions"]))
        if name == "wrong-support":
            response["prediction"] = 0
        check(name + "/freeze", ["--freeze", p, digest[p]], response | freeze)
        if not early:
            response.update(stage="approval", approval_blake3=digest[a])
            if outcome.get("stage") != "approval":
                response.update(stage="evidence", source_blake3=digest[s], evidence_blake3=digest[e])
        if outcome["outcome"] != "unknown":
            response.update(source_binding="checked", projection="checked")
        if outcome["outcome"] == "measured":
            response["signal"] = '["sol"]' if name == "sol" else '["meadow"]'
        check(name + "/replay", ["--replay", p, digest[p], a, digest[a], s], response | outcome, files[e])

    # Substitute individually valid inputs under the original external pins.
    p, a, s, e = [root / "hold-exclamation" / f for f in ("P.json", "A.json", "SOURCE", "E.json")]
    q, b, t = [root / "hold-question" / f for f in ("P.json", "A.json", "SOURCE")]
    need(all(digest[x] != digest[y] for x, y in [(p, q), (a, b), (s, t)]), "identical substitution")
    swapped = dict(base, prior_blake3=digest[q]) | unknown("prior", "prior_mismatch")
    check("swap/P-freeze", ["--freeze", q, digest[p]], swapped)
    check("swap/P-replay", ["--replay", q, digest[p], a, digest[a], s], swapped, files[e])
    fixed = dict(base, prior_blake3=digest[p], prefix_end=29, copies=4, predictions=2)
    check("swap/A", ["--replay", p, digest[p], b, digest[a], s],
          dict(fixed, approval_blake3=digest[b]) | unknown("approval", "approval_mismatch"), files[e])
    check("swap/SOURCE", ["--replay", p, digest[p], a, digest[a], t],
          dict(fixed, approval_blake3=digest[a], source_blake3=digest[t]) |
          unknown("source", "source_mismatch"), files[e])
    need(len(calls) == 37 and hashlib.sha256(binary.read_bytes()).hexdigest() == sha, "changed binary or coverage")
    print(encode(dict(**identity, binary_sha256=sha, cases=len(oracle), calls=calls)).decode())


if __name__ == "__main__":
    main()
