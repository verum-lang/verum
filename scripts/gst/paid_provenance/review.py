"""Compare complete responses to the independently captured GST inventory."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client", type=Path)
    cli.add_argument("vectors", type=Path)
    cli.add_argument("--sha256", required=True)
    cli.add_argument("--checker", required=True)
    args = cli.parse_args()
    client = args.client.resolve()
    if sha256(client.read_bytes()).hexdigest() != args.sha256:
        raise SystemExit("client mismatch")
    ident = subprocess.run([client, "--identity"], check=True, capture_output=True, timeout=10)
    header = dict(profile="verum-paid-contact-provenance/1", checker=args.checker)
    if ident.stderr or json.loads(ident.stdout) != header:
        raise SystemExit("identity mismatch")
    manifest = json.loads((args.vectors / "expected.json").read_bytes())
    if set(manifest) != {p.name for p in args.vectors.iterdir() if p.is_dir()}:
        raise SystemExit("inventory mismatch")
    if not {"two", "before", "after", "unreachable", "moved", "partial"} <= set(manifest):
        raise SystemExit("missing control")
    results = {}
    for name, goal in manifest.items():
        root = args.vectors / name
        ppin = (root / "PPIN").read_text().strip()
        rule_pin = (root / "RULES_PIN").read_text().strip()
        output = subprocess.run(
            [client, "--replay", root / "P.json", ppin, rule_pin],
            input=(root / "RULES.json").read_bytes(), capture_output=True, timeout=10,
        )
        answer = json.loads(output.stdout)
        if (output.stderr or output.returncode != goal["rc"] or answer != goal["expected"]
                or answer != json.loads((root / "expected.json").read_bytes())):
            raise SystemExit(f"{name} differs from expected receipt {answer!r}")
        results[name] = dict(rc=output.returncode, ppin=ppin, rules_pin=rule_pin,
                             sha256=sha256(output.stdout).hexdigest(), response=answer)
    moved, original = results["moved"], results["two"]
    if (moved["ppin"] == original["ppin"] or moved["rules_pin"] != original["rules_pin"]
            or moved["response"].get("reason") != "support_mismatch"):
        raise SystemExit("inconsistent address substitution control")
    print(json.dumps(dict(header, binary_sha256=args.sha256, calls=results), sort_keys=True))


if __name__ == "__main__":
    main()
