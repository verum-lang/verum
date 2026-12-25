"""Compile one real Verum application per SDK profile. No linker or device is assumed."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from check_llvm_sdk import PROBES, matches_target

SOURCE = "public fn main() -> Int { 42 }\n"


def command(binary, profile, source, output, *, strict_release=False):
    mode = "--emit-asm" if profile.kind in ("ptx", "xcore") else "--emit-obj"
    args = [str(binary), "build", str(source), "--target", profile.triple, mode, "-o", str(output)]
    if profile.cpu:
        args.extend(["--target-cpu", profile.cpu])
    if profile.features:
        args.append("--target-features=" + profile.features)
    if strict_release:
        args.extend(["--release", "--strict-codegen"])
    return args


def check(binary, profile, root, timeout, *, strict_release=False):
    source = root / "application.vr"
    source.write_text(SOURCE, encoding="utf-8")
    output = root / "artifact"
    args = command(binary, profile, source, output, strict_release=strict_release)
    row = dict(profile=vars(profile), args=args, passed=False)
    try:
        result = subprocess.run(args, cwd=root, timeout=timeout, capture_output=True)
        row["status"] = result.returncode
        if result.returncode:
            row["error"] = (result.stdout + result.stderr)[-4096:].decode(errors="replace")
        else:
            data = output.read_bytes()
            row.update(size=len(data), sha256=hashlib.sha256(data).hexdigest())
            if matches_target(profile, data, symbol=b"verum_main"):
                row["passed"] = True
            else:
                row["error"] = "missing verum_main or incorrect target artifact"
    except (OSError, subprocess.TimeoutExpired, ValueError) as exc:
        row["error"] = str(exc)
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verum", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True, help="JSON report including failures")
    parser.add_argument("--timeout", type=int, default=180, help="seconds per target")
    parser.add_argument("--strict-release", action="store_true",
                        help="use release optimization and reject lenient codegen skips")
    opts = parser.parse_args()
    binary = opts.verum.resolve(strict=True)
    if binary == opts.output.resolve() or (opts.output.exists() and binary.samefile(opts.output)):
        parser.error("the report must be separate from the Verum executable")
    with binary.open("rb") as stream:
        identity = hashlib.file_digest(stream, "sha256").hexdigest()
    rows = []
    report = dict(binary=str(binary), sha256=identity, source=SOURCE, profiles=rows,
                  strict_release=opts.strict_release, expected=len(PROBES), complete=False)

    def save():
        opts.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    save()
    for target in PROBES:
        # No prior artifact can satisfy another target's check.
        with tempfile.TemporaryDirectory(prefix="verum-target-") as tmp:
            row = check(binary, target, Path(tmp), opts.timeout, strict_release=opts.strict_release)
        rows.append(row)
        save()
        status = "pass" if row["passed"] else "FAIL"
        print(status, target.triple, target.cpu, target.features, flush=True)
    passed = sum(row["passed"] for row in rows)
    with binary.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != identity:
            raise SystemExit("Verum executable changed during validation")
    report.update(complete=bool(rows) and len(rows) == len(PROBES), passed=passed)
    save()
    print(f"{passed}/{len(rows)} Verum emission profiles passed")
    return int(not report["complete"] or passed != len(rows))


if __name__ == "__main__":
    raise SystemExit(main())
