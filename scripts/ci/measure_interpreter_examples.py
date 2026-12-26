#!/usr/bin/env python3
"""Measure three repository scripts in separate cold homes and repeat each from VBC.

Run with --verum PATH --work-dir DIR and capture stdout as JSON. Use a trusted
binary and checkout. Examples are copied into the work directory before execution.
"""
import argparse
import hashlib
import json
from pathlib import Path
import platform
import sys
import tempfile

from measure_interpreter_workloads import workload
from measure_script_runtime import digest

ROOT = Path(__file__).resolve().parents[2]

# Reviewed output, never learned from the binary under measurement. For the
# flex layout the middle pane gets 80 - 10 - 15 - 2 gaps = 53 columns.
EXAMPLES = {
    "vcs/specs/L2-standard/compress/raw_decode.vr": b"raw decode: ok\n",
    "vcs/specs/L0-critical/vbc/e2e/290_interp_interpreter.vr": b"[OK] 290_interp_interpreter\n",
    "examples/term_compose_demo.vr": b"""sum of min widths: 45 (expected 45)
checked_width(80) = 160
rect 80x24  right=80  bottom=24
flex layout (80-col row, gap=1):
  toolbar  x=0  w=10  h=24
  main  x=11  w=53  h=24
  sidebar  x=65  w=15  h=24
total covered cells: 78  (target 78 = 80 - 2 gaps)
term_compose_demo: OK
""",
}


def measure(args):
    exe = args.verum.resolve(strict=True)
    report = dict(schema="verum.interpreter-examples/1", host=platform.platform(),
                  executable=str(exe), bytes=exe.stat().st_size, sha256=digest(exe),
                  repeats=args.repeats, timeout_s=args.timeout, workloads=[])
    with tempfile.TemporaryDirectory(prefix="verum-examples-", dir=args.work_dir) as directory:
        answer = Path(directory) / "expected.stdout"
        for source, expected in EXAMPLES.items():
            answer.write_bytes(expected)
            options = argparse.Namespace(input=ROOT / source, stdout=answer, work_dir=directory,
                                         repeats=args.repeats, timeout=args.timeout, project_cache=False)
            result = workload(exe, options, project=False)
            # inputs contains the digest of the actual staged bytes.
            result.update(source=source, expected_sha256=hashlib.sha256(expected).hexdigest())
            report["workloads"].append(result)
    if digest(exe) != report["sha256"]:
        raise OSError(f"executable changed during measurement: {exe}")
    return report


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verum", required=True, type=Path)
    parser.add_argument("--work-dir", required=True, type=Path)
    parser.add_argument("--repeats", type=int, default=2)
    parser.add_argument("--timeout", type=int, default=180)
    args = parser.parse_args(argv)
    if min(args.repeats, args.timeout) < 1:
        parser.error("repeats and timeout must be positive")
    try:
        report = measure(args)
    except OSError as error:
        print(f"cannot measure examples: {error}", file=sys.stderr)
        return 2
    print(json.dumps(report, indent=2, allow_nan=False))
    failed = False
    for result in report["workloads"]:
        for sample in result["samples"]:
            if sample["ok"]:
                continue
            failed = True
            reason = (f"timeout after {sample['timeout_s']} s" if "timeout_s" in sample
                      else f"exit {sample['rc']}, expected {sample['expected_route']} and exact stdout")
            print(f"{result['source']} ({sample['phase']}): {reason}", file=sys.stderr)
            if sample.get("stderr"):
                print(sample["stderr"], file=sys.stderr)
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
