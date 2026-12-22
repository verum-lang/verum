#!/usr/bin/env python3
"""T0230 — stdlib proof-verification ratchet.

Compare each file independently, including its mounted declarations. The
legacy manifest recorded one positive count. Only proved + tactic-checked
may satisfy that floor. New rows preserve both floors separately. A tactic
check is not an independent proof. Never count assumed, admitted, skipped
or obligation-free entries as successful verification.

Use --seed to write an initial manifest or tighten one after a clean run.
Exit codes: 0 pass, 1 regression, 2 harness error.
"""
import argparse
from dataclasses import dataclass
import glob
import os
import re
import subprocess
import sys
from typing import Optional

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DEFAULT_MANIFEST = os.path.join(ROOT, "scripts", "ci", "proof_gate_expectations.tsv")
LEGACY = re.compile(
    r"Summary: (?P<proved>[0-9]+) proved, (?P<failed>[0-9]+) failed, "
    r"(?P<timeout>[0-9]+) timeout, (?P<skipped>[0-9]+) skipped"
)
CURRENT = re.compile(
    r"Summary: (?P<proved>[0-9]+) proved, (?P<tactics>[0-9]+) tactic-checked, "
    r"(?P<assumed>[0-9]+) assumed, (?P<admitted>[0-9]+) admitted, "
    r"(?P<failed>[0-9]+) failed, (?P<timeout>[0-9]+) timeout, "
    r"(?P<skipped>[0-9]+) skipped, (?P<without>[0-9]+) without obligations"
)


@dataclass(frozen=True)
class Report:
    status: str
    proved: int = 0
    failed: int = 0
    tactics: Optional[int] = None
    assumed: int = 0
    admitted: int = 0
    timeout: int = 0
    skipped: int = 0
    without: int = 0
    note: str = ""

    @property
    def completed(self):
        return self.proved + (self.tactics or 0)

    def row(self, path):
        extra = "" if self.tactics is None else f"\t{self.tactics}"
        return f"{path}\t{self.status}\t{self.proved}\t{self.failed}{extra}\n"


def theorem_files():
    pat = re.compile(r"^\s*(public\s+)?(theorem|lemma|corollary)\s", re.M)
    out = []
    for f in sorted(glob.glob(os.path.join(ROOT, "core", "**", "*.vr"), recursive=True)):
        with open(f, encoding="utf-8") as source:
            if pat.search(source.read()):
                out.append(os.path.relpath(f, ROOT))
    return out


def parse_report(proc):
    # One invocation checks one source. A second or truncated summary must
    # never override the real verdict. Colors can be forced by a CI runner.
    text = re.sub(r"\x1b\[[0-9;]*m", "", proc.stdout + "\n" + proc.stderr)
    summaries = [line.strip() for line in text.splitlines() if line.strip().startswith("Summary:")]
    if not summaries:
        error = next((s.strip() for s in text.splitlines() if s.strip().startswith("error:")), "")
        # Some historical standalone sources fail before any obligations are collected.
        status = "unverifiable" if proc.returncode in (101, 105) and error else "invalid"
        return Report(status, note=f"exit {proc.returncode}, {error[:160] or 'no summary'}")
    match = CURRENT.fullmatch(summaries[0]) or LEGACY.fullmatch(summaries[0])
    if not match or len(summaries) != 1:
        return Report("invalid", note="malformed or multiple verification summaries")
    counts = {key: int(value) for key, value in match.groupdict().items()}
    failed = counts["failed"]
    # CliError::VerificationFailed (105) is expected for a completed run
    # with failed goals. Unexpected exits or signals invalidate its counts.
    reason = ""
    if counts["timeout"] or counts.get("assumed") or counts.get("admitted"):
        reason = summaries[0]
    elif proc.returncode and not (proc.returncode == 105 and failed):
        reason = f"unexpected verifier exit {proc.returncode}"
    elif not (counts["proved"] or counts.get("tactics") or failed):
        reason = "no checked or failed obligations"
    status = "invalid" if reason else ("failures" if failed else "clean")
    return Report(status, **counts, note=reason)


def run_one(binary, rel, timeout):
    try:
        proc = subprocess.run(
            [binary, "verify", rel],
            cwd=ROOT,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired:
        return Report("invalid", note=f"verifier process timed out after {timeout}s")
    return parse_report(proc)


def load_manifest(path):
    rows = {}
    with open(path, encoding="utf-8") as manifest:
        for line in manifest:
            if not line.strip() or line.startswith("#"):
                continue
            rel, status, proved, failed, *extra = line.rstrip("\n").split("\t")
            if (rel in rows or status not in ("clean", "failures", "unverifiable")
                    or len(extra) > 1 or not all(n.isdecimal() for n in (proved, failed, *extra))):
                raise ValueError(f"invalid or duplicate proof manifest row: {rel}")
            rows[rel] = Report(status, int(proved), int(failed), int(extra[0]) if extra else None)
    return rows


def regression(old, new):
    if new.status == "invalid":
        return new.note
    if new.status == "unverifiable":
        if old is None or old.status != "unverifiable":
            return f"unverifiable ({new.note})"
        return None
    if old is None:
        return f"new file has {new.failed} failed obligations" if new.failed else None
    if old.status == "unverifiable":
        return None
    if (old.status == "clean" and new.status != "clean") or new.failed > old.failed:
        return f"failed count rose {old.failed} → {new.failed}"
    if old.tactics is None:
        if new.completed < old.proved:
            return f"legacy completed count fell {old.proved} → {new.completed}"
    elif new.tactics is None:
        return "legacy verifier cannot establish the separate proof and tactic floors"
    elif new.proved < old.proved or new.tactics < old.tactics:
        return (f"positive count fell (proved {old.proved} → {new.proved}, "
                f"tactic-checked {old.tactics} → {new.tactics})")
    return None


def seed(path, results):
    # Keep recorded exceptions to the historical ratchet when tightening it.
    notes = []
    if os.path.exists(path):
        with open(path, encoding="utf-8") as manifest:
            notes = [s for s in manifest if s.startswith("#") and not s.startswith(("# T0230 ", "# file\t"))]
    with open(path, "w", encoding="utf-8") as manifest:
        manifest.writelines(notes)
        manifest.write("# T0230 stdlib proof-gate ratchet manifest — regenerate with proof_gate.py --seed\n")
        manifest.write("# file\tstatus\tproved\tfailed\ttactic-checked (omitted for legacy counts)\n")
        for rel in sorted(results):
            manifest.write(results[rel].row(rel))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--bin", default=os.environ.get("VERUM_BIN", os.path.join(ROOT, "target", "release", "verum")))
    ap.add_argument("--manifest", default=DEFAULT_MANIFEST)
    ap.add_argument("--timeout", type=int, default=120)
    ap.add_argument("--seed", action="store_true", help="write the manifest from the current run")
    args = ap.parse_args()

    if not os.path.isfile(args.bin):
        print(f"proof-gate: verum binary not found at {args.bin} (set VERUM_BIN)", file=sys.stderr)
        return 2

    try:
        expected = {} if args.seed and not os.path.exists(args.manifest) else load_manifest(args.manifest)
        files = theorem_files()
        if args.timeout <= 0 or not files:
            raise ValueError("expected a positive timeout and theorem-bearing files")
        results = {rel: run_one(os.path.abspath(args.bin), rel, args.timeout) for rel in files}
    except (OSError, ValueError) as error:
        print(f"proof-gate: {error}", file=sys.stderr)
        return 2

    regressions, improvements, new_files = [], [], []
    for rel, report in results.items():
        old = expected.get(rel)
        reason = regression(old, report)
        if reason:
            regressions.append(f"{rel}: {reason}")
        elif old is None:
            new_files.append(rel)
        elif (report.completed > old.completed or report.failed < old.failed
              or old.status == "unverifiable" and report.status != "unverifiable"):
            improvements.append(rel)
    for rel in sorted(expected.keys() - results.keys()):
        regressions.append(f"{rel}: in manifest but no longer theorem-bearing")

    rows = list(results.values())
    print(f"proof-gate: {len(rows)} files, {sum(r.status == 'unverifiable' for r in rows)} unverifiable, "
          f"{sum(r.status == 'invalid' for r in rows)} invalid runs, reported per-file sums: "
          f"{sum(r.proved for r in rows if r.tactics is None)} legacy completed, "
          f"{sum(r.proved for r in rows if r.tactics is not None)} proved, "
          f"{sum(r.tactics or 0 for r in rows)} tactic-checked, "
          f"{sum(r.assumed for r in rows)} assumed, {sum(r.admitted for r in rows)} admitted, "
          f"{sum(r.failed for r in rows)} failed, {sum(r.timeout for r in rows)} timeout, "
          f"{sum(r.skipped for r in rows)} skipped, {sum(r.without for r in rows)} without obligations")
    if regressions:
        print("proof-gate: REGRESSIONS:", file=sys.stderr)
        for r in regressions:
            print(f"  ✗ {r}", file=sys.stderr)
        return 1
    if args.seed:
        try:
            seed(args.manifest, results)
        except OSError as error:
            print(f"proof-gate: {error}", file=sys.stderr)
            return 2
        print(f"proof-gate: seeded {len(results)} rows into {args.manifest}")
        return 0
    if new_files:
        print(f"proof-gate: {len(new_files)} NEW theorem-bearing file(s) — add via --seed: " + ", ".join(new_files))
    if improvements:
        print(f"proof-gate: {len(improvements)} improvement(s) — tighten the ratchet with --seed: " + ", ".join(improvements))
    print("proof-gate: OK (ratchet holds)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
