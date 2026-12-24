#!/usr/bin/env python3
"""T0230 — stdlib proof-verification ratchet.

Compare each file independently, including its mounted declarations. The
legacy manifest recorded one positive count. Only proved + tactic-checked
may satisfy that floor. New rows preserve both floors separately. A tactic
check is not an independent proof. Never count assumed, admitted, skipped
or obligation-free entries as successful verification.

Use --seed to write an initial manifest or tighten one after a clean run.
--strict adds a release check of named source goals against CLI exports.
--output records per-file verdicts and input identities even on regressions.
Exit codes: 0 pass, 1 regression, 2 harness error.
"""
import argparse
from collections import Counter
from dataclasses import asdict, dataclass
import glob
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import Optional

if __package__:
    from .check_stdlib_sources import digest_file, inventory
    from .intrinsic_declarations import tokens
else:
    from check_stdlib_sources import digest_file, inventory
    from intrinsic_declarations import tokens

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


def input_identities(binary, manifest):
    files, errors = inventory(Path(ROOT) / "core")
    if errors:
        raise ValueError("; ".join(errors))
    return {
        "verum_sha256": digest_file(Path(binary)),
        "manifest_sha256": digest_file(Path(manifest)),
        "core_sha256": hashlib.sha256(json.dumps(files, sort_keys=True).encode()).hexdigest(),
    }, {"core/" + rel: digest for rel, digest in files.items()}


def source_goals(source):
    """Inventory the top-level theorem, lemma and corollary labels used by verify."""
    if not re.search(r"\b(theorem|lemma|corollary)\b", source):
        return []
    names = []
    depth, previous = 0, ""
    for _, word in tokens(source):
        if word in ("(", "[", "{"):
            depth += 1
        elif word in (")", "]", "}"):
            depth -= 1
        elif not depth and previous in ("theorem", "lemma", "corollary") and word.isidentifier():
            names.append(f"{previous} {word}")
            word = ""
        previous = word
    return names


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


def run_one(binary, rel, timeout, export=None):
    command = [binary, "verify", rel]
    if export is not None:
        command.extend(["--export", str(export)])
    try:
        proc = subprocess.run(
            command,
            cwd=ROOT,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired:
        return Report("invalid", note=f"verifier process timed out after {timeout}s")
    return parse_report(proc)


FAILURE_STATES = ("failed", "inconclusive", "interrupted")


def evidence_states(data, report, *, include_unresolved=False):
    """Reconcile one complete CLI export with its independently printed summary."""
    rows = data["results"]
    if not isinstance(rows, list):
        raise ValueError("expected a list of verification results")
    accepted = ("proved", "tactic_checked", "no_obligations", "failed")
    # Mutation checks require a real failure and must never accept open goals.
    if include_unresolved:
        accepted += ("inconclusive", "interrupted", "assumed", "admitted", "timeout", "skipped")
    states = {}
    for row in rows:
        name, state = row["function"], row["status"]
        if not isinstance(name, str) or not name.strip() or name in states:
            raise ValueError(f"missing or duplicate declaration {name!r}")
        if state not in accepted:
            raise ValueError(f"{name} has unsupported evidence {state!r}")
        if state != "failed" and row.get("counterexample") is not None:
            raise ValueError(f"unexpected counterexample for {name}")
        states[name] = state
    # VerificationReport::num_failed counts both Failed and OpenObligation.
    # Retain the finer-grained labels in states for the per-declaration report.
    counts = Counter("failed" if state in FAILURE_STATES else state for state in states.values())
    totals = dict(proved=report.proved, tactic_checked=report.tactics, failed=report.failed,
                  no_obligations=report.without, skipped=report.skipped, timeout=report.timeout,
                  assumed=report.assumed, admitted=report.admitted)
    counts["total_functions"] = len(rows)
    totals["total_functions"] = sum(totals.values())
    for key, value in totals.items():
        if type(data[key]) is not int or data[key] != value or counts[key] != value:
            raise ValueError(f"{key} differs across JSON, rows and summary")
    return states


def failure_breakdown(total, labels):
    counts = Counter(labels)
    detail = {name: counts[name] for name in FAILURE_STATES}
    detail["unclassified"] = total - sum(detail.values())
    return detail


def strict_problems(report, export, goals):
    """A proof of another declaration cannot cover a missing or unchecked goal."""
    problems = []
    if report.status in ("invalid", "unverifiable"):
        problems.append(f"{report.status}: {report.note}")
    if report.skipped:
        problems.append(f"{report.skipped} skipped")
    if report.tactics is None:
        return problems or ["legacy summary lacks separate proof and tactic evidence"]
    try:
        states = evidence_states(json.loads(export.read_text(encoding="utf-8")), report, include_unresolved=True)
    except (KeyError, OSError, TypeError, ValueError) as error:
        return problems + [f"invalid verifier export: {error}"]
    if report.failed:
        detail = failure_breakdown(report.failed, states.values())
        problems.append(", ".join(f"{n} {state}" for state, n in detail.items() if n))
    for name in goals:
        goals[name] = states.get(name)
        if goals[name] is None:
            problems.append(f"missing verification result for {name}")
        elif goals[name] not in ("proved", "tactic_checked"):
            problems.append(f"{name} has no checked evidence ({goals[name]})")
    # Function obligations and axioms also contribute to the totals even
    # though only theorem-like labels are independently discovered in source.
    goals.update((name, state) for name, state in states.items() if state != "no_obligations")
    return problems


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


def publish(path, report):
    # Never truncate a previous report or its hard links on an interrupted write.
    with tempfile.NamedTemporaryFile("w", dir=path.parent, encoding="utf-8", delete=False) as out:
        try:
            json.dump(report, out, indent=2, ensure_ascii=False)
            out.write("\n")
            out.close()
            os.replace(out.name, path)
        finally:
            Path(out.name).unlink(missing_ok=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--bin", default=os.environ.get("VERUM_BIN", os.path.join(ROOT, "target", "release", "verum")))
    ap.add_argument("--manifest", default=DEFAULT_MANIFEST)
    ap.add_argument("--timeout", type=int, default=120)
    ap.add_argument("--seed", action="store_true", help="write the manifest from the current run")
    ap.add_argument("--strict", action="store_true", help="require clean current evidence for every source goal")
    ap.add_argument("--output", type=Path, help="write per-file results and SHA-256 identities to JSON")
    args = ap.parse_args()

    if not os.path.isfile(args.bin):
        print(f"proof-gate: verum binary not found at {args.bin} (set VERUM_BIN)", file=sys.stderr)
        return 2

    try:
        binary = os.path.abspath(args.bin)
        identities, sources = {}, {}
        if args.strict or args.output:
            if args.seed:
                raise ValueError("--seed cannot be combined with --strict or --output")
            if args.output and (args.output.suffix != ".json" or not args.output.parent.is_dir()
                                or args.output.resolve() in (Path(binary).resolve(), Path(args.manifest).resolve())):
                raise ValueError("choose a separate .json report in an existing directory")
            identities, sources = input_identities(binary, args.manifest)
        expected = {} if args.seed and not os.path.exists(args.manifest) else load_manifest(args.manifest)
        goals, problems, results = {}, {}, {}
        if args.strict:
            for rel in sorted(sources):
                names = source_goals((Path(ROOT) / rel).read_text(encoding="utf-8"))
                if names:
                    goals[rel] = dict.fromkeys(names)
                    if len(goals[rel]) != len(names):
                        problems[rel] = ["duplicate theorem, lemma or corollary label in source"]
            files = list(goals)
        else:
            files = theorem_files()
        if args.timeout <= 0 or not (files or (args.strict and expected)):
            raise ValueError("expected a positive timeout and theorem-bearing files")
        for rel in files:
            if args.strict:
                with tempfile.TemporaryDirectory(prefix="verum-proof-") as temp:
                    export = Path(temp) / "report.json"
                    results[rel] = run_one(binary, rel, args.timeout, export)
                    problems.setdefault(rel, []).extend(strict_problems(results[rel], export, goals[rel]))
            else:
                results[rel] = run_one(binary, rel, args.timeout)
        if identities and input_identities(binary, args.manifest) != (identities, sources):
            raise ValueError("verifier, manifest or source corpus changed during verification")
    except (OSError, ValueError) as error:
        print(f"proof-gate: {error}", file=sys.stderr)
        return 2

    improvements, new_files = [], []
    for rel, report in results.items():
        old = expected.get(rel)
        reason = regression(old, report)
        if reason:
            if not problems.get(rel):
                problems[rel] = [reason]
        elif old is None:
            new_files.append(rel)
        elif (report.completed > old.completed or report.failed < old.failed
              or old.status == "unverifiable" and report.status != "unverifiable"):
            improvements.append(rel)
    missing = expected.keys() - results.keys()
    for rel in sorted(missing):
        problems[rel] = ["manifest source is missing" if identities and rel not in sources
                         else "in manifest but no longer theorem-bearing"]
    regressions = [f"{rel}: {reason}" for rel in problems for reason in problems[rel]]
    breakdown = failure_breakdown(sum(r.failed for r in results.values()),
                                  (s for labels in goals.values() for s in labels.values()))
    if args.output:
        complete = not missing and all(
            row.status in ("clean", "failures") and not row.skipped
            and all(goals.get(rel, {}).values()) for rel, row in results.items()
        )
        records = []
        for rel in sorted(results.keys() | missing):
            row = results.get(rel)
            records.append({"path": rel, "sha256": sources.get(rel),
                            **(asdict(row) if row else {"status": "missing"}),
                            "failure_breakdown": failure_breakdown(row.failed, goals[rel].values())
                            if rel in goals else None,
                            "goals": goals.get(rel), "problems": problems.get(rel, [])})
        try:
            publish(args.output, {"schema": 1, "strict": args.strict, "accepted": not regressions,
                                  "complete": complete, "failure_breakdown": breakdown if args.strict else None,
                                  "verum": binary, **identities, "results": records})
        except OSError as error:
            print(f"proof-gate: {error}", file=sys.stderr)
            return 2

    rows = list(results.values())
    print(f"proof-gate: {len(rows)} files, {sum(r.status == 'unverifiable' for r in rows)} unverifiable, "
          f"{sum(r.status == 'invalid' for r in rows)} invalid runs, reported per-file sums: "
          f"{sum(r.proved for r in rows if r.tactics is None)} legacy completed, "
          f"{sum(r.proved for r in rows if r.tactics is not None)} proved, "
          f"{sum(r.tactics or 0 for r in rows)} tactic-checked, "
          f"{sum(r.assumed for r in rows)} assumed, {sum(r.admitted for r in rows)} admitted, "
          f"{sum(r.failed for r in rows)} failed, {sum(r.timeout for r in rows)} timeout, "
          f"{sum(r.skipped for r in rows)} skipped, {sum(r.without for r in rows)} without obligations")
    if args.strict:
        print("proof-gate: failed breakdown: " + ", ".join(f"{n} {k}" for k, n in breakdown.items()))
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
