#!/usr/bin/env python3
"""Run Verum's early source checks independently of the compiled archive.

Exit 0 for a complete clean scan, 1 for verified diagnostic failures, and 2
for incomplete evidence. A source file is not an archive member.
"""

import argparse
from collections import Counter
import hashlib
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ERROR = re.compile(r"^error(?:<([A-Za-z0-9_-]+)>)?:[ \t]*(.*)$", re.MULTILINE)
SUMMARY = re.compile(r"compilation failed with ([0-9]{1,9}) errors?")
LEGACY = re.compile(r"\[ATS-V (ATS-V-AP-[0-9]+)\] ")
# Release 34 renders a single diagnostic per code and module. Only trust
# the CLI's numeric envelope, never the list of examples following it.
GROUP = {
    "ATS-V-AP-041": "vacuous or tautological contract(s)",
    "ATS-V-AP-043": "bare-bool witness field(s)",
}


def digest_file(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def inventory(root):
    files, errors = {}, []

    def failed(exc):
        errors.append(str(exc))

    for directory, dirs, names in os.walk(root, onerror=failed):
        for name in dirs:
            child = Path(directory, name)
            if child.is_symlink():
                errors.append(f"cannot establish coverage of directory link {child}")
        for name in names:
            if not name.endswith(".vr"):
                continue
            path = Path(directory, name)
            relative = path.relative_to(root).as_posix()
            try:
                if not path.is_file():
                    raise OSError(f"not a regular source file: {path}")
                files[relative] = digest_file(path)
            except OSError as exc:
                files[relative] = None
                failed(exc)
    if not files:
        errors.append(f"no .vr sources discovered in {root}")
    return files, errors


def classify(path, rc, output):
    result = {"status": "process_error", "exit_code": rc}
    if rc < 0:
        return {"status": "signal", "signal": -rc}
    matches = list(ERROR.finditer(output))
    if rc == 0:
        if not matches and any(line.strip().startswith(f"Finished parsing {path} in ")
                               for line in output.splitlines()):
            return {"status": "passed", "exit_code": 0}
        result["status"] = "invalid_output"
    elif rc == 101 and not re.search(r"^(?:thread .* )?panicked at ", output, re.MULTILINE):
        diagnostics = []
        expected = None
        for i, match in enumerate(matches):
            code, message = match.groups()
            summary = SUMMARY.fullmatch(message)
            if summary and not code:
                if expected is not None or i + 1 != len(matches):
                    break
                expected = int(summary[1])
                continue
            count = 1
            legacy = LEGACY.match(message)
            if not code and legacy:
                code = legacy[1]
                if code in GROUP:
                    envelope = message.partition("): ")[2]
                    group = re.match(r"([1-9][0-9]{0,8}) " + re.escape(GROUP[code]), envelope)
                    if not group:
                        break
                    count = int(group[1])
            item = {"code": code, "count": count, "message": message[:300]}
            end = matches[i + 1].start() if i + 1 < len(matches) else len(output)
            details = output[match.end():end]
            site = re.search(r"^[ \t]*--> (.*):([0-9]{1,10}):([0-9]{1,10})[ \t]*$",
                             details, re.MULTILINE)
            if site:
                item.update(file=site[1], line=int(site[2]), column=int(site[3]))
            hints = re.findall(r"^[ \t]*help: (.+)$", details, re.MULTILINE)
            if hints:
                item["help"] = [hint[:600] for hint in hints[:4]]
            docs = re.search(r"^[ \t]*note: docs: (https://verum-lang\.org/docs/\S+)$",
                             details, re.MULTILINE)
            if docs:
                item["documentation"] = docs[1]
            if not code and not site:
                break
            diagnostics.append(item)
        else:
            if diagnostics and expected in (None, len(diagnostics)):
                return {"status": "diagnostic", "exit_code": rc, "diagnostics": diagnostics}
        if matches:
            result["status"] = "invalid_output"
    result["detail"] = output if len(output) <= 700 else output[:350] + "…" + output[-350:]
    return result


def check(binary, path, timeout):
    try:
        proc = subprocess.run([binary, "check", "--parse-only", "--color", "never", str(path)],
                              stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, timeout=timeout, check=False)
        return classify(path, proc.returncode, proc.stdout.decode("utf-8"))
    except subprocess.TimeoutExpired:
        return {"status": "timeout", "timeout_seconds": timeout}
    except (OSError, UnicodeError) as exc:
        return {"status": "process_error", "detail": str(exc)}


def scan(binary, root, timeout):
    files, errors = inventory(root)
    try:
        identity = digest_file(binary) if binary.is_file() else None
    except OSError as exc:
        identity = None
        errors.append(str(exc))
    if identity is None:
        errors.append(f"cannot identify Verum executable: {binary}")
    results = []
    codes, statuses = Counter(), Counter()
    for name, digest in sorted(files.items()):
        if digest is None:
            outcome = {"status": "unreadable"}
        elif identity is None:
            outcome = {"status": "not_run"}
        else:
            outcome = check(binary, root / name, timeout)
        results.append({"path": name, "sha256": digest, **outcome})
        statuses[outcome["status"]] += 1
        for diagnostic in outcome.get("diagnostics", []):
            codes[diagnostic["code"] or "uncoded"] += diagnostic["count"]
        if len(results) % 250 == 0:
            print(f"Checked {len(results)}/{len(files)} source files", file=sys.stderr)
    try:
        if identity is not None and (not binary.is_file() or digest_file(binary) != identity):
            errors.append("Verum executable changed during the scan")
    except OSError as exc:
        errors.append(str(exc))
    after, problems = inventory(root)
    errors.extend(problems)
    if files != after:
        errors.append("source inventory or content changed during the scan")
    complete = not errors and statuses["passed"] + statuses["diagnostic"] == len(files)
    return {
        "schema": 1, "source_root": str(root), "verum": str(binary),
        "verum_sha256": identity, "source_files": len(files), "archive_modules": None,
        "complete": complete, "statuses": dict(statuses),
        "diagnostic_counts": dict(sorted(codes.items())),
        "errors": sorted(set(errors)), "results": results,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verum", type=Path, required=True, help="built Verum executable")
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[2] / "core")
    parser.add_argument("--timeout", type=float, default=30, help="seconds per file")
    parser.add_argument("--output", type=Path, help="JSON path (default: stdout)")
    args = parser.parse_args()
    if not math.isfinite(args.timeout) or args.timeout <= 0:
        parser.error("--timeout must be finite and positive")
    if args.output and (args.output.suffix != ".json" or not args.output.parent.is_dir()
                        or args.output.resolve() == args.verum.resolve()):
        parser.error("--output must be a .json file in an existing directory")
    report = scan(args.verum.resolve(), args.root.resolve(), args.timeout)
    data = json.dumps(report, ensure_ascii=True, indent=2) + "\n"
    if args.output:
        try:
            with tempfile.TemporaryDirectory(dir=args.output.parent) as staging:
                staged = Path(staging) / "report.json"
                staged.write_text(data, encoding="utf-8")
                os.replace(staged, args.output)
        except OSError as exc:
            parser.error(f"cannot write report: {exc}")
    else:
        sys.stdout.write(data)
    print(f"Sources: {report['source_files']} .vr files, {report['statuses']}, "
          f"complete={report['complete']}. Archive modules not measured.", file=sys.stderr)
    print(f"Diagnostic counts: {report['diagnostic_counts']}", file=sys.stderr)
    for error in report["errors"]:
        print(error, file=sys.stderr)
    if not report["complete"]:
        return 2
    return int(bool(report["statuses"].get("diagnostic")))


if __name__ == "__main__":
    sys.exit(main())
