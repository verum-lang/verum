"""Refresh a local, offline comparison only after all four runs pass.

Example (point --verum at the qualified package, not a shared target):
    python3 -B scripts/ci/report_project_hosts.py --verum /path/to/verum \
        --work-dir /path/to/scratch --output /path/to/comparison.html

The HTML file is the latest complete snapshot. Sibling history directories
hold the exact inputs and results. No timer, server or database is required.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import math
from pathlib import Path
import re
import shutil
import sys
import tempfile

import compare_project_hosts as project

ENGINES = ("verum", "python", "node_jitless", "node", "bun", "deno")
METRICS = ("cpu_ms", "process_ms", "first_stdout_ms", "peak_rss_bytes")
# Reverse call order for the second size to avoid always running inline last.
MATRIX = ((4096, False), (4096, True), (16, True), (16, False))


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def snapshot(reports, measured):
    """Validate executable identity, workload, route, outputs and complete phases."""
    require(set(reports) == set(MATRIX), "incomplete comparison")
    platform = reports[MATRIX[0]]["host"]
    repeats = len(reports[MATRIX[0]]["hosts"]["verum"]["samples"]) - 3
    require(repeats > 0, "missing warm samples")
    phases = ["clean"] + ["repeat"] * repeats + ["edit", "repeat-edit"]
    results, answers = {}, {}
    for size, inline in MATRIX:
        report = reports[size, inline]
        require(report["schema"] == "verum.project-hosts/1" and report["host"] == platform
                and report["channels"] == report["modules"] == 96 and report["stages"] == 24
                and report["samples"] == size and report["inline_stages"] is inline
                and report["stage_evaluations"] == 96 * 24 * size, "different workload")
        require(set(report["hosts"]) == set(ENGINES), "missing or unexpected host")
        expected = report["expected_stdout"]
        require(len(expected) == 2 and expected[0] != expected[1]
                and answers.setdefault(size, expected) == expected, "inconsistent oracle")
        key = str(size) + ("inline" if inline else "call")
        for name in ENGINES:
            host = report["hosts"][name]
            version, digest = host["version"], host["sha256"]
            require(version and re.fullmatch("[0-9a-f]{64}", digest), "invalid host identity")
            data = results.setdefault(name, dict(version=version, sha256=digest))
            require((version, digest) == (data["version"], data["sha256"]), "changed executable")
            if name == "node_jitless":
                js = report["hosts"]["node"]
                require(all(js[k] == host[k] for k in ("inputs", "edit", "version", "sha256"))
                        and host["command"][1:] == ["--jitless", "main.mjs"]
                        and js["command"][1:] == ["main.mjs"], "unmatched Node control")
            require([s["phase"] for s in host["samples"]] == phases, "incomplete phases")
            data[key] = []
            for row in host["samples"]:
                phase = row["phase"]
                answer = expected[phase in ("edit", "repeat-edit")]
                require(row["ok"] is True and row["rc"] == 0, "failed sample")
                if name == "verum":
                    route = "ProjectCachedVbc" if phase.startswith("repeat") else "ProjectInterpreter"
                    require(row["route"] == route and
                            row["stdout_sha256"] == hashlib.sha256(answer.encode()).hexdigest(),
                            "wrong Verum route or result")
                else:
                    require(row["stdout"] == answer, "wrong reference result")
                require(all(type(row[k]) in (float, int) and math.isfinite(row[k])
                            and row[k] >= 0 for k in METRICS), "invalid measurement")
                data[key].append({k: row[k] for k in ("phase", *METRICS)})
    return dict(hosts=results, platform=platform, measured=measured, repeats=repeats,
                count=len(phases) * len(MATRIX) * len(ENGINES))


def publish(output, reports, measured):
    when = datetime.fromisoformat(measured)
    require(when.tzinfo is not None, "measurement timestamp needs a timezone")
    data = snapshot(reports, measured)
    template = Path(__file__).with_name("project_hosts.html").read_text(encoding="utf-8")
    # Version output and platform are untrusted. Never interpolate them as markup.
    payload = json.dumps(data, allow_nan=False).replace("<", r"\u003c")
    page = template.replace("/*RESULTS*/", payload)
    history = output.with_name(output.stem + "-history")
    history.mkdir(parents=True, exist_ok=True)
    stamp = when.astimezone(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    with tempfile.TemporaryDirectory(dir=history) as tmp:
        path = Path(tmp) / "complete"
        path.mkdir()
        for (size, inline), report in reports.items():
            name = f"{size}-{'inline' if inline else 'call'}.json"
            (path / name).write_text(json.dumps(report, indent=2, allow_nan=False), encoding="utf-8")
        (path / "report.html").write_text(page, encoding="utf-8")
        # Keep separate, immutable copies even for runs finishing in the same second.
        archive = history / f"{stamp}-{path.parent.name}"
        path.rename(archive)
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        staged = Path(tmp) / "latest.html"
        shutil.copyfile(archive / "report.html", staged)
        staged.replace(output)
    return archive


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("verum", "work-dir", "output"):
        parser.add_argument("--" + name, required=True, type=Path)
    for name in ("python", "node", "bun", "deno"):
        parser.add_argument("--" + name, type=Path,
                            default=sys.executable if name == "python" else shutil.which(name))
    parser.add_argument("--repeats", type=int, default=3)
    parser.add_argument("--timeout", type=int, default=300)
    args = parser.parse_args()
    if args.output.suffix.lower() != ".html":
        parser.error("--output must be an HTML file")
    for engine in ("verum", "python", "node", "bun", "deno"):
        if not getattr(args, engine):
            parser.error(f"specify --{engine}")
    reports = {}
    for size, inline in MATRIX:
        args.channels = args.modules = 96
        args.stages = 24
        args.include_node_jitless = True
        args.samples, args.inline_stages = size, inline
        result, ok = project.run(args)
        if not ok:
            print(json.dumps(result, indent=2), file=sys.stderr)
            raise SystemExit("Comparison failed. Previous report preserved.")
        reports[size, inline] = result
    archive = publish(args.output, reports, datetime.now(timezone.utc).isoformat(timespec="seconds"))
    print(f"{args.output} (raw data in {archive})")


if __name__ == "__main__":
    main()
