#!/usr/bin/env python3
"""Extract source locations from a failed bake. Cargo owns the build verdict."""

import argparse
import json
from pathlib import Path
import re

from stdlib_annotations import _escape


MODULE = r"core(?:\.[A-Za-z_][A-Za-z_0-9]*)*"
LOCATION = r"(?P<path>.+?\.vr):(?P<line>[1-9][0-9]{0,8}):(?P<column>[1-9][0-9]{0,8})"
BODY = re.compile(rf"(?:\[stdlib-body-error\] (?P<label>{MODULE}): )?"
                  rf"compiling stdlib bodies for (?P<module>{MODULE}): (?P<detail>.+)")
AT = re.compile(rf" at {LOCATION}$")
CHECK = re.compile(rf"(?P<module>{MODULE}) \(.+?\.vr\): {LOCATION}"
                   r"(?:-\d+:\d+)?: (?P<detail>E[0-9]+\b.*)")


def position(match, workspace):
    if not match:
        return {}
    source = Path(match["path"])
    if not source.is_absolute():
        source = workspace / source
    try:
        relative = source.relative_to(workspace)
        if (relative.parts[0] != "core" or ".." in relative.parts
                or source.resolve(strict=True) != source or not source.is_file()):
            return {}
    except (OSError, RuntimeError, ValueError):
        return {}
    return {"path": relative.as_posix(), "line": int(match["line"]),
            "column": int(match["column"])}


def collect(lines, workspace):
    workspace = workspace.resolve()
    findings = []
    seen = set()
    for raw in lines:
        # Cargo indents build-script stderr. The final error chain can repeat
        # the original diagnostic with a numbered context prefix.
        text = re.sub(r"^\s*(?:\d+:\s+)?", "", raw.rstrip())
        if match := BODY.fullmatch(text):
            if match["label"] and match["label"] != match["module"]:
                continue
            stage = "bytecode"
            detail = match["detail"]
            location = AT.search(detail)
            if location:
                detail = detail[:location.start()]
        elif match := CHECK.fullmatch(text):
            stage = "typecheck"
            detail = match["detail"]
            location = match
        else:
            continue
        key = (stage, match["module"], match["detail"])
        if key in seen:
            continue
        seen.add(key)
        findings.append({"stage": stage, "module": match["module"],
                         "message": detail, **position(location, workspace)})
    return {"schema": 1, "build": "failed", "coverage": "unknown",
            "reported_modules": sorted({row["module"] for row in findings}),
            "diagnostics": findings}


def annotate(report):
    for row in report["diagnostics"][:10]:
        title = f"Verum {row['stage']} ({row['module']})"
        fields = ["title=" + _escape(title, prop=True)]
        if "path" in row:
            fields.extend(["file=" + _escape(row["path"], prop=True),
                           f"line={row['line']}", f"col={row['column']}"])
        yield f"::error {','.join(fields)}::{_escape(row['message'][:600])}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--summary", type=Path, required=True)
    args = parser.parse_args()
    with args.log.open(encoding="utf-8", errors="replace") as stream:
        report = collect(stream, Path.cwd())
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    for annotation in annotate(report):
        print(annotation)
    modules = report["reported_modules"]
    with args.summary.open("a", encoding="utf-8") as out:
        print("### Verum build failed\n\nArchive coverage is unknown.\n", file=out)
        if modules:
            print(f"Modules with reported failures ({len(modules)})\n", file=out)
            for module in modules:
                print(f"- `{module}`", file=out)
            print("\nSee `stdlib-failure.json` for source locations and diagnostics.", file=out)
        else:
            print("No module diagnostic was recovered. Inspect the failing build step.", file=out)


if __name__ == "__main__":
    main()
