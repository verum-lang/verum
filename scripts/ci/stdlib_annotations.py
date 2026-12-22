"""Render a source audit in GitHub Checks. The scanner owns the verdict."""

import argparse
import json
import os
from pathlib import Path
import re
from urllib.parse import quote


def _issues(report, workspace):
    """One example per file, with interruptions before ordinary diagnostics."""
    workspace = workspace.resolve()
    root = workspace / "core"
    if not report["complete"] and report.get("errors"):
        yield (None, None, None, "error", "incomplete",
               "Cannot establish scan coverage. See errors in stdlib-sources.json.")
    for row in sorted(report["results"], key=lambda r: r["status"] == "diagnostic"):
        if row["status"] == "passed":
            continue
        rel = Path(row["path"])
        path = root / rel
        try:
            safe = (not rel.is_absolute() and ".." not in rel.parts
                    and rel.suffix == ".vr" and path.resolve() == path
                    and Path(report["source_root"]) == root)
        except (OSError, RuntimeError, ValueError):
            safe = False
        name = path.relative_to(workspace).as_posix() if safe else None
        if row["status"] != "diagnostic":
            # Never interpolate raw subprocess output into workflow commands.
            yield name, None, None, "error", row["status"], "Source check did not finish."
            continue
        item = row["diagnostics"][0]
        line, column = item.get("line"), item.get("column")
        if not (safe and item.get("file") == str(path) and line and line > 0):
            line = column = None
        code = item["code"] or "uncoded"
        message = item["message"][:360]
        if item.get("help"):
            message += " Help: " + item["help"][0][:360]
        count = sum(d["count"] for d in row["diagnostics"])
        if count > 1:
            message += f" ({count} findings in this file. See stdlib-sources.json.)"
        yield name, line, column, "warning", code, message


def _escape(value, *, prop=False):
    value = value.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
    return value.replace(":", "%3A").replace(",", "%2C") if prop else value


def annotations(report, workspace):
    lines = []
    for name, line, column, level, code, message in _issues(report, workspace):
        fields = ["title=Verum source check"]
        if name:
            fields.append("file=" + _escape(name, prop=True))
        if line:
            fields.append(f"line={line}")
            if column and column > 0:
                fields.append(f"col={column}")
        lines.append(f"::{level} {','.join(fields)}::{_escape(code + ': ' + message)}")
        if len(lines) == 10:
            break
    return lines


def summary(report, workspace, repo_url, sha):
    if not re.fullmatch(r"https://[\w.-]+/[\w.-]+/[\w.-]+", repo_url) or not re.fullmatch(
            r"[0-9a-f]{40,64}", sha):
        raise ValueError("source links require a repository URL and commit SHA")
    state = "complete" if report["complete"] else "incomplete"
    lines = ["### Standard library source diagnostics", "",
             f"Scan {state}. Found {report['source_files']} source paths. "
             f"Files with diagnostics: {report['statuses'].get('diagnostic', 0)}.", ""]
    for code, count in sorted(report["diagnostic_counts"].items()):
        lines.append(f"- {quote(code)} × {count}")
    issues = list(_issues(report, workspace))
    if issues:
        lines.extend(["", "First finding in each affected file. "
                      "See `stdlib-sources.json` for all locations and remedies.", ""])
        for name, line, _, _, code, _ in issues[:100]:
            label = "Location unavailable"
            if name:
                escaped = quote(name, errors="surrogatepass")
                anchor = f"#L{line}" if line else ""
                label = f"[`{escaped}{anchor}`]({repo_url}/blob/{sha}/{escaped}{anchor})"
            lines.append(f"- {label} — {quote(code)}")
        if len(issues) > 100:
            lines.append(f"- {len(issues) - 100} more files in the report.")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    data = json.loads(parser.parse_args().report.read_text(encoding="utf-8"))
    workspace = Path(os.environ["GITHUB_WORKSPACE"])
    repo = os.environ["GITHUB_SERVER_URL"] + "/" + os.environ["GITHUB_REPOSITORY"]
    with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as out:
        out.write(summary(data, workspace, repo, os.environ["GITHUB_SHA"]))
    for command in annotations(data, workspace):
        print(command)
