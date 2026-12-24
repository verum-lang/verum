#!/usr/bin/env python3
"""Validate stable stdlib evidence without executing the downloaded CLI.

The read-only build runs the verifier. The publication job reconstructs the
expected inventory from its checkout and binds both reports to the Linux x64
binary in the actual release. A source scan can be complete and still fail.
"""

import argparse
from collections import Counter
from pathlib import Path
import sys
import tarfile

import check_release_assets as assets
import proof_gate as proofs


HOST = "x86_64-unknown-linux-gnu"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def counts(actual, expected, scope):
    # JSON true and false must not stand in for positive and zero counts.
    require(isinstance(actual, dict) and actual == expected
            and all(type(n) is int for n in actual.values()), f"{scope}: inconsistent counts")


def indexed(rows, expected, scope):
    require(isinstance(rows, list) and len(rows) == len(expected), f"{scope}: incomplete inventory")
    result = {}
    for row in rows:
        name = row.get("path") if isinstance(row, dict) else None
        require(isinstance(name, str) and name in expected and name not in result,
                f"{scope}: unexpected or duplicate source")
        require(row.get("sha256") == expected[name], f"{name}: source digest mismatch")
        result[name] = row
    return result


def linux_cli(tag, dist):
    # Reuse the collector's reader. It verifies the actual native executable
    # against both sidecars, including the embedded stdlib byte range.
    name = f"verum-{tag}-{HOST}.tar.gz"
    archive = dist / name
    package = assets.verified_package(archive, "ELF", "x86_64")
    index = assets.read_json(dist / "downloads.json")
    require(isinstance(index, dict) and type(index.get("schema")) is int and index["schema"] == 1
            and index.get("tag") == tag and index.get("channel") == "stable"
            and isinstance(index.get("downloads"), list), "incorrect stable download index")
    matches = [item for item in index["downloads"] if isinstance(item, dict)
               and (item.get("triple") == HOST or item.get("filename") == name)]
    require(len(matches) == 1 and matches[0].get("experimental") is False
            and matches[0] == dict(package, triple=HOST, experimental=False),
            "download index does not identify the verified Linux x64 archive")
    return assets.read_json(dist / (name + ".stdlib.json"))["binary_sha256"]


def read_report(path, binary, schema):
    report = assets.read_json(path)
    require(isinstance(report, dict) and type(report.get("schema")) is int and report["schema"] == schema
            and report.get("complete") is True and report.get("verum_sha256") == binary,
            f"{path.name}: incomplete, unknown schema, or incorrect CLI identity")
    return report


def check_sources(report, sources):
    # check_stdlib_sources has no 'accepted' field. Reconstruct its successful
    # exit from the raw per-file statuses as well as the aggregate counters.
    require(report.keys() == {"schema", "source_root", "verum", "verum_sha256", "source_files",
                              "archive_modules", "complete", "statuses", "diagnostic_counts",
                              "errors", "results"}
            and report["archive_modules"] is None and report["errors"] == []
            and report["diagnostic_counts"] == {} and type(report["source_files"]) is int
            and report["source_files"] == len(sources), "source scan contains errors or gaps")
    counts(report["statuses"], {"passed": len(sources)}, "source scan")
    relative = {name.removeprefix("core/"): digest for name, digest in sources.items()}
    for name, row in indexed(report["results"], relative, "source scan").items():
        require(row.keys() == {"path", "sha256", "status", "exit_code"}
                and row["status"] == "passed" and type(row["exit_code"]) is int
                and row["exit_code"] == 0, f"{name}: source did not pass")


def check_proofs(report, sources, identities, manifest):
    require(report.keys() == {"schema", "strict", "accepted", "complete", "failure_breakdown",
                              "verum", "verum_sha256", "core_sha256", "manifest_sha256", "results"}
            and report["strict"] is True and report["accepted"] is True
            and report["core_sha256"] == identities["core_sha256"]
            and report["manifest_sha256"] == identities["manifest_sha256"],
            "strict proof report rejected or stale")
    empty = proofs.failure_breakdown(0, ())
    counts(report["failure_breakdown"], empty, "proof summary")
    targets = {item["path"]: item for item in proofs.source_inventory(manifest, sources)
               if item["strict_target"]}
    require(targets and manifest.keys() <= sources.keys(), "empty or missing proof targets")
    expected = {path: sources[path] for path in targets}
    for path, row in indexed(report["results"], expected, "strict proofs").items():
        require(row.keys() == {"path", "sha256", "status", "accepted", "proved", "failed", "tactics", "assumed",
                               "admitted", "timeout", "skipped", "without", "note", "failure_breakdown",
                               "source_goals", "goals", "problems"}
                and row["accepted"] is True and row["status"] == "clean"
                and row["note"] == "" and row["problems"] == [],
                f"{path}: unclean or malformed proof row")
        counts(row["failure_breakdown"], empty, path)
        for key in ("failed", "assumed", "admitted", "timeout", "skipped"):
            require(type(row[key]) is int and row[key] == 0, f"{path}: nonzero or invalid {key}")
        for key in ("proved", "tactics", "without"):
            require(type(row[key]) is int and row[key] >= 0, f"{path}: invalid {key} count")
        item = targets[path]
        names = item["laws"] + item["functions"] + item["methods"]
        states = row["goals"]
        require(names and not item["axioms"] and len(names) == len(set(names))
                and row["source_goals"] == names and isinstance(states, dict)
                and set(names) <= states.keys(), f"{path}: incomplete or ambiguous declaration coverage")
        # Additional checked body obligations can appear in the CLI export.
        # They cannot cover an absent named goal or count twice.
        require(all(name.strip() and not name.startswith("axiom ")
                    and state in ("proved", "tactic_checked") for name, state in states.items()),
                f"{path}: unchecked proof evidence")
        totals = Counter(states.values())
        require((row["proved"], row["tactics"]) == (totals["proved"], totals["tactic_checked"]),
                f"{path}: proof counts differ from declaration evidence")
        current = proofs.Report("clean", proved=row["proved"], tactics=row["tactics"])
        reason = proofs.regression(manifest.get(path), current)
        require(not reason, f"{path}: {reason}")
    return len(targets)


def check(tag, dist, evidence):
    if assets.release_channel(tag) == "prerelease":
        return None
    assets.exact_entries(evidence, {"sources.json", "proofs.json"})
    binary = linux_cli(tag, dist)
    inputs, sources = proofs.input_identities(None, proofs.DEFAULT_MANIFEST)
    manifest = proofs.load_manifest(proofs.DEFAULT_MANIFEST)
    require(manifest, "empty proof manifest")
    check_sources(read_report(evidence / "sources.json", binary, 1), sources)
    report = read_report(evidence / "proofs.json", binary, proofs.PROOF_REPORT_SCHEMA)
    checked = check_proofs(report, sources, inputs, manifest)
    require(proofs.input_identities(None, proofs.DEFAULT_MANIFEST) == (inputs, sources),
            "checkout changed during evidence validation")
    return len(sources), checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tag")
    parser.add_argument("dist", type=Path)
    parser.add_argument("evidence", type=Path)
    args = parser.parse_args()
    try:
        result = check(args.tag, args.dist, args.evidence)
    except (ValueError, OSError, KeyError, TypeError, tarfile.TarError, assets.InspectionError) as error:
        sys.exit(f"Stable release evidence failed: {error}")
    if result is None:
        print("Prerelease tag, stable source and proof reports not required.")
    else:
        print(f"Verified {result[0]} source files and {result[1]} strict proof reports against {HOST}.")


if __name__ == "__main__":
    main()
