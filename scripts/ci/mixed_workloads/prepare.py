"""Materialize comparable routing and documentation workloads from a Git revision."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess


SCOPES = ["crates", "core", "core-tests", "docs", "examples", "vcs/specs"]
SOURCES = Path(__file__).resolve().parent


def snapshot(repo, revision):
    def git(*args, **kwargs):
        return subprocess.check_output(["git", "-C", repo, *args], **kwargs)

    commit = git("rev-parse", "--verify", "--end-of-options", revision + "^{commit}")
    commit = commit.decode("ascii").strip()
    tree = git("ls-tree", "--name-only", "-rz", "--full-tree", commit, "--", *SCOPES)
    paths = tree.decode("utf-8").rstrip("\0").split("\0")
    if not tree or any("\n" in name or "\r" in name for name in paths):
        raise ValueError("expected a nonempty tree of single-line UTF-8 paths")

    names = [p for p in paths if p.startswith("docs/") and p.endswith(".md")]
    requests = "".join(f"{commit}:{name}\n" for name in names).encode()
    batch = git("cat-file", "--batch", input=requests)
    documents = []
    cursor = 0
    for name in names:
        start = batch.index(b"\n", cursor) + 1
        _, kind, size = batch[cursor:start].split()
        end = start + int(size)
        if kind != b"blob" or batch[end:end + 1] != b"\n":
            raise ValueError(f"invalid Git blob for {name}")
        documents.append((name, batch[start:end]))
        cursor = end + 1
    if cursor != len(batch):
        raise ValueError("unexpected trailing Git output")
    return commit, paths, documents


def routes(paths):
    # The expected groups come from ordered full-path patterns. The timed
    # programs instead dispatch on path components, extensions and directories.
    rules = [
        (r"crates/([^/]+)/tests/.*\.rs", "tests/"),
        (r"crates/([^/]+)/benches/.*\.rs", "benches/"),
        (r"crates/([^/]+)/.*\.rs", "rust/"),
        (r"vcs/specs/([^/]+)/.*\.vr", "conformance/"),
        (r"(?:core|core-tests)/([^/]+)/.*\.vr", "library/"),
        (r"docs/([^/]+)/.*\.md", "docs/"),
    ]
    totals = {}
    for filename in paths:
        group = "other"
        for pattern, prefix in rules:
            match = re.fullmatch(pattern, filename)
            if match:
                group = prefix + match[1]
                break
        totals[group] = totals.get(group, 0) + 1
    report = "".join(f"{name}\t{n}\n" for name, n in totals.items())
    return ("\n".join(paths) + "\n").encode(), report.encode()


def outline(documents):
    # Independent per-document oracle. The measured implementations must
    # recover both document boundaries and line numbers from joined input.
    data, report = [], []
    for name, raw in documents:
        header = "@@ DOC " + name
        data.extend((header.encode() + b"\n", raw))
        if not raw.endswith(b"\n"):
            data.append(b"\n")
        report.append(header)
        delimiter = None
        for index, line in enumerate(raw.decode().split("\n"), 1):
            text = line.strip()
            if text.startswith("@@ DOC "):
                raise ValueError(f"{name}:{index} conflicts with a document marker")
            fence = re.match(r"(```|~~~)", text)
            if fence:
                if not delimiter:
                    delimiter = fence[1]
                elif delimiter == fence[1]:
                    delimiter = None
            if not delimiter and re.match(r"^#{1,3} ", text):
                report.append(f"{index}\t{text}")
    return b"".join(data), ("\n".join(report) + "\n").encode()


def prepare(repo, output, revision):
    commit, paths, documents = snapshot(repo, revision)
    examples = [(name, data) for name, data in documents if name.startswith("docs/by-example/")]
    cases = {}
    for task, oracle, small, large in [
        ("routes", routes, paths[::64], paths),
        ("outline", outline, examples, documents),
    ]:
        for size, records in [("small", small), ("large", large)]:
            key = f"{task}/{size}"
            if not records:
                raise ValueError(f"{commit} has no input for {key}")
            data, expected = oracle(records)
            directory = output / key
            directory.mkdir(parents=True, exist_ok=True)
            meta = {"count": len(records), "lines": data.count(b"\n")}
            for name, raw in [("input.txt", data), ("expected.txt", expected)]:
                (directory / name).write_bytes(raw)
                meta[name] = {"sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw)}
            cases[key] = meta
        for suffix in ["vr", "py", "mjs"]:
            shutil.copyfile(SOURCES / f"{task}.{suffix}", output / f"{task}.{suffix}")
    manifest = {"source_commit": commit, "tree_paths": SCOPES, "cases": cases}
    (output / "inputs.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True, help="Verum Git checkout")
    parser.add_argument("--output", type=Path, required=True, help="scratch directory")
    parser.add_argument("--rev", required=True, help="Git revision to read")
    args = parser.parse_args()
    prepare(args.repo, args.output, args.rev)
