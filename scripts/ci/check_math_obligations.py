"""Check the named math obligations and require counterexamples for corruptions."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from proof_gate import ROOT, parse_report


# A lower count in one file cannot be made up by proving a different goal.
# Each mutation below changes one real condition in an isolated copy of core.
CASES = {
    "advanced": [
        ("record_segments", "if interval <= 0 {", "if interval < 0 {", "division by zero"),
    ],
    "distributed": [
        ("shard_width", 'if size == 0 {\n        panic("process group must contain a rank")',
         'if size == 2 {\n        panic("process group must contain a rank")', "division by zero"),
    ],
    "internal": [
        ("theorem buffer_capacity_non_neg", "ensures 0 <= length - start &&",
         "ensures 0 < length - start &&", "counterexample"),
        ("theorem index_within_bounds", "requires 0 <= i && i < count",
         "requires 0 <= i && i <= count", "counterexample"),
        ("theorem index_within_bounds", "requires 0 <= count && count <= length - start",
         "requires 0 <= count && start + count <= length", "counterexample"),
    ],
}


def verify(binary, root, relative, names, failure=None):
    env = dict(os.environ, VERUM_STDLIB_PATH=str(root / "core"), NO_COLOR="1")
    env.pop("VERUM_CORE_DIR", None)
    proc = subprocess.run([binary, "verify", relative], cwd=root, env=env,
                          text=True, capture_output=True, timeout=120)
    report = parse_report(proc)
    text = re.sub(r"\x1b\[[0-9;]*m", "", proc.stdout + "\n" + proc.stderr)
    ok = (proc.returncode == (105 if failure else 0)
          and report.status == ("failures" if failure else "clean")
          and report.tactics is not None and not report.skipped
          and report.failed == int(bool(failure)))
    for name in names:
        rejected = failure and name == failure[0]
        state = "Failed" if rejected else "(?:Proved|tactic_checked)"
        if not re.search(rf"(?m)^[ \t]*(?:[✓✗] )?{re.escape(name)}: {state}\b", text):
            ok = False
        if rejected and failure[1] not in text:
            ok = False
    if not ok:
        raise SystemExit(f"{relative} {failure or 'original'}: {report}\n{text}")
    print(f"{relative} {failure or 'original'}: {report}", flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--verum", type=Path, required=True)
    binary = parser.parse_args().verum.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="verum-obligations-") as temp:
        root = Path(temp)
        shutil.copytree(Path(ROOT) / "core", root / "core")
        for module, cases in CASES.items():
            relative = Path("core/math") / (module + ".vr")
            source = root / relative
            original = source.read_text(encoding="utf-8")
            names = {case[0] for case in cases}
            verify(binary, root, relative, names)
            for name, old, new, reason in cases:
                if original.count(old) != 1:
                    raise SystemExit(f"{relative}: expected exactly one guard {old!r}")
                source.write_text(original.replace(old, new), encoding="utf-8")
                verify(binary, root, relative, names, (name, reason))
            source.write_text(original, encoding="utf-8")


if __name__ == "__main__":
    main()
