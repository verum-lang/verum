"""Check the named math obligations and require counterexamples for corruptions."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from proof_gate import ROOT, parse_report


# Preserve the identity and evidence of each checked declaration. A new proof
# elsewhere in the file cannot compensate for a lost contract or theorem.
REQUIRED = {
    "advanced": {
        "proved": ("matrix_product", "valid_kernel_name", "require_host_axes", "record_segments"),
        "tactic_checked": ("theorem workspace_window_fits", "theorem matrix_size_non_neg",
                           "theorem checkpoint_replay_index"),
    },
    "distributed": {
        "proved": ("launch_number", "one_gathered_tensor", "shard_width"),
        "tactic_checked": ("theorem active_replica_bounds", "theorem shard_prefix_step"),
    },
    "internal": {
        "proved": ("copy_bytes", "fill_bytes", "compare_bytes", "valid_ffi_name", "ffi_symbol"),
        "tactic_checked": ("theorem buffer_capacity_non_neg", "theorem index_within_bounds"),
    },
}


# Each mutation below changes one real condition in an isolated copy of core.
CASES = {
    "advanced": [
        ("record_segments", "if interval <= 0 {", "if interval < 0 {", "division by zero"),
        ("theorem workspace_window_fits", "length <= count - first",
         "length <= count", "counterexample"),
        ("theorem matrix_size_non_neg", "m <= 3037000499", "m <= 3037000501", "counterexample"),
        ("theorem checkpoint_replay_index", "start <= layer && layer < stop",
         "start <= layer && layer <= stop", "counterexample"),
    ],
    "distributed": [
        ("shard_width", 'if size == 0 {\n        panic("process group must contain a rank")',
         'if size == 2 {\n        panic("process group must contain a rank")', "division by zero"),
        ("theorem active_replica_bounds", "requires rows > 0 && devices > 0",
         "requires rows >= 0 && devices > 0", "counterexample"),
        ("theorem shard_prefix_step", "ensures start + (width + if worker < extra",
         "ensures start + (width + if worker <= extra", "counterexample"),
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


def has_model(model, reason):
    """Require actual bindings in the two counterexample formats exported by verify."""
    if not isinstance(model, str):
        return False
    if reason == "counterexample":
        match = re.fullmatch(
            r"unproved goal: counterexample in signed 64-bit source arithmetic \(([^()\n]+)\)",
            model.strip(),
        )
        if not match:
            return False
        bindings = match[1].split(",")
        integer = r"-?[0-9]{1,19}"
    elif reason == "division by zero":
        lines = model.strip().splitlines()
        if (len(lines) < 3 or lines[0] != "Counterexample:"
                or not lines[-1].startswith("Violates: ") or "(division by zero)" not in lines[-1]):
            return False
        bindings = [line for line in lines[1:-1] if line.strip()]
        # Body queries can retain the solver's parenthesized negative integers.
        integer = r"-?[0-9]+|\(- [0-9]+\)"
    else:
        return False

    names = set()
    for binding in bindings:
        pair = re.fullmatch(rf"([A-Za-z_]\w*)\s*=\s*({integer})", binding.strip())
        if not pair or pair[1] in names:
            return False
        if reason == "counterexample" and not -(1 << 63) <= int(pair[2]) < (1 << 63):
            return False
        names.add(pair[1])
    return bool(names)


def check_evidence(data, report, required, original=None, failure=None):
    """Check identities as well as the independently printed summary."""
    rows = data["results"]
    if not isinstance(rows, list):
        raise ValueError("expected a list of verification results")
    states = {}
    for row in rows:
        name, state = row["function"], row["status"]
        if not isinstance(name, str) or not name.strip() or name in states:
            raise ValueError(f"missing or duplicate declaration {name!r}")
        if state not in ("proved", "tactic_checked", "no_obligations", "failed"):
            raise ValueError(f"{name} has unsupported evidence {state!r}")
        states[name] = state
        model = row.get("counterexample")
        if state == "failed":
            if not failure or name != failure[0]:
                raise ValueError(f"unexpected failure of {name}")
            if row.get("diagnostic") is not None or not has_model(model, failure[1]):
                raise ValueError(f"{name} lacks its own {failure[1]!r} evidence")
        elif model is not None:
            raise ValueError(f"unexpected counterexample for {name}")
    counts = Counter(states.values())
    totals = dict(proved=report.proved, tactic_checked=report.tactics, failed=report.failed,
                  no_obligations=report.without, skipped=0, timeout=0, assumed=0, admitted=0)
    counts["total_functions"] = len(rows)
    totals["total_functions"] = sum(totals.values())
    for key, value in totals.items():
        if type(data[key]) is not int or data[key] != value or counts[key] != value:
            raise ValueError(f"{key} differs across JSON, rows and summary")
    if failure:
        name = failure[0]
        if not original or original.get(name) not in ("proved", "tactic_checked"):
            raise ValueError(f"no original evidence for {name}")
        expected = {**original, name: "failed"}
        if states.keys() != expected.keys():
            raise ValueError("declarations changed under mutation")
    else:
        expected = {name: state for state, names in required.items() for name in names}
    for name, expected_state in expected.items():
        if states.get(name) != expected_state:
            raise ValueError(f"{name} expected {expected_state}, got {states.get(name)}")
    return states


def verify(binary, root, relative, original=None, failure=None, *, record=None):
    env = dict(os.environ, VERUM_STDLIB_PATH=str(root / "core"), NO_COLOR="1")
    env.pop("VERUM_CORE_DIR", None)
    if record is not None:
        record.mkdir()
        shutil.copyfile(root / relative, record / relative.name)
    evidence = (record or root) / "report.json"
    if record is None:
        evidence.unlink(missing_ok=True)
    def record_process(stdout, stderr, returncode=None, timeout=None):
        if record is not None:
            (record / "process.json").write_text(json.dumps({
                "source": str(relative), "expected_failure": failure,
                "returncode": returncode, "timeout_seconds": timeout,
                "stdout": stdout, "stderr": stderr,
            }, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    try:
        proc = subprocess.run([binary, "verify", relative, "--export", evidence],
                              cwd=root, env=env, text=True, capture_output=True, timeout=120)
    except subprocess.TimeoutExpired as exc:
        # TimeoutExpired can contain partial bytes even when text=True.
        def partial(output):
            return output.decode("utf-8", errors="replace") if isinstance(output, bytes) else output or ""

        record_process(partial(exc.stdout), partial(exc.stderr), timeout=exc.timeout)
        raise SystemExit(f"{relative} {failure or 'original'}: verify exceeded {exc.timeout}s\n"
                         f"{partial(exc.stdout)}\n{partial(exc.stderr)}") from exc
    # Preserve a failing verifier's output too, before validating its summary.
    record_process(proc.stdout, proc.stderr, returncode=proc.returncode)
    report = parse_report(proc)
    text = re.sub(r"\x1b\[[0-9;]*m", "", proc.stdout + "\n" + proc.stderr)
    ok = (proc.returncode == (105 if failure else 0)
          and report.status == ("failures" if failure else "clean")
          and report.tactics is not None and not report.skipped
          and report.failed == int(bool(failure)))
    if not ok:
        raise SystemExit(f"{relative} {failure or 'original'}: {report}\n{text}")
    try:
        data = json.loads(evidence.read_text(encoding="utf-8"))
        states = check_evidence(data, report, REQUIRED[relative.stem], original, failure)
    except (KeyError, OSError, TypeError, ValueError) as exc:
        raise SystemExit(f"{relative} {failure or 'original'}: {exc}\n{text}") from exc
    print(f"{relative} {failure or 'original'}: {report}", flush=True)
    return states


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--verum", type=Path, required=True)
    parser.add_argument("--evidence-dir", type=Path, help="New directory for inputs, JSON reports and CLI output")
    args = parser.parse_args()
    binary = args.verum.resolve(strict=True)
    records = args.evidence_dir.resolve() if args.evidence_dir else None
    if records:
        if records.is_relative_to((Path(ROOT) / "core").resolve()):
            parser.error("evidence must be stored outside the standard library")
        records.mkdir(parents=True, exist_ok=False)
        digest = hashlib.sha256()
        with binary.open("rb") as stream:
            for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                digest.update(chunk)
        (records / "verum.sha256").write_text(digest.hexdigest() + "\n", encoding="ascii")
    with tempfile.TemporaryDirectory(prefix="verum-obligations-") as temp:
        root = Path(temp)
        shutil.copytree(Path(ROOT) / "core", root / "core")
        for module, cases in CASES.items():
            relative = Path("core/math") / (module + ".vr")
            source = root / relative
            original = source.read_text(encoding="utf-8")
            baseline = verify(binary, root, relative,
                              record=records / f"{module}-original" if records else None)
            for index, (name, old, new, reason) in enumerate(cases, start=1):
                if original.count(old) != 1:
                    raise SystemExit(f"{relative}: expected exactly one guard {old!r}")
                source.write_text(original.replace(old, new), encoding="utf-8")
                verify(binary, root, relative, baseline, (name, reason),
                       record=records / f"{module}-mutation-{index}" if records else None)
            source.write_text(original, encoding="utf-8")


if __name__ == "__main__":
    main()
