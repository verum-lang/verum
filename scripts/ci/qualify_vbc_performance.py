#!/usr/bin/env python3
"""Common nine-workload + hello performance qualification harness (T6750).

Freezes the nine baseline workloads plus the separate hello control:
  1. uhm-m1              (8-module UHM M1 project, 10,000 states, seed 20260710)
  2. routes-large        (19,321 paths at pinned git rev)
  3. routes-small        (302 paths at pinned git rev)
  4. outline-large       (129 Markdown docs at pinned git rev)
  5. outline-small       (22 Markdown docs at pinned git rev)
  6. calibration-calls   (96 modules, 24 stages, 16,384 samples, direct calls + 1-file edit)
  7. calibration-inline  (96 modules, 24 stages, 16,384 samples, inline stages + 1-file edit)
  8. divisors            (50,000 Euclidean GCD sums)
  9. oscillator          (100,000 Euler-Cromer binary64 steps)
 10. hello               (separate 1-line startup control)

The verum-jit mode pairs one executable with native baseline compilation
disabled and permitted. The verum-jit-vs-bun mode requires a VM snapshot on
every Verum run, including cold starts without native execution. See
jit_by_phase in the summary for the actual outcomes of the native tier.

Rules enforced by both the runner and `--verify`:
- Never mix VM-entry timings with full-process timings.
- Verify binary SHA-256 before and after runs, tool versions, input SHA-256,
  expected oracle/stdout digests, execution routes, and complete repeat sets.
- Alternate engine/build order across repetitions; report paired median ratios
  and deterministic whole-pair bootstrap 95% confidence intervals.
- Also report the median geometric ratio over complete BA/AB cycles. Its
  distribution-free 95% interval needs at least six independent cycles
  (12 repeats). This estimate does not affect the qualification verdict.
- Reject incomplete panels, skipped routes, tampered inputs, wrong outputs,
  changed binaries, missing repeats, or mixed measurement units.
"""
from __future__ import annotations

import argparse
import concurrent.futures
from functools import partial
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import random
import re
import statistics
import subprocess
import sys
import tempfile

import compare_mixed_hosts as mixed
import compare_project_hosts as projects
import compare_script_hosts as hosts
import measure_interpreter_workloads as bench
from mixed_workloads import prepare as prepare_inputs
from mixed_workloads.check import read_case

SCHEMA = "verum.vbc-qualification/1"
DEFAULT_FIXTURE_REV = "24f8f01c2994a23e10d31bf9a57f7361c60657c6"
UHM_EXPECTED_STDOUT_SHA256 = (
    "2ad3212a223227bc9d857ad105b33b11317e3ae0d82f96763fc42256942329f7"
)
NINE_WORKLOADS = (
    "uhm-m1",
    "routes-large",
    "routes-small",
    "outline-large",
    "outline-small",
    "calibration-calls",
    "calibration-inline",
    "divisors",
    "oscillator",
)
ALL_CASES = (*NINE_WORKLOADS, "hello")
CALIBRATION_SPEC = (96, 24, 16384)
CALIBRATION_CASES = ("calibration-calls", "calibration-inline")
PROJECT_CASES = ("uhm-m1", *CALIBRATION_CASES)
SOURCE_DIR = Path(__file__).resolve().with_name("mixed_workloads")


def git_rev(repo: Path) -> str | None:
    try:
        out = subprocess.check_output(
            ["git", "-C", str(repo), "rev-parse", "HEAD"],
            stderr=subprocess.DEVNULL,
            text=True,
        )
        return out.strip()
    except (OSError, subprocess.CalledProcessError):
        return None


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return bench.digest(path)


def compute_uhm_oracle() -> tuple[list[dict[str, float]], dict[str, float]]:
    """Independent Python oracle matching uhm_core/oracle/m1_oracle.py."""
    state = 20260710 % 2147483648
    sums = dict(P=0.0, R=0.0, PHI=0.0, PHI1=0.0, COH_E=0.0, D=0.0, SIG=0.0)
    digests: list[dict[str, float]] = []
    for t in range(10000):
        params = []
        for _ in range(49):
            state = (1103515245 * state + 12345) % 2147483648
            params.append(state / 2147483648.0 * 2.0 - 1.0)
        l_re = [0.0] * 49
        l_im = [0.0] * 49
        for i in range(7):
            x = params[i]
            l_re[i * 7 + i] = x if x > 20.0 else math.log(1.0 + math.exp(x))
        idx = 7
        for i in range(1, 7):
            for j in range(i):
                l_re[i * 7 + j] = params[idx]
                l_im[i * 7 + j] = params[idx + 21]
                idx += 1
        g_re = [0.0] * 49
        g_im = [0.0] * 49
        for i in range(7):
            for j in range(7):
                s_re = s_im = 0.0
                for k in range(7):
                    a_re, a_im = l_re[i * 7 + k], l_im[i * 7 + k]
                    b_re, b_im = l_re[j * 7 + k], l_im[j * 7 + k]
                    s_re += a_re * b_re + a_im * b_im
                    s_im += a_im * b_re - a_re * b_im
                g_re[i * 7 + j] = s_re
                g_im[i * 7 + j] = s_im
        inv = 1.0 / sum(g_re[i * 7 + i] for i in range(7))
        re_m = [x * inv for x in g_re]
        im_m = [x * inv for x in g_im]
        p = sum(re_m[x] * re_m[x] + im_m[x] * im_m[x] for x in range(49))
        r = 1.0 / (7.0 * p)
        num = den = phi1 = 0.0
        for i in range(7):
            for j in range(7):
                m2 = re_m[i * 7 + j] ** 2 + im_m[i * 7 + j] ** 2
                if i == j:
                    den += m2
                else:
                    num += m2
                    phi1 += math.sqrt(m2)
        phi = num / (den + 1e-12)
        gee = re_m[4 * 7 + 4]
        off = sum(re_m[4 * 7 + j] ** 2 + im_m[4 * 7 + j] ** 2 for j in range(7) if j != 4)
        ce = (gee * gee + 2.0 * off) / (p + 1e-12)
        d = 1.0 + 6.0 * ce
        sig = [min(max(1.0 - 7.0 * re_m[k * 7 + k], 0.0), 1.0) for k in range(7)]
        sums["P"] += p
        sums["R"] += r
        sums["PHI"] += phi
        sums["PHI1"] += phi1
        sums["COH_E"] += ce
        sums["D"] += d
        sums["SIG"] += sum(sig)
        if t < 3:
            digests.append(
                dict(P=p, R=r, PHI=phi, PHI1=phi1, COH_E=ce, D=d, S0=sig[0], S6=sig[6])
            )
    return digests, sums


_UHM_ORACLE_CACHE: tuple[list[dict[str, float]], dict[str, float]] | None = None


def verify_uhm_output(stdout_bytes: bytes) -> tuple[bool, str]:
    global _UHM_ORACLE_CACHE
    if _UHM_ORACLE_CACHE is None:
        _UHM_ORACLE_CACHE = compute_uhm_oracle()
    digests, sums = _UHM_ORACLE_CACHE
    rows = {f"ORACLE {t}": (values, 1e-12) for t, values in enumerate(digests)}
    rows["CHECKSUM"] = sums, 1e-9
    passed = False
    for line in stdout_bytes.splitlines():
        fields = line.split()
        if not fields:
            continue
        if fields[:2] == [b"M1", b"SELFTEST"]:
            if passed or line.strip() != b"M1 SELFTEST PASS: 10000 states, all invariants and exact laws hold":
                return False, "conflicting M1 SELFTEST result"
            passed = True
            continue
        if fields[0] not in (b"ORACLE", b"CHECKSUM"):
            continue
        prefix = 2 if fields[0] == b"ORACLE" else 1
        label = b" ".join(fields[:prefix]).decode("ascii", errors="replace")
        if label not in rows:
            return False, f"unexpected or duplicate {label}"
        expected, scale = rows.pop(label)
        remaining = set(expected)
        for field in fields[prefix:]:
            name, _, raw = field.partition(b"=")
            key = name.decode("ascii", errors="replace")
            if key not in remaining:
                return False, f"unexpected or duplicate {label} key {key}"
            remaining.remove(key)
            if not mixed.DECIMAL.fullmatch(raw):
                return False, f"invalid {label} value for {key}"
            theirs = float(raw)
            ours = expected[key]
            if not math.isfinite(theirs) or abs(theirs - ours) > scale * (1.0 + abs(ours)):
                return False, f"{label} {key} mismatch: {theirs!r} vs {ours!r}"
        if remaining:
            return False, f"missing {label} key {min(remaining)}"
    if not passed:
        return False, "missing M1 SELFTEST PASS line"
    if rows:
        return False, f"missing {next(iter(rows))}"
    return True, "ok"


def bootstrap_ratio_ci(
    ratios: list[float], *, resamples: int = 2000, seed: int = 20261229
) -> dict[str, float | bool]:
    if not ratios:
        raise ValueError("cannot compute bootstrap CI on empty ratios")
    if any(r <= 0 or not math.isfinite(r) for r in ratios):
        raise ValueError("all ratios must be positive and finite")
    point = statistics.median(ratios)
    if len(ratios) == 1:
        return dict(
            median_ratio=point,
            ci_low=point,
            ci_high=point,
            crosses_unity=True,
            pairs=1,
        )
    rng = random.Random(seed)
    n = len(ratios)
    medians = sorted(
        statistics.median(ratios[rng.randrange(n)] for _ in range(n))
        for _ in range(resamples)
    )
    lo = medians[int(0.025 * (resamples - 1))]
    hi = medians[int(0.975 * (resamples - 1))]
    return dict(
        median_ratio=point,
        ci_low=lo,
        ci_high=hi,
        crosses_unity=(lo <= 1.0 <= hi),
        pairs=n,
    )


def balanced_repeat_ratio(case_rows: list[dict], runtimes: list[str], repeats: int) -> dict:
    """Supplementary BA/AB estimate. The 95% interval assumes independent,
    identically distributed cycles. This diagnostic never decides qualification.
    """
    a, b = runtimes
    report = dict(numerator=a, denominator=b, status="invalid_schedule", wall=None, cpu=None)
    rows = [s for s in case_rows if s["phase"] == "repeat"]
    # Step 0 was clean. Check the physical record order before selecting cycles.
    # Dropping failed rows first could join unrelated repetitions across a gap.
    if type(repeats) is not int or repeats < 1 or a == b or len(rows) != 2 * repeats:
        return report
    for index, row in enumerate(rows):
        step, position = index // 2 + 1, index % 2
        if (
            type(row.get("step_index")) is not int
            or type(row.get("order_position")) is not int
            or row["step_index"] != step
            or row.get("order_position") != position
            or row.get("runtime") != runtimes[(step + position) % 2]
            or row.get("unit") != "process"
        ):
            return report
        if row.get("ok") is not True:
            return dict(report, status="incomplete_data")
        for metric in ("process_ms", "cpu_ms"):
            value = row.get(metric)
            if type(value) not in (int, float) or not math.isfinite(value) or value <= 0:
                return dict(report, status="invalid_timing")

    n = repeats // 2
    report.update(cycles=n, unpaired_repeats=repeats % 2)
    # Use the largest 1-based order statistic k such that the two
    # Binomial(n, 1/2) tails below k and above n-k total at most 1/20.
    # At n < 6 even the full observed range has insufficient coverage.
    k, tail, mass = 0, 0, 1
    total = 1 << n
    while 40 * (tail + mass) <= total:
        tail += mass
        mass = mass * (n - k) // (k + 1)
        k += 1
    report.update(
        status="interval" if k else "insufficient_data",
        coverage_lower_bound=1 - 2 * tail / total if k else None,
    )
    # A fixed multiplicative penalty for the first (or second) position
    # cancels in the product of the two A/B ratios. This does not correct
    # correlated host load or drift between cycles.
    for key, metric in (("wall", "process_ms"), ("cpu", "cpu_ms")):
        logs = []
        for start in range(0, 4 * n, 4):
            b1, a1, a2, b2 = (math.log(r[metric]) for r in rows[start:start + 4])
            logs.append(math.fsum((a1, -b1, a2, -b2)) / 2)
        logs.sort()
        lo = math.exp(logs[k - 1]) if k else None
        hi = math.exp(logs[-k]) if k else None
        report[key] = dict(
            median_ratio=math.exp(statistics.median(logs)) if logs else None,
            ci_low=lo,
            ci_high=hi,
            crosses_unity=(lo <= 1 <= hi) if k else None,
        )
    return report


def expected_route_for(case: str, phase: str) -> str:
    is_project = case in PROJECT_CASES
    if phase in ("clean", "edit"):
        return "ProjectInterpreter" if is_project else "Interpreter"
    if phase in ("repeat", "repeat-edit"):
        return "ProjectCachedVbc" if is_project else "CachedVbc"
    raise ValueError(f"unexpected phase {phase!r}")


def host_loadavg() -> list[float]:
    try:
        return [round(v, 3) for v in os.getloadavg()]
    except OSError:
        return []


def copy_project_tree(src: Path, dst: Path) -> dict[str, str]:
    hashes: dict[str, str] = {}
    for path in sorted(src.rglob("*")):
        rel = path.relative_to(src)
        if any(part.startswith(".") or part in ("target", "__pycache__") for part in rel.parts):
            continue
        if path.is_file() and (path.name == "verum.toml" or path.suffix == ".vr"):
            target = dst / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            data = path.read_bytes()
            target.write_bytes(data)
            t = int(target.stat().st_mtime) - 2
            os.utime(target, (t, t))
            hashes[rel.as_posix()] = sha256_bytes(data)
    return hashes


def source_digest(sources: dict[str, str]) -> str:
    return sha256_bytes(json.dumps(sources, sort_keys=True, separators=(",", ":")).encode())


def stage_case(
    case: str,
    host_label: str,
    engine_kind: str,
    exe: Path,
    dest: Path,
    inputs_dir: Path,
    uhm_dir: Path | None,
    calibration_samples: int,
) -> dict:
    app = dest / host_label / "app"
    home = dest / host_label / "home"
    app.mkdir(parents=True)
    home.mkdir(parents=True)
    is_project = case in PROJECT_CASES
    is_verum = engine_kind == "verum"
    expected_bytes: bytes | None = None
    expected_edit_bytes: bytes | None = None
    edit_files: dict[str, str] | None = None
    base_files: dict[str, str] | None = None

    if case == "uhm-m1":
        if is_verum:
            if uhm_dir is None or not (uhm_dir / "verum.toml").is_file():
                raise FileNotFoundError(f"missing UHM M1 project at {uhm_dir}")
            sources = copy_project_tree(uhm_dir, app)
            cmd = [str(exe), "run", "--interp", "--timings", "."]
        else:
            src_text = (SOURCE_DIR / "uhm_m1.mjs").read_text(encoding="utf-8")
            sources = projects.stage(app, {}, {"main.mjs": src_text})
            cmd = [str(exe), "main.mjs"]
        oracle = dict(kind="uhm-m1-31-values", verum_stdout_sha256=UHM_EXPECTED_STDOUT_SHA256)
    elif case in CALIBRATION_CASES:
        inline = case == "calibration-inline"
        spec = (CALIBRATION_SPEC[0], CALIBRATION_SPEC[1], calibration_samples)
        if is_verum:
            vr_base, expected_bytes = bench.calibration(
                *spec, True, edited=False, modules=96, inline_stages=inline
            )
            vr_edit, expected_edit_bytes = bench.calibration(
                *spec, True, edited=True, modules=96, inline_stages=inline
            )
            base_files, edit_files = vr_base, vr_edit
            sources = projects.stage(app, {}, vr_base)
            cmd = [str(exe), "run", "--interp", "--timings", "."]
        else:
            js_base = projects.sources("js", *spec, 96, False, inline_stages=inline)
            js_edit = projects.sources("js", *spec, 96, True, inline_stages=inline)
            _, expected_bytes = bench.calibration(
                *spec, True, edited=False, modules=96, inline_stages=inline
            )
            _, expected_edit_bytes = bench.calibration(
                *spec, True, edited=True, modules=96, inline_stages=inline
            )
            base_files, edit_files = js_base, js_edit
            sources = projects.stage(app, {}, js_base)
            cmd = [str(exe), "main.mjs"]
        oracle = dict(
            kind="exact",
            expected_sha256=sha256_bytes(expected_bytes),
            expected_edit_sha256=sha256_bytes(expected_edit_bytes),
        )
    else:
        files, expected_bytes, data = mixed.materials(case, inputs_dir)
        lang = "verum" if is_verum else "js"
        sources = projects.stage(app, {}, files[lang])
        if data is not None:
            (app / "input.txt").write_bytes(data)
            sources["input.txt"] = sha256_bytes(data)
        entry = next(k for k in files[lang] if k.startswith("main."))
        if is_verum:
            cmd = [str(exe), "run", "--interp", "--timings", entry]
        else:
            cmd = [str(exe), entry]
        oracle = dict(
            kind="binary64" if case == "oscillator" else "exact",
            expected_sha256=sha256_bytes(expected_bytes),
        )

    return dict(
        case=case,
        host_label=host_label,
        engine_kind=engine_kind,
        is_project=is_project,
        app=app,
        home=home,
        cmd=cmd,
        sources=sources,
        sources_sha256=source_digest(sources),
        oracle=oracle,
        expected_bytes=expected_bytes,
        expected_edit_bytes=expected_edit_bytes,
        base_files=base_files,
        edit_files=edit_files,
    )


def validate_sample(
    staged: dict,
    phase: str,
    row: dict,
    out: bytes,
    err: bytes,
    *,
    strict_uhm_sha: bool = False,
) -> None:
    case = staged["case"]
    is_verum = staged["engine_kind"] == "verum"
    if case == "uhm-m1":
        ok_oracle, reason = verify_uhm_output(out)
        actual_sha = sha256_bytes(out)
        row["stdout_sha256"] = actual_sha
        row["oracle_detail"] = reason
        if is_verum:
            expected_route = expected_route_for(case, phase)
            # Extract Verum --timings route using measure_interpreter_workloads.confirm
            # against actual out when oracle passed (and enforce route + exit 0).
            expected_for_confirm = out if ok_oracle else b"__ORACLE_MISMATCH__"
            if strict_uhm_sha and actual_sha != UHM_EXPECTED_STDOUT_SHA256:
                expected_for_confirm = b"__SHA_MISMATCH__"
            bench.confirm(
                row,
                out,
                err,
                expected_for_confirm,
                True,
                phase,
                project_cache=True,
            )
            if row.get("route") != expected_route:
                row["ok"] = False
                row["route_mismatch"] = f"expected {expected_route}, got {row.get('route')}"
        else:
            row["ok"] = row["rc"] == 0 and ok_oracle
            if not row["ok"]:
                row["stderr"] = err[:1000].decode(errors="replace")
        return

    expected = (
        staged["expected_edit_bytes"]
        if phase in ("edit", "repeat-edit")
        else staged["expected_bytes"]
    )
    assert expected is not None
    actual = out
    if case == "oscillator":
        row["raw_stdout_sha256"] = sha256_bytes(actual)
        if mixed.DECIMAL.fullmatch(actual) and float(actual) == float(expected):
            out = expected
    if is_verum:
        expected_route = expected_route_for(case, phase)
        bench.confirm(
            row, out, err, expected, staged["is_project"], phase, project_cache=True
        )
        if row.get("route") != expected_route:
            row["ok"] = False
            row["route_mismatch"] = f"expected {expected_route}, got {row.get('route')}"
    else:
        row["ok"] = row["rc"] == 0 and out == expected
        row["stdout_sha256"] = sha256_bytes(out)
        if not row["ok"]:
            row["stderr"] = err[:1000].decode(errors="replace")
    if not row["ok"]:
        row["stdout"] = actual[:300].decode(errors="replace")


JIT_PAIR = {"tier0": "disabled", "native-permitted": "allow-native"}
JIT_BUN = "verum-jit-vs-bun"
JIT_POLICIES = {"verum-jit": JIT_PAIR, JIT_BUN: {"verum": "allow-native"}}
BUN_PAIR = ("verum", "bun")


def valid_jit_report(report: object, policy: str) -> bool:
    """Check the VM's evidence independently of elapsed time and requested mode."""
    if not isinstance(report, dict) or report.get("run_ok") is not True:
        return False
    if policy not in JIT_PAIR.values() or type(report.get("cache")) is not bool:
        return False
    counters = ("returned", "deoptimized", "code_bytes", "typed_facts", "cache_verified_functions")
    if any(type(report.get(k)) is not int or not 0 <= report[k] < 2**64 for k in counters):
        return False
    enabled = policy == "allow-native"
    if report.get("policy") != ("AllowNative" if enabled else "Disabled"):
        return False
    if report["cache"]:
        if not enabled or not report["typed_facts"] or not report["cache_verified_functions"]:
            return False
        if report["returned"]:
            expected = "returned"
        elif report["deoptimized"]:
            expected = "deoptimized_only"
        else:
            expected = "code_no_exit" if report["code_bytes"] else "cache_no_exit"
    else:
        if any(report[k] for k in ("returned", "deoptimized", "code_bytes", "cache_verified_functions")):
            return False
        expected = "no_cache" if enabled else "disabled"
    return report.get("status") == expected


def record_jit_report(row: dict, err: bytes, policy: str) -> None:
    prefix = b"Baseline JIT "
    lines = [s.strip()[len(prefix):] for s in err.splitlines() if s.strip().startswith(prefix)]
    if not lines:
        return  # Older matched binaries have no observer.
    try:
        report = json.loads(lines[0]) if len(lines) == 1 else None
    except (ValueError, RecursionError):
        report = None
    if not valid_jit_report(report, policy):
        row.update(ok=False, jit_error="invalid, duplicate or inconsistent VM snapshot")
    else:
        row["observed_jit"] = report


def process_environment(home: Path, *, host: str, policy: str | None) -> dict:
    env = projects.environment(home, host=host)
    env.pop("VERUM_BASELINE_JIT", None)
    if policy is not None:
        if host != "verum" or policy not in JIT_PAIR.values():
            raise ValueError("invalid baseline JIT policy")
        env["VERUM_BASELINE_JIT"] = "1" if policy == "allow-native" else "0"
    return env


def run_process_qualification(
    *,
    mode: str,
    runtimes: list[tuple[str, str, Path]],
    cases: tuple[str, ...],
    repeats: int,
    include_edit: bool,
    inputs_dir: Path,
    uhm_dir: Path | None,
    work_dir: Path | None,
    timeout: int,
    calibration_samples: int,
    fixture_rev: str,
    repo_root: Path,
) -> dict:
    """Run interleaved full-process qualification across all requested cases."""
    if repeats < 1 or timeout < 1:
        raise ValueError("repeats and timeout must be positive")
    if len(runtimes) < 1:
        raise ValueError("at least one runtime is required")
    policies = JIT_POLICIES.get(mode, {})
    if mode == JIT_BUN and (
        [(label, kind) for label, kind, _ in runtimes] != [(rt, rt) for rt in BUN_PAIR]
        or len({exe.resolve(strict=True) for _, _, exe in runtimes}) != 2
    ):
        raise ValueError(f"{mode} requires distinct Verum and Bun executables")
    if mode == "verum-jit" and (
        [label for label, _, _ in runtimes] != list(policies)
        or any(kind != "verum" for _, kind, _ in runtimes)
        or len({exe.resolve(strict=True) for _, _, exe in runtimes}) != 1
    ):
        raise ValueError("verum-jit requires the same Verum executable on both sides")

    records: list[dict] = []
    runtime_meta: dict[str, dict] = {}
    with tempfile.TemporaryDirectory(dir=work_dir) as tmp:
        root = Path(tmp).resolve()
        for label, kind, exe in runtimes:
            resolved = exe.resolve(strict=True)
            pre_sha = sha256_file(resolved)
            ver = hosts.version(kind, resolved, root, timeout)
            runtime_meta[label] = dict(
                label=label,
                engine_kind=kind,
                executable=str(resolved),
                size_bytes=resolved.stat().st_size,
                sha256=pre_sha,
                version=ver,
                unit="process",
            )
            if label in policies:
                runtime_meta[label]["requested_jit"] = policies[label]
            records.append(dict(kind="runtime", **runtime_meta[label]))

        if mode == JIT_BUN and len({r["sha256"] for r in runtime_meta.values()}) != 2:
            raise ValueError(f"{mode} requires different Verum and Bun binaries")
        manifest = dict(
            kind="manifest",
            schema=SCHEMA,
            mode=mode,
            unit="process",
            os=platform.platform(),
            machine=platform.machine(),
            repo_rev=git_rev(repo_root),
            uhm_rev=git_rev(uhm_dir) if uhm_dir and uhm_dir.exists() else None,
            fixture_rev=fixture_rev,
            cases=list(cases),
            repeats=repeats,
            include_edit=include_edit,
            calibration_samples=calibration_samples,
            loadavg_start=host_loadavg(),
            runtimes=list(runtime_meta.keys()),
        )
        records.append(manifest)

        all_ok = True
        for case in cases:
            staged_map: dict[str, dict] = {}
            for label, kind, exe in runtimes:
                st = stage_case(
                    case,
                    label,
                    kind,
                    exe.resolve(strict=True),
                    root / case,
                    inputs_dir,
                    uhm_dir,
                    calibration_samples,
                )
                staged_map[label] = st
                records.append(
                    dict(
                        kind="inputs",
                        case=case,
                        runtime=label,
                        engine_kind=kind,
                        command=st["cmd"],
                        sources_sha256=st["sources_sha256"],
                        **({"sources": st["sources"]} if mode == JIT_BUN else {}),
                        oracle=st["oracle"],
                    )
                )

            phases = ["clean", *(["repeat"] * repeats)]
            if include_edit and case in CALIBRATION_CASES:
                phases.extend(["edit", "repeat-edit"])

            interrupted: dict[str, int] = {}
            labels = [label for label, _, _ in runtimes]
            for step_idx, phase in enumerate(phases):
                # Alternate order cleanly across repetitions (A,B then B,A ...)
                pos = step_idx % len(labels)
                order = labels[pos:] + labels[:pos]
                for label in order:
                    st = staged_map[label]
                    if phase == "edit" and st["edit_files"] is not None:
                        edit_hashes = projects.stage(
                            st["app"], st["base_files"], st["edit_files"]
                        )
                        records.append(
                            dict(
                                kind="edit",
                                case=case,
                                runtime=label,
                                changed_files=edit_hashes,
                            )
                        )
                    if label in interrupted:
                        row = dict(
                            ok=False,
                            rc=None,
                            skipped_after_failure=interrupted[label],
                        )
                    else:
                        env_host = "verum" if st["engine_kind"] == "verum" else "bun"
                        try:
                            row, out, err = bench.observe(
                                st["cmd"],
                                st["app"],
                                st["home"],
                                timeout,
                                environment=partial(
                                    process_environment, host=env_host, policy=policies.get(label)
                                ),
                            )
                        except concurrent.futures.TimeoutError:
                            row = dict(ok=False, rc=None, timeout_s=timeout)
                            interrupted[label] = step_idx
                        else:
                            validate_sample(st, phase, row, out, err, strict_uhm_sha=bool(policies))
                            if label in policies:
                                record_jit_report(row, err, policies[label])
                                if mode == JIT_BUN and "observed_jit" not in row:
                                    row["ok"] = False
                            if mode == JIT_BUN and case == "uhm-m1" and row["ok"]:
                                row["uhm_stdout"] = out.decode("ascii", errors="replace")
                            if not row["ok"] and phase in ("clean", "edit"):
                                interrupted[label] = step_idx
                    if label in policies:
                        row["requested_jit"] = policies[label]
                    all_ok &= bool(row.get("ok", False))
                    records.append(
                        dict(
                            kind="sample",
                            unit="process",
                            case=case,
                            runtime=label,
                            engine_kind=st["engine_kind"],
                            runtime_sha256=runtime_meta[label]["sha256"],
                            phase=phase,
                            step_index=step_idx,
                            order_position=order.index(label),
                            loadavg=host_loadavg(),
                            **row,
                        )
                    )

        # Post-run immutability check on all binaries.
        post_digests = {}
        for label, _, exe in runtimes:
            post_sha = sha256_file(exe.resolve(strict=True))
            post_digests[label] = post_sha
            if post_sha != runtime_meta[label]["sha256"]:
                all_ok = False
        records.append(
            dict(
                kind="footer",
                ok=all_ok,
                loadavg_end=host_loadavg(),
                post_runtime_sha256=post_digests,
            )
        )

    return dict(schema=SCHEMA, ok=all_ok, records=records)


def summarize_jit_by_phase(rows: list[dict], policy: str) -> dict:
    """Count VM reports per recorded phase, independently of timing eligibility."""
    phases = {}
    for row in rows:
        counts = phases.setdefault(
            row["phase"], dict(valid=0, missing=0, invalid=0, statuses={})
        )
        report = row.get("observed_jit")
        if "jit_error" in row:
            # record_jit_report discards malformed or duplicate snapshots.
            counts["invalid"] += 1
        elif "observed_jit" not in row:
            counts["missing"] += 1
        elif (
            row.get("engine_kind") != "verum"
            or row.get("requested_jit") != policy
            or not valid_jit_report(report, policy)
        ):
            counts["invalid"] += 1
        else:
            counts["valid"] += 1
            statuses = counts["statuses"]
            status = report["status"]
            statuses[status] = statuses.get(status, 0) + 1
    return phases


def summarize_bundle(bundle: dict) -> dict:
    """Compute per-case summary medians and paired bootstrap CIs (never mixing units)."""
    records = bundle["records"]
    manifest = next(r for r in records if r["kind"] == "manifest")
    samples = [r for r in records if r["kind"] == "sample"]
    runtimes = manifest["runtimes"]

    cases_summary: dict[str, dict] = {}
    for case in manifest["cases"]:
        case_rows = [s for s in samples if s["case"] == case]
        per_rt: dict[str, dict] = {}
        for rt in runtimes:
            rt_rows = [s for s in case_rows if s["runtime"] == rt]
            clean = [s for s in rt_rows if s["phase"] == "clean"]
            reps = [s for s in rt_rows if s["phase"] == "repeat"]
            edit = [s for s in rt_rows if s["phase"] == "edit"]
            rep_edit = [s for s in rt_rows if s["phase"] == "repeat-edit"]
            ok_reps = [s for s in reps if s.get("ok")]
            per_rt[rt] = dict(
                clean_wall_ms=clean[0].get("process_ms") if clean and clean[0].get("ok") else None,
                clean_cpu_ms=clean[0].get("cpu_ms") if clean and clean[0].get("ok") else None,
                repeat_count=len(ok_reps),
                repeat_wall_median_ms=(
                    round(statistics.median(s["process_ms"] for s in ok_reps), 3)
                    if ok_reps
                    else None
                ),
                repeat_cpu_median_ms=(
                    round(statistics.median(s["cpu_ms"] for s in ok_reps), 3)
                    if ok_reps
                    else None
                ),
                repeat_rss_median_mib=(
                    round(
                        statistics.median(s["peak_rss_bytes"] for s in ok_reps) / (1024 * 1024),
                        2,
                    )
                    if ok_reps and all(s.get("peak_rss_bytes") is not None for s in ok_reps)
                    else None
                ),
                edit_wall_ms=edit[0].get("process_ms") if edit and edit[0].get("ok") else None,
                repeat_edit_wall_ms=(
                    rep_edit[0].get("process_ms") if rep_edit and rep_edit[0].get("ok") else None
                ),
            )
            policy = JIT_POLICIES.get(manifest["mode"], {}).get(rt)
            if policy:
                per_rt[rt]["jit_by_phase"] = summarize_jit_by_phase(rt_rows, policy)
        paired = None
        if len(runtimes) == 2:
            a_rt, b_rt = runtimes
            a_by_step = {
                s["step_index"]: s
                for s in case_rows
                if s["runtime"] == a_rt and s["phase"] == "repeat" and s.get("ok")
            }
            b_by_step = {
                s["step_index"]: s
                for s in case_rows
                if s["runtime"] == b_rt and s["phase"] == "repeat" and s.get("ok")
            }
            common = sorted(set(a_by_step) & set(b_by_step))
            if common:
                wall_ratios = [
                    a_by_step[i]["process_ms"] / b_by_step[i]["process_ms"]
                    for i in common
                    if b_by_step[i]["process_ms"] > 0
                ]
                cpu_ratios = [
                    a_by_step[i]["cpu_ms"] / b_by_step[i]["cpu_ms"]
                    for i in common
                    if b_by_step[i]["cpu_ms"] > 0
                ]
                paired = dict(
                    numerator=a_rt,
                    denominator=b_rt,
                    wall=bootstrap_ratio_ci(wall_ratios) if wall_ratios else None,
                    cpu=bootstrap_ratio_ci(cpu_ratios) if cpu_ratios else None,
                )
        cases_summary[case] = dict(
            runtimes=per_rt,
            paired_repeat_ratio=paired,
            balanced_repeat_ratio=(
                balanced_repeat_ratio(case_rows, runtimes, manifest["repeats"])
                if len(runtimes) == 2 else None
            ),
        )

    return dict(
        schema=SCHEMA,
        mode=manifest["mode"],
        unit=manifest["unit"],
        repo_rev=manifest.get("repo_rev"),
        fixture_rev=manifest.get("fixture_rev"),
        repeats=manifest["repeats"],
        cases=cases_summary,
    )


def is_digest(value: object) -> bool:
    return isinstance(value, str) and re.fullmatch(r"[a-f0-9]{64}", value) is not None


def changed_source(edit: dict, inputs: dict) -> bool:
    name, digest = next(iter(edit["changed_files"].items()))
    sources = inputs.get((edit["case"], edit["runtime"]), {}).get("sources", {})
    return isinstance(sources, dict) and name in sources and is_digest(digest) and sources[name] != digest


def check_comparison_inputs(case: str, inputs: dict, runtimes: dict) -> list[str]:
    """Different languages may share data and oracles, but not source hashes."""
    errors = []
    vr, js = (inputs.get((case, label), {}) for label in BUN_PAIR)
    for label, row in zip(BUN_PAIR, (vr, js)):
        exe = runtimes.get(label, {}).get("executable")
        if label == "verum":
            entry = "." if case in PROJECT_CASES else "main.vr"
            command = [exe, "run", "--interp", "--timings", entry]
        else:
            entry = "main.js" if case == "hello" else "main.mjs"
            command = [exe, entry]
        sources = row.get("sources", {})
        if (
            row.get("engine_kind") != label or not exe or row.get("command") != command
            or not isinstance(sources, dict) or ("verum.toml" if entry == "." else entry) not in sources
            or not all(is_digest(v) for v in sources.values())
            or row.get("sources_sha256") != source_digest(sources)
        ):
            errors.append(f"inconsistent inputs for {case} on {label}")
    if case.startswith(("routes-", "outline-")):
        if errors:
            return errors
        data = vr["sources"].get("input.txt")
        if not is_digest(data) or data != js.get("sources", {}).get("input.txt"):
            errors.append(f"different input data for {case}")
    oracle = vr.get("oracle", {})
    if not isinstance(oracle, dict):
        return errors + [f"invalid oracle for {case}"]
    if case == "uhm-m1":
        valid = oracle == dict(kind="uhm-m1-31-values", verum_stdout_sha256=UHM_EXPECTED_STDOUT_SHA256)
    else:
        kind = "binary64" if case == "oscillator" else "exact"
        valid = oracle.get("kind") == kind and is_digest(oracle.get("expected_sha256"))
        if case in CALIBRATION_CASES:
            valid = valid and is_digest(oracle.get("expected_edit_sha256"))
    if not valid or oracle != js.get("oracle"):
        errors.append(f"wrong or divergent oracle for {case}")
    return errors


def verify_bundle(
    bundle: dict,
    *,
    require_full_panel: bool = True,
    expected_fixture_rev: str | None = None,
    expected_runtime_sha256: dict[str, str] | None = None,
    expected_input_sha256: dict[tuple[str, str], str] | None = None,
) -> list[str]:
    """Fail-closed verifier rejecting tampered, incomplete, or mixed-unit runs."""
    errors: list[str] = []
    if bundle.get("schema") != SCHEMA:
        errors.append(f"unsupported schema {bundle.get('schema')!r}")
        return errors
    records = bundle.get("records")
    if not isinstance(records, list) or not records:
        errors.append("missing records list")
        return errors

    manifests = [r for r in records if r.get("kind") == "manifest"]
    footers = [r for r in records if r.get("kind") == "footer"]
    if len(manifests) != 1:
        errors.append(f"expected exactly 1 manifest, found {len(manifests)}")
        return errors
    if len(footers) != 1:
        errors.append(f"expected exactly 1 footer, found {len(footers)}")
        return errors
    manifest = manifests[0]
    footer = footers[0]

    manifest_unit = manifest.get("unit")
    if manifest_unit not in ("process", "vm_entry"):
        errors.append(f"invalid manifest unit {manifest_unit!r}")

    if expected_fixture_rev and manifest.get("fixture_rev") != expected_fixture_rev:
        errors.append(
            f"fixture_rev mismatch: {manifest.get('fixture_rev')} != {expected_fixture_rev}"
        )

    cases = list(manifest.get("cases", []))
    if require_full_panel:
        missing = [c for c in ALL_CASES if c not in cases]
        if missing:
            errors.append(f"incomplete panel; missing cases: {missing}")

    runtimes: dict[str, dict] = {}
    for r in records:
        if r.get("kind") == "runtime":
            label = r.get("label")
            if label in runtimes:
                errors.append(f"duplicate runtime record {label!r}")
            runtimes[label] = r
            if r.get("unit") != manifest_unit:
                errors.append(
                    f"mixed unit on runtime {label!r}: {r.get('unit')!r} != {manifest_unit!r}"
                )

    declared_runtimes = list(manifest.get("runtimes", []))
    if set(runtimes) != set(declared_runtimes):
        errors.append(
            f"runtime set mismatch: manifest={declared_runtimes} vs records={sorted(runtimes)}"
        )

    mode = manifest.get("mode")
    policies = JIT_POLICIES.get(mode, {})
    jit_pair = mode == "verum-jit"
    jit_bun = mode == JIT_BUN
    if jit_pair:
        if declared_runtimes != list(JIT_PAIR) or any(
            r.get("engine_kind") != "verum" or r.get("requested_jit") != JIT_PAIR.get(label)
            for label, r in runtimes.items()
        ):
            errors.append("invalid JIT runtime pair")
        if len({(r.get("sha256"), r.get("executable")) for r in runtimes.values()}) != 1:
            errors.append("JIT pair must use one binary")
    elif jit_bun:
        if (
            declared_runtimes != list(BUN_PAIR) or manifest_unit != "process"
            or any(r.get("engine_kind") != label for label, r in runtimes.items())
            or runtimes.get("verum", {}).get("requested_jit") != policies["verum"]
            or "requested_jit" in runtimes.get("bun", {})
            or any(not isinstance(r.get("version"), str) or not r["version"].strip()
                   for r in runtimes.values())
            or len({r.get("executable") for r in runtimes.values()}) != 2
            or any(not is_digest(r.get("sha256")) for r in runtimes.values())
            or len({r.get("sha256") for r in runtimes.values()}) != 2
        ):
            errors.append("invalid Verum JIT and Bun runtime pair")
        if not cases or len(cases) != len(set(cases)) or not set(cases) <= set(ALL_CASES):
            errors.append("invalid comparison panel")
    elif any("requested_jit" in r for r in runtimes.values()):
        errors.append("unexpected JIT policy outside verum-jit mode")

    # Verify post-run binary immutability and optional expected hashes.
    post_shas = footer.get("post_runtime_sha256", {})
    for label, r in runtimes.items():
        pre_sha = r.get("sha256")
        if not pre_sha or post_shas.get(label) != pre_sha:
            errors.append(f"runtime binary changed during run for {label!r}")
        if expected_runtime_sha256 and label in expected_runtime_sha256:
            if pre_sha != expected_runtime_sha256[label]:
                errors.append(
                    f"unexpected tool binary hash for {label!r}: {pre_sha} != {expected_runtime_sha256[label]}"
                )

    # Verify inputs records exist for every (case, runtime).
    input_map: dict[tuple[str, str], dict] = {}
    for r in records:
        if r.get("kind") == "inputs":
            key = (r.get("case"), r.get("runtime"))
            if key in input_map:
                errors.append(f"duplicate inputs record for {key}")
            input_map[key] = r
            if expected_input_sha256 and key in expected_input_sha256:
                if r.get("sources_sha256") != expected_input_sha256[key]:
                    errors.append(
                        f"tampered inputs for {key}: {r.get('sources_sha256')} != {expected_input_sha256[key]}"
                    )
    for case in cases:
        if jit_pair:
            a, b = (input_map.get((case, label), {}) for label in JIT_PAIR)
            if not a.get("sources_sha256") or any(
                a.get(field) != b.get(field) for field in ("sources_sha256", "oracle", "command")
            ):
                errors.append(f"JIT pair has different inputs for {case}")
        if jit_bun:
            errors.extend(check_comparison_inputs(case, input_map, runtimes))
        for label in declared_runtimes:
            if (case, label) not in input_map:
                errors.append(f"missing inputs record for ({case}, {label})")

    if jit_bun and (
        type(manifest.get("repeats")) is not int or not 1 <= manifest["repeats"] <= len(records)
        or type(manifest.get("include_edit")) is not bool
    ):
        return errors + ["invalid comparison schedule"]
    repeats = int(manifest.get("repeats", 0))
    include_edit = bool(manifest.get("include_edit", False))
    if policies:
        for case in cases:
            edits = [r for r in records if r.get("kind") == "edit" and r.get("case") == case]
            if include_edit and case in CALIBRATION_CASES:
                if (
                    len(edits) != 2
                    or {r.get("runtime") for r in edits} != set(declared_runtimes)
                    or any(not isinstance(r.get("changed_files"), dict) or len(r["changed_files"]) != 1
                           for r in edits)
                    or (jit_pair and edits[0]["changed_files"] != edits[1]["changed_files"])
                    or (jit_bun and any(not changed_source(r, input_map) for r in edits))
                ):
                    errors.append(f"JIT pair has missing or different source edit for {case}")
            elif edits:
                errors.append(f"unexpected source edit for {case}")
    samples = [r for r in records if r.get("kind") == "sample"]
    if jit_bun:
        # Per-host sequences alone cannot establish which measurements were paired.
        for i in range(0, len(samples), 2):
            pair = samples[i:i + 2]
            if (
                [s.get("order_position") for s in pair] != [0, 1]
                or pair[0].get("case") != pair[1].get("case")
                or pair[0].get("step_index") != pair[1].get("step_index")
            ):
                errors.append("missing or out-of-order Verum JIT and Bun pair")
                break
    by_case_rt: dict[tuple[str, str], list[dict]] = {}
    observed = any("observed_jit" in s for s in samples)
    if observed and not policies:
        errors.append("unexpected JIT observations outside verum-jit mode")
    for s in samples:
        if s.get("unit") != manifest_unit:
            errors.append(
                f"mixed measurement unit in sample ({s.get('case')}, {s.get('runtime')}): "
                f"{s.get('unit')!r} != {manifest_unit!r}"
            )
        label = s.get("runtime")
        if jit_bun:
            if (
                s.get("engine_kind") != label or s.get("case") not in cases or s.get("rc") != 0
                or s.get("ok") is not True
            ):
                errors.append("unexpected comparison sample")
                continue
            for metric in ("process_ms", "cpu_ms"):
                value = s.get(metric)
                if type(value) not in (float, int) or not math.isfinite(value) or value <= 0:
                    errors.append(f"invalid {metric} for {label!r}")
            if label == "bun" and ("observed_jit" in s or "jit_error" in s):
                errors.append("unexpected JIT observation for Bun")
            if s.get("case") == "uhm-m1":
                output = s.get("uhm_stdout")
                if (
                    not isinstance(output, str) or not output.isascii()
                    or s.get("stdout_sha256") != sha256_bytes(output.encode())
                    or not verify_uhm_output(output.encode())[0]
                ):
                    errors.append(f"invalid UHM output for {label!r}")
        if label in policies:
            require_snapshot = jit_bun or observed
            if "jit_error" in s or (
                require_snapshot and not valid_jit_report(s.get("observed_jit"), policies[label])
            ):
                errors.append(f"missing or inconsistent JIT observation for {label!r}")
            if s.get("requested_jit") != policies[label] or s.get("engine_kind") != "verum":
                errors.append(f"JIT policy mismatch for {label!r}")
            if s.get("case") == "uhm-m1" and s.get("stdout_sha256") != UHM_EXPECTED_STDOUT_SHA256:
                errors.append("wrong UHM output for JIT pair")
        elif "requested_jit" in s:
            errors.append("unexpected sample JIT policy")
        if label not in runtimes:
            errors.append(f"unknown runtime in sample: {label!r}")
            continue
        if s.get("runtime_sha256") != runtimes[label].get("sha256"):
            errors.append(
                f"changed tool hash in sample ({s.get('case')}, {label}): "
                f"{s.get('runtime_sha256')} != {runtimes[label].get('sha256')}"
            )
        if not s.get("ok"):
            errors.append(
                f"failed sample ({s.get('case')}, {label}, {s.get('phase')}, step={s.get('step_index')})"
            )
        if s.get("phase") not in ("clean", "repeat", "edit", "repeat-edit"):
            errors.append(f"invalid sample phase for {label!r}")
            continue
        if s.get("engine_kind") == "verum":
            exp_route = expected_route_for(s["case"], s["phase"])
            if s.get("route") != exp_route:
                errors.append(
                    f"wrong/skipped route for ({s.get('case')}, {label}, {s.get('phase')}): "
                    f"got {s.get('route')!r}, expected {exp_route!r}"
                )
        inp = input_map.get((s.get("case"), label))
        oracle = inp.get("oracle") if inp else None
        if isinstance(oracle, dict) and (
            oracle.get("kind") == "exact" or (jit_bun and s.get("case") == "oscillator")
        ):
            edited = s.get("phase") in ("edit", "repeat-edit")
            exp_sha = oracle.get("expected_edit_sha256" if edited else "expected_sha256")
            if s.get("stdout_sha256") != exp_sha:
                errors.append(
                    f"wrong output hash for ({s.get('case')}, {label}, {s.get('phase')}): "
                    f"{s.get('stdout_sha256')} != {exp_sha}"
                )
        by_case_rt.setdefault((s["case"], label), []).append(s)

    for case in cases:
        expected_phases = ["clean", *(["repeat"] * repeats)]
        if include_edit and case in CALIBRATION_CASES:
            expected_phases.extend(["edit", "repeat-edit"])
        for label in declared_runtimes:
            sequence = by_case_rt.get((case, label), [])
            got = [s.get("phase") for s in sequence]
            if policies and any(
                s.get("step_index") != i
                or s.get("order_position") != (i + declared_runtimes.index(label)) % 2
                for i, s in enumerate(sequence)
            ):
                errors.append(f"wrong JIT pair order for ({case}, {label})")
            if got != expected_phases:
                errors.append(
                    f"missing/extra phases for ({case}, {label}): got {got}, expected {expected_phases}"
                )

    if not footer.get("ok") or not bundle.get("ok"):
        errors.append("bundle/footer marked not ok")

    return errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_run = sub.add_parser("run", help="Run 9-workload + hello qualification")
    p_run.add_argument("--mode", choices=("verum-vs-bun", "verum-aa", "verum-paired", *JIT_POLICIES), required=True)
    p_run.add_argument("--verum", required=True, type=Path, help="Primary Verum CLI binary")
    p_run.add_argument("--candidate", type=Path, help="Candidate Verum CLI (for verum-paired)")
    p_run.add_argument("--bun", type=Path, help="Bun binary for cross-runtime comparisons")
    p_run.add_argument("--uhm-dir", type=Path, default=Path("/Users/taaliman/projects/oldman/synarcai/omega/uhm_core"))
    p_run.add_argument("--inputs", type=Path, help="Pre-prepared mixed_workloads inputs dir")
    p_run.add_argument("--fixture-rev", default=DEFAULT_FIXTURE_REV)
    p_run.add_argument("--cases", nargs="+", choices=ALL_CASES, default=list(ALL_CASES))
    p_run.add_argument("--repeats", type=int, default=6)
    p_run.add_argument("--calibration-samples", type=int, default=CALIBRATION_SPEC[2])
    p_run.add_argument("--no-edit", action="store_true")
    p_run.add_argument("--timeout", type=int, default=240)
    p_run.add_argument("--work-dir", type=Path)
    p_run.add_argument("--out", required=True, type=Path, help="Output JSON bundle path")
    p_run.add_argument("--summary-out", type=Path, help="Optional summary JSON output path")

    p_ver = sub.add_parser("verify", help="Verify a captured qualification bundle (fail-closed)")
    p_ver.add_argument("bundle", type=Path)
    p_ver.add_argument("--allow-partial-panel", action="store_true")
    p_ver.add_argument("--expected-fixture-rev", type=str)

    args = parser.parse_args(argv)
    repo_root = Path(__file__).resolve().parents[2]

    if args.cmd == "verify":
        data = json.loads(args.bundle.read_text(encoding="utf-8"))
        errs = verify_bundle(
            data,
            require_full_panel=not args.allow_partial_panel,
            expected_fixture_rev=args.expected_fixture_rev,
        )
        if errs:
            for e in errs:
                print(f"VERIFY FAIL: {e}", file=sys.stderr)
            return 1
        summary = summarize_bundle(data)
        print(json.dumps(summary, indent=2))
        return 0

    if args.mode in ("verum-vs-bun", JIT_BUN):
        if not args.bun or (args.mode == JIT_BUN and args.candidate):
            parser.error(f"{args.mode} requires --verum and --bun only")
        runtimes = [(rt, rt, getattr(args, rt)) for rt in BUN_PAIR]
    elif args.mode == "verum-aa":
        runtimes = [("verum-a", "verum", args.verum), ("verum-b", "verum", args.verum)]
    elif args.mode == "verum-jit":
        if args.candidate or args.bun:
            parser.error("verum-jit uses only --verum")
        runtimes = [(label, "verum", args.verum) for label in JIT_PAIR]
    else:
        if not args.candidate:
            parser.error("--candidate is required for mode verum-paired")
        runtimes = [("verum-base", "verum", args.verum), ("verum-cand", "verum", args.candidate)]

    if args.work_dir is not None:
        args.work_dir.mkdir(parents=True, exist_ok=True)

    with tempfile.TemporaryDirectory(dir=args.work_dir) as prep_tmp:
        if args.inputs is not None:
            inputs_dir = args.inputs.resolve(strict=True)
        else:
            inputs_dir = Path(prep_tmp) / "inputs"
            subprocess.check_call(
                [
                    sys.executable,
                    "-B",
                    str(SOURCE_DIR / "prepare.py"),
                    "--repo",
                    str(repo_root),
                    "--rev",
                    args.fixture_rev,
                    "--output",
                    str(inputs_dir),
                ]
            )
            subprocess.check_call(
                [
                    sys.executable,
                    "-B",
                    str(SOURCE_DIR / "check.py"),
                    "--output",
                    str(inputs_dir),
                ]
            )
        bundle = run_process_qualification(
            mode=args.mode,
            runtimes=runtimes,
            cases=tuple(args.cases),
            repeats=args.repeats,
            include_edit=not args.no_edit,
            inputs_dir=inputs_dir,
            uhm_dir=args.uhm_dir,
            work_dir=args.work_dir,
            timeout=args.timeout,
            calibration_samples=args.calibration_samples,
            fixture_rev=args.fixture_rev,
            repo_root=repo_root,
        )

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(bundle, indent=2) + "\n", encoding="utf-8")
    summary = summarize_bundle(bundle)
    if args.summary_out:
        args.summary_out.parent.mkdir(parents=True, exist_ok=True)
        args.summary_out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    errs = verify_bundle(
        bundle,
        require_full_panel=(set(args.cases) == set(ALL_CASES)),
        expected_fixture_rev=args.fixture_rev,
    )
    if errs:
        for e in errs:
            print(f"QUALIFICATION FAIL: {e}", file=sys.stderr)
        return 1
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
