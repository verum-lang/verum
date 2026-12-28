#!/usr/bin/env python3
"""Validate a deterministic measure_project_image --entries run, then bound retained heap growth."""

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

U32 = (1 << 32) - 1
U64 = (1 << 64) - 1
MAX_IMAGE = 64 << 20
MAX_STEPS = 1_000_000_000
HEADER = 24  # verum_common::layout::OBJECT_HEADER_SIZE
PHASES = {"read_and_verify", "decompress", "decode_and_validate", "prepare_dispatch", "entry_and_vm"}
HEAP = {
    "allocated", "object_count", "peak_bytes", "collections", "total_allocs", "total_bytes",
    "total_frees", "published_allocs", "published_bytes", "elided_allocs", "elided_bytes",
    "cbgr_validations", "cbgr_failures", "generation_mismatches", "epoch_violations",
}
# Bytes per slot on 64-bit hosts. A (u128, bool) pair can have 8- or 16-byte alignment.
SLOTS = {"boxed_i64": (8,), "boxed_i128": (24, 32), "thin_refs": (16,), "fat_refs": (32,)}
FIXED = {
    "payload_blake3", "vbc_len", "decoded_len", "entry", "entries", "entry_index",
    "retained_image_facts", "max_instructions", "timeout_ms_per_invocation",
    "load_ns", "load_cpu_ns", "load_phases", "ctors_ns", "ctors_cpu_ns",
    "ctor_instructions", "entry_instructions",
}
CHANGING = {
    "invocation", "cumulative_limit", "execution_ns", "execution_cpu_ns",
    "vm_heap", "thread_value_tables",
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unsigned(name, value, minimum=0, maximum=U64):
    require(type(value) is int and minimum <= value <= maximum, f"invalid {name}")


def fields(name, obj, keys):
    require(isinstance(obj, dict) and obj.keys() == keys, f"unexpected fields in {name}")


def unique(pairs):
    obj = dict(pairs)
    require(len(pairs) == len(obj), "duplicate JSON key")
    return obj


def check_size(name, count, size):
    require(0 <= count and count * HEADER <= size <= count * (HEADER + U32),
            f"inconsistent {name} count and bytes")


def check_heap(now, before):
    fields("vm_heap snapshot", now, HEAP)
    for key, value in now.items():
        unsigned(key, value)
        if key not in {"allocated", "object_count"}:
            require(value >= before[key], f"{key} decreased")
    for key in ("cbgr_failures", "generation_mismatches", "epoch_violations"):
        require(now[key] == 0, f"nonzero {key}")
    require(now["object_count"] == now["total_allocs"] - now["total_frees"], "object balance")
    check_size("live", now["object_count"], now["allocated"])
    for unit in ("allocs", "bytes"):
        require(now[f"total_{unit}"] == now[f"published_{unit}"] + now[f"elided_{unit}"],
                f"invalid total_{unit}")
    delta = {key: now[key] - before[key] for key in HEAP}
    for kind in ("published", "elided"):
        check_size(kind, delta[f"{kind}_allocs"], delta[f"{kind}_bytes"])
    # The logical counters include elisions as immediate alloc/free pairs.
    check_size("freed", delta["total_frees"] - delta["elided_allocs"],
               delta["published_bytes"] - delta["allocated"])
    peak = now["peak_bytes"]
    require(now["allocated"] <= peak <= max(before["peak_bytes"], before["allocated"] + delta["total_bytes"])
            and delta["total_bytes"] <= peak * delta["total_allocs"],
            "impossible peak_bytes")


def check_tables(now, before):
    fields("thread_value_tables snapshot", now, SLOTS.keys())
    for key, table in now.items():
        fields(key, table, {"entries", "capacity_bytes"})
        for attr, value in table.items():
            unsigned(f"{key}.{attr}", value)
            if before:
                require(value >= before[key][attr], f"{key}.{attr} decreased")
        capacity = table["capacity_bytes"]
        require(any(capacity % size == 0 and capacity >= size * table["entries"]
                    for size in SLOTS[key]), f"impossible capacity for {key}")


def check_times(row):
    for stage in ("load", "ctors", "execution"):
        unsigned(stage + "_ns", row[stage + "_ns"])
        cpu = stage + "_cpu_ns"
        if row[cpu] is not None:
            unsigned(cpu, row[cpu])
    phases = row["load_phases"]
    fields("load_phases", phases, PHASES)
    for name, phase in phases.items():
        fields(name, phase, {"elapsed_ns", "cpu_ns"})
        unsigned(name + ".elapsed_ns", phase["elapsed_ns"])
        if phase["cpu_ns"] is not None:
            unsigned(name + ".cpu_ns", phase["cpu_ns"])
    require(sum(p["elapsed_ns"] for p in phases.values()) == row["load_ns"], "load_ns mismatch")
    cpu = [p["cpu_ns"] for p in phases.values()]
    if None not in cpu:
        require(sum(cpu) == row["load_cpu_ns"], "load_cpu_ns mismatch")


def check_row(row, invocation, entries, payload, entry, limit):
    fields("summary", row, FIXED | CHANGING)
    require(row["payload_blake3"] == payload and row["entry"] == entry, "wrong payload or entry")
    require(row["retained_image_facts"] is True, "missing retained image facts")
    unsigned("vbc_len", row["vbc_len"], 5, MAX_IMAGE)
    unsigned("decoded_len", row["decoded_len"], 1, MAX_IMAGE)
    unsigned("entry_index", row["entry_index"], 0, U32)
    unsigned("ctor_instructions", row["ctor_instructions"], 0, MAX_STEPS)
    unsigned("entry_instructions", row["entry_instructions"], 1, MAX_STEPS - row["ctor_instructions"])
    for key, expected in (("entries", entries), ("invocation", invocation),
                          ("max_instructions", MAX_STEPS), ("cumulative_limit", limit),
                          ("timeout_ms_per_invocation", 300_000)):
        unsigned(key, row[key], expected, expected)
    check_times(row)
    for key in ("vm_heap", "thread_value_tables"):
        fields(key, row[key], {"after_ctors", "after_entry"})


def analyze(stderr, stdout, expected, *, payload_blake3, entry, entries=12,
            max_growth_bytes=None, max_growth_objects=None):
    """Read two binary streams. expected is the trusted stdout bytes of ONE invocation."""
    require(re.fullmatch(r"[0-9a-f]{64}", payload_blake3), "expected lowercase BLAKE3 hex")
    require(entry == "@script" or (entry.endswith(".main") and all(entry.split("."))),
            "expected @script or a qualified .main")
    unsigned("entries", entries, 2, 256)
    budgets = {"bytes": max_growth_bytes, "objects": max_growth_objects}
    for key, value in budgets.items():
        if value is not None:
            unsigned(f"max_growth_{key}", value)
    limit = MAX_STEPS
    samples = []
    for i in range(1, entries + 1):
        try:
            line = stderr.readline(65537)
            require(len(line) <= 65536 and line.endswith(b"\n"), "missing or oversized JSON line")
            row = json.loads(line.decode("utf-8"), object_pairs_hook=unique)
            check_row(row, i, entries, payload_blake3, entry, limit)
            limit += row["entry_instructions"]
            heap, tables = row["vm_heap"], row["thread_value_tables"]
            fixed = {key: row[key] for key in FIXED}
            check_heap(heap["after_ctors"], dict.fromkeys(HEAP, 0))
            check_tables(tables["after_ctors"], None)
            if i == 1:
                identity = fixed, heap["after_ctors"], tables["after_ctors"]
                previous, previous_tables = identity[1:]
            else:
                require(fixed == identity[0], "image, steps or startup changed")
                require((heap["after_ctors"], tables["after_ctors"]) == identity[1:],
                        "constructor snapshots changed")
            current, current_tables = heap["after_entry"], tables["after_entry"]
            check_heap(current, previous)
            check_tables(current_tables, previous_tables)
            require(stdout.read(len(expected)) == expected, "stdout mismatch")
        except (ValueError, RecursionError) as exc:
            raise ValueError(f"invocation {i}: {exc}") from exc

        samples.append({
            "invocation": i,
            "bytes": current["allocated"], "objects": current["object_count"],
            "delta_bytes": current["allocated"] - previous["allocated"],
            "delta_objects": current["object_count"] - previous["object_count"],
            "peak_bytes": current["peak_bytes"], "cbgr_validations": current["cbgr_validations"],
            "table_entries": sum(t["entries"] for t in current_tables.values()),
            "table_capacity_bytes": sum(t["capacity_bytes"] for t in current_tables.values()),
        })
        previous, previous_tables = current, current_tables

    require(not stderr.read(1), "extra stderr after final invocation")
    require(not stdout.read(1), "extra stdout after final invocation")
    growth = {key: samples[-1][key] - samples[0][key] for key in budgets}
    high = {key: max(s[key] for s in samples) - samples[0][key] for key in budgets}
    exceeded = [key for key, cap in budgets.items() if cap is not None and high[key] > cap]
    return {
        "status": "over_budget" if exceeded else "ok",
        "payload_blake3": payload_blake3, "entry": entry, "entries": entries,
        "entry_index": row["entry_index"], "entry_instructions": row["entry_instructions"],
        "ctor_instructions": row["ctor_instructions"],
        "expected_stdout_sha256": hashlib.sha256(expected).hexdigest(),
        "growth": growth, "max_growth": high, "budgets": budgets, "exceeded": exceeded,
        "samples": samples,
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("stderr", "stdout", "expected"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--payload-blake3", required=True)
    parser.add_argument("--entry", required=True)
    parser.add_argument("--entries", type=int, default=12)
    parser.add_argument("--max-growth-bytes", type=int)
    parser.add_argument("--max-growth-objects", type=int)
    args = vars(parser.parse_args(argv))
    try:
        with args.pop("stderr").open("rb") as stderr, args.pop("stdout").open("rb") as stdout:
            report = analyze(stderr, stdout, args.pop("expected").read_bytes(), **args)
    except (ValueError, OSError) as exc:
        print(f"invalid measurement: {exc}", file=sys.stderr)
        return 2
    print(json.dumps(report, sort_keys=True))
    return int(bool(report["exceeded"]))


if __name__ == "__main__":
    sys.exit(main())
