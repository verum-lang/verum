#!/usr/bin/env python3
"""Validate a deterministic measure_project_image --entries run, then bound retained heap growth."""

import argparse
import hashlib
import heapq
import json
import re
import sys
from collections import Counter, namedtuple
from pathlib import Path

U32 = (1 << 32) - 1
U64 = (1 << 64) - 1
MAX_IMAGE = 64 << 20
MAX_STEPS = 1_000_000_000
HEADER = 24  # verum_common::layout::OBJECT_HEADER_SIZE
UNIT, LIST = 0, 512  # verum_vbc::types::TypeId
PHASES = {"read_and_verify", "decompress", "decode_and_validate", "prepare_dispatch", "entry_and_vm"}
HEAP = {
    "allocated", "object_count", "peak_bytes", "total_allocs", "total_bytes",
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


# A batch, its branch and the blocks that ran within it can all be observed.
# Keep their counts separate. In particular, a store event counts a committed
# block, not its number of SetE instructions or a complete iteration.
EARLY_EXITS = {"due_overflow", "producer_branch", "projection_miss",
               "scalar_guard", "store_guard", "store_poll"}
# A linked backedge points at the producer, but counts the committed
# jump only. It neither enters the producer nor pays for the next call.
GRAPH_EDGES = {"graph_call", "graph_method", "graph_observer_backedge"}
# Private method returns are already included in graph_method. They
# describe ownership at a call site, not an additional instruction.
GRAPH_SUBSETS = {"graph_private_method": "graph_method"}
GRAPH_EVENTS = GRAPH_EDGES | {"graph_store_block", "graph_indexed_load"}
CLOSED_UNITS = ("owner", "turns", "steps")
CLOSED_PREFIX = "iteration_closed_"
CENSUS_LIMIT = 16 << 20
PRODUCER_LIMIT = 5
LOCATION = {"file", "line", "origin", "type_id"}
TRAFFIC = ("objects", "bytes", "retired_objects", "retired_bytes")
ORIGIN = ("function_id", "pc", "caller", "return_pc")
Activity = namedtuple("Activity", "published_objects published_bytes retired_objects retired_bytes "
                                  "delta_objects delta_bytes")


def ledger(rows, name, keys):
    require(type(rows) is list and len(rows) <= 4096, f"invalid {name}")
    counts = {}
    for pair in rows:
        require(type(pair) is list and len(pair) == 2, f"malformed {name} row")
        site, count = pair
        fields(name, site, keys)
        unsigned(name, count, 1)
        for field, value in site.items():
            if field == "reason":
                require(type(value) is str and 0 < len(value) <= 96, "invalid probe reason")
            elif field == "bind_paid":
                require(type(value) is bool, "invalid bind_paid")
            else:
                unsigned(field, value, maximum=U64 if field == "charged_steps" else U32)
        key = tuple(site[k] for k in sorted(keys))
        require(key not in counts, f"duplicate {name} row")
        counts[key] = count
    return counts


def check_bridge(bridge):
    require(type(bridge) is dict and bridge.get("complete") is True, "incomplete CBGR census")
    for field in ("dropped", "mismatches", "double_releases"):
        unsigned(field, bridge.get(field), 0, 0)
    for unit in ("count", "bytes"):
        issued, retired, live, indexed = (f"{p}_{unit}" for p in ("issued", "retired", "live", "indexed"))
        for k in (issued, retired, live, indexed):
            unsigned(k, bridge.get(k))
        require(bridge[issued] - bridge[retired] == bridge[live] == bridge[indexed],
                f"inconsistent CBGR {unit}")
    for field in ("release_attempts", "null_releases", "unknown_releases"):
        unsigned(field, bridge.get(field))
    require(bridge["release_attempts"] == bridge["retired_count"] +
            bridge["null_releases"] + bridge["unknown_releases"], "inconsistent CBGR releases")


def dispatch_key(origin):
    # Use comparable sentinels for deterministic ties, distinct from frame zero.
    if origin is None:
        return ()
    fields("dispatch origin", origin, set(ORIGIN))
    require((origin["caller"] is None) == (origin["return_pc"] is None), "partial caller")
    for field in ORIGIN:
        if field in ("caller", "return_pc") and origin[field] is None:
            continue
        unsigned(field, origin[field], maximum=U32)
    return tuple(-1 if origin[k] is None else origin[k] for k in ORIGIN)


def producer_key(row):
    require(type(row["file"]) is str and 0 < len(row["file"]) <= 4096, "invalid producer file")
    unsigned("producer line", row["line"], 1, U32)
    unsigned("producer type", row["type_id"], maximum=U32)
    return row["file"], row["line"], dispatch_key(row["origin"]), row["type_id"]


def reconcile_transfers(live, sizes, reissues):
    # The only in-place transfer (growth/locals/transfer.rs) issues one
    # LIST descriptor and one UNIT backing together. Only the latter changes
    # type. Retirement still debits the original site and original type.
    changed = 0
    for key, count in live.items():
        if count == sizes[key] == 0:
            continue
        ty = key[-1]
        require(ty in (UNIT, LIST), "producer type balance mismatch")
        other = (*key[:-1], LIST if ty == UNIT else UNIT)
        require(count == -live[other] and sizes[key] == -sizes[other], "producer balance mismatch")
        if ty == UNIT:
            check_size("transferred backing", count, sizes[key])
            changed += count
    require(changed <= reissues // 2, "missing backing transfer")


def producer_ledger(snapshot, heap, shapes):
    """Reconcile publications, live groups and registered objects in a fresh VM."""
    traffic, rows, reissues = (snapshot.get(k) for k in ("traffic", "rows", "reissues"))
    require(type(traffic) is list and len(traffic) <= 65536, "invalid producer traffic")
    require(type(rows) is list and len(rows) <= 262144, "invalid live groups")
    unsigned("reissues", reissues, maximum=heap["elided_allocs"])
    require(reissues % 2 == 0, "incomplete transfer pair")
    unsigned("live objects", heap["object_count"], maximum=3 << 20)
    tagged = 0
    counts = {}
    live, sizes, observed = Counter(), Counter(), Counter()
    for row in traffic:
        fields("traffic", row, LOCATION | set(TRAFFIC))
        key = producer_key(row)
        for field in TRAFFIC:
            unsigned(field, row[field], int(field == "objects"))
        n, size, retired, freed = values = tuple(row[k] for k in TRAFFIC)
        check_size("published", n, size)
        check_size("retired", retired, freed)
        check_size("remaining", n - retired, size - freed)
        # The public file can be a host basename shared by multiple Rust sites.
        if key in counts:
            values = tuple(a + b for a, b in zip(counts[key], values))
        counts[key] = values
        live[key] += n - retired
        sizes[key] += size - freed
    expected = (heap["published_allocs"], heap["published_bytes"],
                heap["total_frees"] - heap["elided_allocs"], heap["published_bytes"] - heap["allocated"])
    require(all(sum(v[i] for v in counts.values()) == total for i, total in enumerate(expected)),
            "traffic disagrees with heap")
    groups = set()
    for row in rows:
        fields("live group", row, LOCATION | {"objects", "bytes", "object_bytes", "reissued"})
        key = producer_key(row)
        n, size = row["objects"], row["object_bytes"]
        unsigned("live group count", n, 1, 3 << 20)
        unsigned("object_bytes", size, HEADER, HEADER + U32)
        unsigned("live group bytes", row["bytes"], n * size, n * size)
        transfer = dispatch_key(row["reissued"])
        group = key, size, transfer
        require(group not in groups, "duplicate live group")
        groups.add(group)
        if transfer:
            require(key[-1] == LIST, "unexpected transfer type")
            tagged += n
        live[key] -= n
        sizes[key] -= n * size
        observed[key[-1], size - HEADER] += n
    # A transferred object may have retired or changed owner outside dispatch.
    require(tagged <= reissues, "impossible transfer count")
    reconcile_transfers(live, sizes, reissues)
    require(observed == shapes, "live groups disagree with registered shapes")
    return counts, reissues


def producer_interval(before, after, elided):
    """Retirement can exceed publication at a site even when the heap grows overall."""
    old, previous = before
    new, reissues = after
    require(old.keys() <= new.keys() and previous <= reissues, "lost producer history")
    require(reissues - previous <= elided, "uncharged transfer")
    changes = {}
    for key, values in new.items():
        n, size, retired, freed = (a - b for a, b in zip(values, old.get(key, (0, 0, 0, 0))))
        check_size("producer publications", n, size)
        check_size("producer retirements", retired, freed)
        if n or retired:
            changes[key] = Activity(n, size, retired, freed, n - retired, size - freed)

    def top(score):
        candidates = ((-score(v), k) for k, v in changes.items() if score(v) > 0)
        result = []
        for _, key in heapq.nsmallest(PRODUCER_LIMIT, candidates):
            file, line, origin, ty = key
            frame = dict(zip(ORIGIN, (None if x == -1 else x for x in origin))) if origin else None
            result.append(dict(file=file, line=line, origin=frame, published_type_id=ty,
                               **changes[key]._asdict()))
        return result

    return dict(active_sites=len(changes), reissues=reissues - previous,
                published_objects=sum(v.published_objects for v in changes.values()),
                published_bytes=sum(v.published_bytes for v in changes.values()),
                retired_objects=sum(v.retired_objects for v in changes.values()),
                retired_bytes=sum(v.retired_bytes for v in changes.values()),
                growth_bytes=sum(max(0, v.delta_bytes) for v in changes.values()),
                release_bytes=sum(max(0, -v.delta_bytes) for v in changes.values()),
                top_published=top(lambda v: v.published_bytes),
                top_growth=top(lambda v: v.delta_bytes), top_release=top(lambda v: -v.delta_bytes))


def census(snapshot, heap, bridge, shapes):
    require(type(shapes) is list and len(shapes) <= 16384, "invalid allocation shapes")
    count = size = 0
    seen = {}
    for shape in shapes:
        require(type(shape) is list and len(shape) == 3, "invalid allocation shape")
        ty, payload, objects = shape
        unsigned("type", ty, maximum=U32)
        unsigned("payload", payload, maximum=U32)
        unsigned("multiplicity", objects, 1)
        require((ty, payload) not in seen, "duplicate allocation shape")
        seen[ty, payload] = objects
        count += objects
        size += objects * (HEADER + payload)
    require((count, size) == (heap["object_count"], heap["allocated"]), "shape totals mismatch")
    require(type(snapshot) is dict and snapshot.get("complete") is True, "incomplete heap census")
    check_bridge(bridge)
    for field in ("dropped", "mismatches", "iteration_losses", "variant_losses"):
        unsigned(field, snapshot.get(field), 0, 0)
    for unit, key in (("bytes", "allocated"), ("objects", "object_count")):
        for prefix in ("tracked_", "live_"):
            unsigned(prefix + unit, snapshot.get(prefix + unit), heap[key], heap[key])

    probes = ledger(snapshot.get("iteration_probes"), "probe", {"caller", "target", "header", "reason"})
    runs = ledger(snapshot.get("iteration_runs"), "run", {
        "caller", "target", "header", "return_pc", "bind_paid", "requested_turns",
        "projected_turns", "full_turns", "exit_pc", "scheduled_steps", "charged_steps",
        "carried_turns", "forwarded_lanes", "saved_writes",
    })
    admitted = Counter()
    full = projected = stopped = charged = 0
    for run, n in snapshot["iteration_runs"]:
        turns = run["projected_turns"]
        reason = "batch_warm" if run["bind_paid"] else "batch_physical"
        admitted[run["caller"], run["header"], reason, run["target"]] += n
        require(run["return_pc"] > run["header"] and run["scheduled_steps"] and run["charged_steps"],
                "invalid batch edge or cost")
        require(run["full_turns"] < turns or run["exit_pc"] == run["header"], "missing backedge")
        charged += n * run["charged_steps"]
        # measure_project_image runs with a live deadline and no cancellation flag.
        require(0 < turns <= run["requested_turns"] <= 64
                and 0 <= turns - run["full_turns"] <= 1
                and run["carried_turns"] < turns, "invalid batch turns")
        carried = run["carried_turns"]
        require(run["saved_writes"] >= carried and
                (carried or not (run["saved_writes"] or run["forwarded_lanes"])), "invalid carry")
        if run["full_turns"] == turns:
            require(run["charged_steps"] + int(run["bind_paid"]) <= turns * run["scheduled_steps"],
                    "backedge cost exceeds schedule")
            if turns < run["requested_turns"]:
                stopped += n
        full += n * run["full_turns"]
        projected += n * turns
    early = snapshot.get("iteration_early_exits")
    fields("early exits", early, EARLY_EXITS | {"terminal_committed"})
    for key in EARLY_EXITS:
        unsigned(key, early[key])
    require(sum(early[k] for k in EARLY_EXITS) == stopped, "early exits disagree with batches")
    terminals = early["terminal_committed"]
    unsigned("terminal_committed", terminals, 0, early["producer_branch"])
    batches = sum(runs.values())
    frames = projected + terminals
    unsigned("iteration_batches", snapshot.get("iteration_batches"), batches, batches)
    unsigned("elided_method_frames", snapshot.get("elided_method_frames"), frames, frames)
    totals = dict(batches=batches, full_turns=full, projected_turns=projected,
                  elided_method_frames=frames, batch_charged_steps=charged, **early)
    for (caller, pc, reason, target), count in probes.items():
        if reason in GRAPH_SUBSETS:
            parent = (caller, pc, GRAPH_SUBSETS[reason], target)
            require(count <= probes.get(parent, 0), "unmatched private method")
    if "closed_flow_version" in snapshot:
        unsigned("closed_flow_version", snapshot["closed_flow_version"], 1, 1)
    graph = probes, runs, totals, admitted, snapshot.get("closed_flow_version")
    return graph, producer_ledger(snapshot, heap, seen)


def closed_interval(previous, current, steps, version):
    """A closed commit pays for New through cleanup, including nested calls."""
    def empty():
        return dict.fromkeys(CLOSED_UNITS, 0)

    def check(counts):
        owners, turns, paid = (counts[k] for k in CLOSED_UNITS)
        # payloads() requires 1..=64 productive turns. Even a single
        # productive turn also pays for construction and terminal cleanup.
        require(0 <= owners <= turns <= 64 * owners and turns + owners <= paid
                and bool(owners) == bool(paid), "inconsistent closed iteration counts")

    sites = {}
    for key, count in current.items():
        caller, header, reason, target = key
        if not reason.startswith(CLOSED_PREFIX):
            continue
        unit = reason[len(CLOSED_PREFIX):]
        flow = unit.startswith("flow_")
        if flow:
            require(version == 1, "missing closed flow version")
            unit = unit[len("flow_"):]
        require(unit in CLOSED_UNITS, "unknown closed iteration counter")
        delta = count - previous.get(key, 0)
        if delta:
            site = (caller, header, target)
            if site not in sites:
                sites[site] = (empty(), empty())
            aggregate, subset = sites[site]
            counts = subset if flow else aggregate
            counts[unit] = delta

    total, linked = empty(), empty()
    rows = []
    for (caller, header, target), (all_paths, graph) in sorted(sites.items()):
        # Verify both parts at the same site in this interval. A large
        # linear count at an earlier entry cannot cover a later excess.
        check(graph)
        check({k: all_paths[k] - graph[k] for k in CLOSED_UNITS})
        for k in CLOSED_UNITS:
            total[k] += all_paths[k]
            linked[k] += graph[k]
        rows.append(dict(caller=caller, header=header, target=target, total=all_paths,
                         flow=graph if version else None))
    require(total["steps"] <= steps, "closed iterations exceed instruction count")
    return dict(total=total, flow=linked if version else None, sites=rows)


def graph_interval(before, after, steps):
    require(before[4] == after[4], "closed flow version changed")
    for old, new in zip(before[:2], after[:2]):
        require(all(new.get(k, 0) >= n for k, n in old.items()), "census counter went backwards")
    delta = {k: v - before[2][k] for k, v in after[2].items()}
    require(all(0 <= v <= steps for v in delta.values()), "inconsistent graph interval")
    require(delta["terminal_committed"] <= delta["producer_branch"], "invalid terminal interval")
    for k, total in after[3].items():
        attempts = after[0].get(k, 0) - before[0].get(k, 0)
        require(total - before[3].get(k, 0) <= attempts, "batch missing a matching probe")
    events = dict.fromkeys(sorted(GRAPH_EVENTS), 0)
    subsets = dict.fromkeys(sorted(GRAPH_SUBSETS), 0)
    sites = []
    for key, n in sorted(after[0].items()):
        caller, pc, reason, target = key
        if reason in GRAPH_SUBSETS:
            count = n - before[0].get(key, 0)
            parent = (caller, pc, GRAPH_SUBSETS[reason], target)
            require(count <= after[0].get(parent, 0) - before[0].get(parent, 0),
                    "private count exceeds method calls at this site in this interval")
            subsets[reason] += count
        elif reason.startswith("graph_"):
            require(reason in events, "unknown graph event")
            count = n - before[0].get(key, 0)
            if count:
                require(reason in GRAPH_EDGES or target == caller, "foreign local graph target")
                events[reason] += count
                sites.append(dict(caller=caller, pc=pc, target=target, event=reason, count=count))
    require(sum(events.values()) <= steps, "too many graph publications")
    for site in sites:
        if site["event"] == "graph_method":
            key = (site["caller"], site["pc"], "graph_private_method", site["target"])
            private = after[0].get(key, 0) - before[0].get(key, 0)
            if private:
                site["private_count"] = private
    closed = closed_interval(before[0], after[0], steps, after[4])
    # Closed execution replaces the ordinary batches for that scope.
    # Nested calls and stores are already included in these two charges.
    require(closed["total"]["steps"] + delta["batch_charged_steps"] <= steps,
            "closed and batch charges exceed instruction count")
    return dict(**delta, **events, **subsets, sites=sites, closed=closed)


def graph_snapshots(row):
    # Consume only the explicitly requested diagnostic fields. The regular
    # timing path keeps its original closed schema and smaller line bound.
    require(type(row) is dict, "missing graph report")
    extras = []
    for k in ("heap_census", "cbgr_user_census", "registered_shapes"):
        extra = row.pop(k, None)
        expected = {"after_ctors", "after_entry"}
        if k == "registered_shapes":
            expected.add("header_bytes")
            require(type(extra) is dict, "missing shapes")
            unsigned("header_bytes", extra.get("header_bytes"), HEADER, HEADER)
        fields(k, extra, expected)
        extras.append(extra)
    return extras


def analyze(stderr, stdout, expected, *, payload_blake3, entry, entries=12,
            max_growth_bytes=None, max_growth_objects=None, graph_census=False,
            max_growth_table_entries=None, max_growth_table_capacity_bytes=None):
    """Accept fixed stdout bytes or ordered (first fixture slot, steps, stdout) references.

    A changing workload needs an independent step count for every fixture. Never
    infer the reference from the run whose retention is being assessed.
    """
    require(re.fullmatch(r"[0-9a-f]{64}", payload_blake3), "expected lowercase BLAKE3 hex")
    require(entry == "@script" or (entry.endswith(".main") and all(entry.split("."))),
            "expected @script or a qualified .main")
    unsigned("entries", entries, 2, 256)
    varying = not isinstance(expected, bytes)
    if varying:
        require(isinstance(expected, (tuple, list)) and len(expected) == entries,
                "one reference per invocation required")
        for index, reference in enumerate(expected):
            require(isinstance(reference, tuple) and len(reference) == 3, "bad fixture reference")
            slot, steps, output = reference
            unsigned("first fixture slot", slot, 0, index)
            unsigned("reference steps", steps, 1, MAX_STEPS)
            require(isinstance(output, bytes) and expected[slot] == reference,
                    "inconsistent reference for repeated fixture")
    budgets = {"bytes": max_growth_bytes, "objects": max_growth_objects}
    if max_growth_table_entries is not None:
        budgets["table_entries"] = max_growth_table_entries
    if max_growth_table_capacity_bytes is not None:
        budgets["table_capacity_bytes"] = max_growth_table_capacity_bytes
    for key, value in budgets.items():
        if value is not None:
            unsigned(f"max_growth_{key}", value)
    limit = MAX_STEPS
    samples = []
    line_limit = CENSUS_LIMIT if graph_census else 65536
    for i in range(1, entries + 1):
        try:
            line = stderr.readline(line_limit + 1)
            require(len(line) <= line_limit and line.endswith(b"\n"), "missing or oversized JSON line")
            row = json.loads(line.decode("utf-8"), object_pairs_hook=unique)
            if graph_census:
                snapshots, bridges, shapes = graph_snapshots(row)
            if varying:
                slot, steps, answer = expected[i - 1]
                require(isinstance(row, dict), "expected measurement record")
                unsigned("fixture_slot", row.pop("fixture_slot", None), slot, slot)
                require(row.get("entry_instructions") == steps, "fixture steps changed")
            else:
                answer = expected
            check_row(row, i, entries, payload_blake3, entry, limit)
            limit += row["entry_instructions"]
            heap, tables = row["vm_heap"], row["thread_value_tables"]
            fixed = {key: row[key] for key in FIXED}
            if varying:
                del fixed["entry_instructions"]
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
            if graph_census:
                ctor_data = (snapshots["after_ctors"], bridges["after_ctors"], shapes["after_ctors"])
                # The harness emits the same immutable constructor snapshot at every return.
                ctor_id = hashlib.sha256(json.dumps(ctor_data, sort_keys=True).encode()).digest()
                if i == 1:
                    ctor, last_producers = census(ctor_data[0], heap["after_ctors"], *ctor_data[1:])
                    baseline = ({}, {}, dict.fromkeys(ctor[2], 0), {}, ctor[4])
                    graph_interval(baseline, ctor, row["ctor_instructions"])
                    fixed_ctor, last_graph = ctor_id, ctor
                require(ctor_id == fixed_ctor, "constructor graph counters changed")
                graph, producers = census(snapshots["after_entry"], current,
                                          bridges["after_entry"], shapes["after_entry"])
                interval = graph_interval(last_graph, graph, row["entry_instructions"])
                activity = producer_interval(last_producers, producers,
                                             current["elided_allocs"] - previous["elided_allocs"])
                last_graph, last_producers = graph, producers
            require(stdout.read(len(answer)) == answer, "stdout mismatch")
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
        if graph_census:
            samples[-1]["graph"] = interval
            samples[-1]["producers"] = activity
        if varying:
            samples[-1].update(fixture_slot=slot, entry_instructions=steps,
                               expected_stdout_sha256=hashlib.sha256(answer).hexdigest())
        previous, previous_tables = current, current_tables

    require(not stderr.read(1), "extra stderr after final invocation")
    require(not stdout.read(1), "extra stdout after final invocation")
    growth = {key: samples[-1][key] - samples[0][key] for key in budgets}
    high = {key: max(s[key] for s in samples) - samples[0][key] for key in budgets}
    exceeded = [key for key, cap in budgets.items() if cap is not None and high[key] > cap]
    return {
        "status": "over_budget" if exceeded else "ok",
        "payload_blake3": payload_blake3, "entry": entry, "entries": entries,
        "entry_index": row["entry_index"],
        "entry_instructions": None if varying else row["entry_instructions"],
        "ctor_instructions": row["ctor_instructions"],
        "expected_stdout_sha256": None if varying else hashlib.sha256(expected).hexdigest(),
        "growth": growth, "max_growth": high, "budgets": budgets, "exceeded": exceeded,
        "samples": samples,
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("stderr", "stdout"):
        parser.add_argument("--" + name, type=Path, required=True)
    reference = parser.add_mutually_exclusive_group(required=True)
    reference.add_argument("--expected", type=Path)
    reference.add_argument("--fixture", nargs=3, action="append", metavar=("SLOT", "STEPS", "FILE"),
                           help="one per entry, zero-based directory slot, trusted steps and stdout")
    parser.add_argument("--payload-blake3", required=True)
    parser.add_argument("--entry", required=True)
    parser.add_argument("--entries", type=int, default=12)
    parser.add_argument("--max-growth-bytes", type=int)
    parser.add_argument("--max-growth-objects", type=int)
    parser.add_argument("--max-growth-table-entries", type=int,
                        help="allow this many additional thread-local value slots after entry one")
    parser.add_argument("--max-growth-table-capacity-bytes", type=int,
                        help="allow this much additional backing capacity after entry one")
    parser.add_argument("--graph-census", action="store_true",
                        help="validate heap_census snapshots and report per-entry graph counters")
    args = vars(parser.parse_args(argv))
    try:
        fixtures = args.pop("fixture")
        output = args.pop("expected")
        if fixtures is not None:
            unsigned("entries", args["entries"], 2, 256)
            require(len(fixtures) == args["entries"], "one --fixture per entry required")
            expected = [(int(s), int(n), Path(f).read_bytes()) for s, n, f in fixtures]
        else:
            expected = output.read_bytes()
        with args.pop("stderr").open("rb") as stderr, args.pop("stdout").open("rb") as stdout:
            report = analyze(stderr, stdout, expected, **args)
    except (ValueError, OSError) as exc:
        print(f"invalid measurement: {exc}", file=sys.stderr)
        return 2
    print(json.dumps(report, sort_keys=True))
    return int(bool(report["exceeded"]))


if __name__ == "__main__":
    sys.exit(main())
