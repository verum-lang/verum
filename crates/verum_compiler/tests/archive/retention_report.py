"""Audit the archive closure of one ordinary compilation, one owner wave at a time.

Set VERUM_RETENTION_TRACE_DIR to a fresh private directory on a cold run.
Run python3 -B retention_report.py DIR/keep-*.jsonl [--watch Qualified.method].
Only complete waves are accepted. Do not time an observed build. Counts are
archive-local bodies and source bytecode lengths, before linker merge. Cutting
edges in the report measures reachability, not permission to remove code.
Use --construction-leaves on a final primary wave for the independent
archive_retention_obligations check. It also needs the linked VBC.
"""
import argparse
import hashlib
import json
from collections import Counter, defaultdict, deque
from pathlib import Path

ROOT = ("Root",)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def node(value):
    if value == "Root":
        return ROOT
    require(isinstance(value, dict) and len(value) == 1, "bad node")
    kind, ids = next(iter(value.items()))
    arity = {"F": 2, "Life": 2, "Surface": 2, "Method": 3, "Static": 4, "Tls": 1, "Open": 1}
    ids = ids if isinstance(ids, list) else [ids]
    require(arity.get(kind) == len(ids), "unexpected node shape")
    for position, item in enumerate(ids):
        if kind == "Open":
            require(isinstance(item, str), "bad selector")
        elif not (kind == "Static" and position == 3 and item is None):
            require(type(item) is int and item >= 0, "bad owner, type or function id")
    return kind, *ids


def construction_leaves(primary, kept, arcs):
    """Find single-cause leaves without hypothesizing any removed callers.

    Each candidate has just one predecessor in the entire retained graph.
    That predecessor is its own type, required exclusively by construction.
    This deliberately excludes self-supporting cycles and ambiguous owners.
    """
    observed, other, constructors, names = set(), set(), set(), set()
    for src, targets in arcs.items():
        for label, dst in targets:
            if dst[0] == "Surface":
                if label == "construct.surface" and src[0] == "F":
                    constructors.add(dst)
                else:
                    observed.add(dst)
            if dst[0] == "F":
                parent = kept[dst][2]
                if (label == "surface.name" and parent is not None
                        and src == ("Surface", dst[1], parent)):
                    names.add(dst)
                else:
                    other.add(dst)
    unique = Counter(name for name, _, _ in kept.values())
    result = []
    for key in sorted(names - other):
        _, entry, fid = key
        name, size, parent = kept[key]
        owner = ("Surface", entry, parent)
        if (entry < primary and owner in constructors and owner not in observed
                and name and unique[name] == 1 and size):
            result.append((entry, fid, name, size, parent))
    return result


def report(records, watches=(), *, construction=False):
    owners, actual, kept = {}, {}, {}
    arcs = defaultdict(Counter)
    incoming = defaultdict(Counter)
    edges, needs, calls = Counter(), Counter(), Counter()
    header = expected = prior = None
    for index, row in enumerate(records):
        require(expected is None, "records after footer")
        op, *data = row
        if not index:
            require(op == "keep/1", "missing or unsupported wave header")
            pid, wave, primary, keep_all, entries, phase = data
            require(phase in ("primary", "supplemental", "fixture"), "bad owner wave")
            require(0 <= primary <= entries, "impossible primary count")
            header = row
        elif op == "entry":
            owner, name, functions, types = data
            require(0 <= owner < entries and owner not in owners, "unexpected entry")
            owners[owner] = name
        elif op == "edge":
            src, dst, label, detail = data
            src, dst = node(src), node(dst)
            for endpoint in (src, dst):
                if endpoint[0] not in ("Root", "Open"):
                    require(endpoint[1] in owners, "unknown edge owner")
            require(dst != ROOT and isinstance(label, str), "invalid edge")
            arcs[src][label, dst] += 1
            edges[label] += 1
            if dst[0] == "F":
                incoming[dst][label] += 1
            if label.startswith("direct."):
                calls[detail[-1]] += 1
            prior = src, label, dst
            continue
        elif op == "admit":
            key = ("F", *data)
            require(prior and prior[2] == key, "missing first cause")
            require(key not in actual, "duplicate admission")
            actual[key] = prior[:2]
        elif op == "need":
            src, reason, detail = data
            if node(src)[0] == "F":
                require(node(src) in actual, "unknown external caller")
            needs[reason] += 1
        elif op == "kept":
            owner, fid, name, length, parent = data
            key = ("F", owner, fid)
            require(key not in kept and owner in owners, "unexpected retained id")
            require(length is None or type(length) is int and length >= 0, "invalid length")
            kept[key] = name, length, parent
        elif op == "end":
            count, expected = data
            require(count == index and type(expected) is int, "footer count mismatch")
        else:
            raise ValueError(f"unexpected record {op!r}")
        prior = None

    require(header and expected is not None, "incomplete wave")
    require(len(owners) == entries, "incomplete entry list")
    require(len(kept) == expected and actual.keys() == kept.keys() == incoming.keys(),
            "admitted and retained sets differ")

    # Hash-table traversal can change the first visitor. A shortest path with
    # deterministic tie-breaking is comparable across runs of the same wave.
    adjacent = {src: sorted(targets, key=canonical) for src, targets in arcs.items()}

    def walk(omit=(), cuts=frozenset()):
        tree = {ROOT: None}
        queue = deque([ROOT])
        while queue:
            src = queue.popleft()
            for label, dst in adjacent.get(src, ()):
                if dst in tree or label in omit or (src, label, dst) in cuts:
                    continue
                tree[dst] = src, label
                queue.append(dst)
        return tree

    first = walk()
    require(set(arcs) <= first.keys(), "unrooted cause or cycle")
    require(kept.keys() == {key for key in first if key[0] == "F"}, "unreachable retained body")

    def stats(keys):
        return dict(rows=len(keys), method_rows=sum(kept[k][2] is not None for k in keys),
                    source_bc_bytes=sum(kept[k][1] or 0 for k in keys),
                    unknown_lengths=sum(kept[k][1] is None for k in keys))

    def delta(**kwargs):
        return stats(kept.keys() - walk(**kwargs).keys())

    def path(key):
        result = []
        while key != ROOT:
            src, label = first[key]
            result.append((label, key))
            key = src
        return result[::-1]

    digest = hashlib.sha256()

    def hash_record(record):
        digest.update((canonical(record) + "\n").encode())

    hash_record((header[0], header[3:], sorted(owners.items())))
    for key in sorted(kept):
        hash_record((key, kept[key]))
    for src in sorted(adjacent, key=canonical):
        for edge in adjacent[src]:
            hash_record((src, edge, arcs[src][edge]))

    groups = [("surface.name",), ("surface.protocol", "surface.blanket"),
              ("construct.surface",), ("receiver.surface",), ("method.bare",),
              ("method.suffix",), ("surface.name", "surface.protocol", "surface.blanket")]
    watched, cuts = [], set()
    for key in sorted(kept):
        name = kept[key][0]
        if name in watches:
            cuts.update((src, "surface.name", key) for src, targets in arcs.items()
                        if ("surface.name", key) in targets)
            watched.append(dict(id=key, name=name, actual=actual[key],
                                canonical_path=path(key), incoming=incoming[key]))
    surfaces = sum(k[0] == "Surface" for k in first)
    repeated = sum(edges[tag] for tag in ("construct.surface", "wanted.surface", "receiver.surface"))
    result = dict(schema=header[0], pid=pid, wave=wave, phase=phase, primary=primary,
                keep_all=keep_all, owners=owners, census=stats(kept), calls=calls,
                topology_sha256=digest.hexdigest(), edges=edges, needs=needs,
                repeated_surface_requests=repeated - surfaces,
                multi_reason_classes=sum(len(tags) > 1 for tags in incoming.values()),
                actual_admission=Counter(tag for _, tag in actual.values()),
                canonical_admission=Counter(first[k][1] for k in kept),
                unreachable_if_edges_ignored={"+".join(g): delta(omit=g) for g in groups},
                watch=watched, watched_name_edges_ignored=delta(cuts=cuts) if cuts else None)
    if construction:
        require(not keep_all and phase == "primary", "need a pruned primary owner wave")
        result["construction_leaves"] = construction_leaves(primary, kept, arcs)
    return result


def read(path):
    with path.open("rb") as source:
        for line in source:
            require(line.endswith(b"\n"), "partial record")
            yield json.loads(line)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("files", nargs="+", type=Path)
    cli.add_argument("--watch", action="append", default=[])
    cli.add_argument("--construction-leaves", action="store_true")
    args = cli.parse_args()
    for file in args.files:
        print(canonical(report(read(file), set(args.watch), construction=args.construction_leaves)))
