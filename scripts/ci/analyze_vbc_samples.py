#!/usr/bin/env python3
"""Summarize macOS sample(1) call trees under the VBC dispatcher.

One observation is a sampled stack, not an instruction, invocation, or CPU
tick. Each category is inclusive, counted at most once per stack. An
exclusive partition additionally uses the deepest named region, including
its unclassified children. The leaves partition splits each such region by
actual top frame, retaining its image and symbol. A null leaf_region denotes
an unclassified child. For those rows, via is the first unclassified
frame under that region. No attempt is made to reconstruct inlined code.

The outcome slice starts at the innermost dispatch_loop_outcome. Its exact
buckets partition that slice, while intersections include supersets. Paths
list the first occurrence of each measured operation, in stack order. A
constructor frame alone does not prove that a transient value was committed.
Use --probe-image NAME --image-uuid UUID to identify a probe explicitly.
"""
import argparse
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import re


REGIONS = {
    "dispatch": ("dispatch_loop_table_with_entry_depth", "dispatch_loop_outcome",
                 "dispatch_until_return_inner"),
    "protocol": ("bound_protocol_method",),
    "owner": ("protocol_member_owner",),
    "implementation": ("implementation_member", "select_implementation_member"),
    "witness": ("resolve_generic_witness",),
    "call": ("handle_call", "handle_call_indirect", "handle_call_generic", "handle_call_virtual",
             "handle_call_closure", "handle_tail_call_op"),
    "method": ("handle_call_method", "handle_bound_method", "execute_method_call",
               "enter_resolved_method"),
    "frame_check": ("validate_frame_parameter_convention",),
    "return": ("do_return", "handle_return", "handle_return_unit"),
    "move": ("handle_mov",),
    "load_immediate": ("handle_loadi",),
    "drop": ("handle_drop_typed",),
    "copy": ("copy_declared",),
    "type_decode": ("read_type_ref", "decode_type_ref_scoped"),
}
# Match a full Rust identifier at a v0 component boundary, or a demangled
# component. A qualified name containing 'handle_call_method' is not a Call.
COMPONENTS = {
    region: re.compile(r"(?:^|::|[0-9])(?:" + "|".join(names) + r")(?=$|::|<|[A-Z0-9])")
    for region, names in REGIONS.items()
}
ROW = re.compile(r"([ +!:|]*)([0-9]+) (.+)")
END = ("Total number in stack", "Sort by top of stack", "Binary Images:")
INTERVAL = re.compile(r"Analysis of sampling (\S+) \(pid ([0-9]+)\) every ([1-9][0-9]*) milliseconds?")
PROCESS = re.compile(r"(?m)^Process:[ \t]+(\S+)(?:[ \t]+\[([0-9]+)\])?[ \t]*$")
UUID = r"[\da-f]{8}-(?:[\da-f]{4}-){3}[\da-f]{12}"
IMAGE = re.compile(
    rf"(?m)^[ \t]*0x[\da-f]+[ \t]+-[ \t]+0x[\da-f]+[ \t]+\+(\S+) [^\n<]*<({UUID})>",
    re.IGNORECASE,
)
FRAME = re.compile(r"(.+?)  \(in ([^)]+)\)(?: .*)?")


def operation(*parts, generic=False):
    """Match the operation itself, excluding its closures and prefix names."""
    raw = "".join(f"{len(part)}{part}" for part in parts)
    readable = "::".join(parts)
    suffix = r"(?=$|[A-Z])" if generic else "$"
    return re.compile(rf"(?:^|::){readable}$|(?<!\d){raw}{suffix}")


OPERATIONS = {
    "prepare_entry": operation("iteration", "prepare_entry"),
    "execute_selected": operation("iteration", "execute_selected"),
    "indexed_field_candidate": operation("indexed_reads", "field_candidate"),
    "indexed_execute": operation("indexed_reads", "execute"),
    "execute_slot": operation("indexed_reads", "execute_slot"),
    "make_variant_typed": operation("extended", "make_variant_typed"),
    "make_variant_with": operation("extended", "make_variant_with", generic=True),
    "run_cycle": operation("cycle", "run_cycle"),
    "batch_run": operation("cycle", "batch", "run"),
    "transient_prepare": operation("transient", "prepare", generic=True),
    "finish_transient": operation("extended", "finish_transient"),
}
OUTCOME = operation("dispatch_loop_outcome")
FOCUS = ("execute_selected", "make_variant", "execute_slot")


def classify(symbol):
    # Demangled generic arguments can contain a second, unrelated function.
    name = symbol.partition("::<")[0]
    if not re.search(r"(?:^|::|<)verum_vbc::|(?<!\d)9verum_vbc\d", name):
        return None
    if OUTCOME.search(name):
        return "outcome"
    for key, pattern in OPERATIONS.items():
        if pattern.search(name):
            return key
    return next((key for key, pattern in COMPONENTS.items() if pattern.search(name)), None)


def outcome_counts(paths, nested):
    """Derive both inclusive intersections and a disjoint partition from leaf mass."""
    masks = [keys for size in range(len(FOCUS) + 1) for keys in combinations(FOCUS, size)]
    buckets = {"+".join(keys) or "none": 0 for keys in masks}
    intersections = {"+".join(keys): 0 for keys in masks if keys}
    for path, count in paths.items():
        seen = set(path.split(">"))
        if seen.intersection(("make_variant_typed", "make_variant_with")):
            seen.add("make_variant")
        buckets["+".join(key for key in FOCUS if key in seen) or "none"] += count
        for keys in masks[1:]:
            if seen.issuperset(keys):
                intersections["+".join(keys)] += count
    return dict(stacks=sum(paths.values()), nested_stacks=nested, paths=dict(paths),
                exclusive=buckets, intersections=intersections)


def sample_identity(text, image="verum"):
    """Reject incompatible weights or executable images before pooling."""
    interval = INTERVAL.fullmatch(text.partition("\n")[0])
    header, _, images = text.partition("\nBinary Images:\n")
    process = PROCESS.findall(header)
    matches = [uuid.lower() for name, uuid in IMAGE.findall(images) if name == image]
    if (not interval or interval[1] != image or len(process) != 1 or process[0][0] != image
            or process[0][1] not in ("", interval[2]) or len(matches) != 1
            or not matches[0].strip("0-")):
        raise ValueError(f"expected a {image} sample interval, process and one main executable UUID")
    return int(interval[3]), matches[0]


@dataclass
class Frame:
    remaining: int
    path: tuple = ()
    region: str | None = None
    scope: tuple = ()
    outcomes: int = 0
    opaque: bool = False
    owner: str = ""
    symbol: str = ""
    via: tuple | None = None


def leaf_rows(counts):
    """Keep distinct owners even for identical symbols in different images."""
    return [
        dict(region=region, leaf_region=leaf, image=owner, symbol=symbol, stacks=count,
             via=dict(image=via[0], symbol=via[1]) if via else None)
        for (region, leaf, owner, symbol, via), count in counts.most_common()
    ]


def scan(text, image="verum"):
    """Compute exclusive sample mass by subtracting immediate children."""
    graph = text.partition("\nCall graph:\n")[2]
    if not graph:
        raise ValueError("missing call graph")
    stack = []
    inclusive = Counter()
    deepest = Counter()
    leaves = Counter()
    paths = Counter()
    nested = 0
    deduplicated = 0
    dispatch_leaf = 0
    total = 0

    def finish():
        nonlocal dispatch_leaf, total, nested, deduplicated
        frame = stack.pop()
        count, path = frame.remaining, frame.path
        if count and path:
            total += count
            inclusive.update({key: count for key in set(path)})
            deepest[path[-1]] += count
            leaves[path[-1], frame.region, frame.owner, frame.symbol, frame.via] += count
            if frame.region == "dispatch":
                dispatch_leaf += count
            if frame.opaque:
                deduplicated += count
            if frame.outcomes:
                paths[">".join(frame.scope) or "none"] += count
                if frame.outcomes > 1:
                    nested += count

    for number, line in enumerate(graph.splitlines(), 1):
        if line.startswith(END):
            break
        if not line.strip():
            continue
        match = ROW.fullmatch(line)
        if not match:
            raise ValueError(f"unexpected call graph row {number}")
        prefix, value, frame = match.groups()
        depth, remainder = divmod(len(prefix) - 4, 2)
        weight = int(value)
        if remainder or depth < 0 or depth > len(stack) or weight == 0:
            raise ValueError(f"invalid call graph depth or count at row {number}")
        while len(stack) > depth:
            finish()
        if (frame.startswith("Thread_") != (depth == 0)
                or (depth == 0 and not re.match(r"Thread_\d+(?:\s|:|$)", frame))):
            raise ValueError(f"invalid thread at row {number}")
        if not stack:
            stack.append(Frame(weight))
            continue
        parent = stack[-1]
        parent.remaining -= weight
        if parent.remaining < 0:
            raise ValueError(f"child counts exceed parent at row {number}")
        match = FRAME.fullmatch(frame)
        if not match:
            raise ValueError(f"missing image in frame at row {number}")
        symbol, owner = match.groups()
        if owner == image and (symbol.strip() == "???" or re.fullmatch(r"0x[\da-fA-F]+", symbol)):
            raise ValueError(f"unresolved {image} frame at row {number}, supply matching symbols")
        region = classify(symbol) if owner == image else None
        path, scope, outcomes = parent.path, parent.scope, parent.outcomes
        if region == "outcome":
            outcomes += 1
            scope = ()
            region = "dispatch"
        elif outcomes and region in OPERATIONS and region not in scope:
            scope = (*scope, region)
        opaque = parent.opaque or (owner == image and symbol == "<deduplicated_symbol>")
        if region == "dispatch" and not path:
            path = ("dispatch",)
        elif region and path and region != path[-1]:
            path = (*path, region)
        via = None if region or not path else parent.via or (owner, symbol)
        stack.append(Frame(weight, path, region, scope, outcomes, opaque, owner, symbol, via))
    else:
        raise ValueError("truncated call graph")
    while stack:
        finish()
    if not total:
        raise ValueError("no symbolized VBC dispatcher samples")
    return dict(stacks=total, inclusive=dict(inclusive), deepest=dict(deepest),
                leaves=leaf_rows(leaves),
                dispatcher_leaf=dispatch_leaf, deduplicated_stacks=deduplicated,
                outcome=outcome_counts(paths, nested))


def summarize(paths, minimum, *, probe_image=None, image_uuid=None):
    if minimum < 1:
        raise ValueError("minimum must be positive")
    if probe_image is not None and (not re.fullmatch(r"[\w.-]+", probe_image)
                                     or probe_image == "verum" or not image_uuid):
        raise ValueError("a probe needs a distinct executable name and --image-uuid")
    image = probe_image or "verum"
    seen = set()
    identity = None
    windows = []
    totals = {"stacks": 0, "dispatcher_leaf": 0, "deduplicated_stacks": 0}
    outcome_paths = Counter()
    leaves = Counter()
    nested = 0
    counts = {"inclusive": Counter(), "deepest": Counter()}
    for path in paths:
        raw = path.read_bytes()
        digest = sha256(raw).hexdigest()
        if digest in seen:
            raise ValueError(f"duplicate sample {path}")
        seen.add(digest)
        text = raw.decode("utf-8")
        current = sample_identity(text, image)
        if image_uuid is not None and current[1] != image_uuid.lower():
            raise ValueError(f"unexpected executable UUID in {path}")
        if identity is not None and identity != current:
            raise ValueError(f"incompatible sample interval or executable UUID in {path}")
        identity = current
        window = scan(text, image)
        keep = window["stacks"] >= minimum
        windows.append(dict(name=path.name, sha256=digest, included=keep, **window))
        if keep:
            for row in window["leaves"]:
                via = row["via"]
                key = (row["region"], row["leaf_region"], row["image"], row["symbol"],
                       (via["image"], via["symbol"]) if via else None)
                leaves[key] += row["stacks"]
            outcome_paths.update(window["outcome"]["paths"])
            nested += window["outcome"]["nested_stacks"]
            for key in totals:
                totals[key] += window[key]
            for key in counts:
                counts[key].update(window[key])
    if not totals["stacks"]:
        raise ValueError("no window reached the minimum sample count")
    return dict(schema="verum.vbc-samples/1", minimum_stacks=minimum,
                image=image, role="probe" if probe_image else "cli",
                interval_ms=identity[0], image_uuid=identity[1],
                windows=windows, combined={**totals, **counts,
                                           "leaves": leaf_rows(leaves),
                                           "outcome": outcome_counts(outcome_paths, nested)})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("samples", type=Path, nargs="+")
    parser.add_argument("--minimum-stacks", type=int, default=200)
    parser.add_argument("--probe-image", help="explicit non-CLI process and executable name")
    parser.add_argument("--image-uuid", help="expected Mach-O UUID, required for a probe")
    args = parser.parse_args()
    try:
        result = summarize(args.samples, args.minimum_stacks, probe_image=args.probe_image,
                           image_uuid=args.image_uuid)
    except (ValueError, OSError) as error:
        parser.error(str(error))
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
