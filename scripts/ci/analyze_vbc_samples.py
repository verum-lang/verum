#!/usr/bin/env python3
"""Summarize macOS sample(1) call trees under the production VBC dispatcher.

One observation is a sampled stack, not an instruction, invocation, or CPU
tick. Each category is inclusive, counted at most once per stack. An
exclusive partition additionally uses the deepest named region, including
its unclassified children. No attempt is made to reconstruct inlined code.
"""
import argparse
from collections import Counter
from hashlib import sha256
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
INTERVAL = re.compile(r"Analysis of sampling verum \(pid [0-9]+\) every ([1-9][0-9]*) milliseconds?")
IMAGE = re.compile(
    r"(?m)^\s*0x[\da-f]+\s+-\s+0x[\da-f]+\s+\+verum [^\n<]*"
    r"<([\da-f]{8}-(?:[\da-f]{4}-){3}[\da-f]{12})>", re.IGNORECASE
)


def sample_identity(text):
    """Reject incompatible weights or executable images before pooling."""
    interval = INTERVAL.fullmatch(text.partition("\n")[0])
    images = IMAGE.findall(text.partition("\nBinary Images:\n")[2])
    if not interval or len(images) != 1:
        raise ValueError("expected a verum sample interval and one main executable UUID")
    return int(interval[1]), images[0].lower()


def scan(text):
    """Compute exclusive sample mass by subtracting immediate children."""
    graph = text.partition("\nCall graph:\n")[2]
    if not graph:
        raise ValueError("missing call graph")
    stack = []
    inclusive = Counter()
    deepest = Counter()
    dispatch_leaf = 0
    total = 0

    def finish():
        nonlocal dispatch_leaf, total
        count, path, leaf = stack.pop()
        if count and "dispatch" in path:
            total += count
            inclusive.update({key: count for key in set(path)})
            deepest[path[-1]] += count
            if leaf == "dispatch":
                dispatch_leaf += count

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
        if frame.startswith("Thread_") != (depth == 0):
            raise ValueError(f"invalid thread at row {number}")
        if not stack:
            stack.append([weight, (), None])
            continue
        stack[-1][0] -= weight
        if stack[-1][0] < 0:
            raise ValueError(f"child counts exceed parent at row {number}")
        symbol = frame.split("  (in ", 1)[0]
        region = None
        if symbol == "???" and "(in verum)" in frame:
            raise ValueError(f"unresolved Verum frame at row {number}, supply matching symbols")
        if "verum_vbc" in symbol:
            region = next((key for key, pattern in COMPONENTS.items()
                           if pattern.search(symbol)), None)
        path = stack[-1][1]
        if region == "dispatch" and "dispatch" not in path:
            path = ("dispatch",)
        elif region and path and region != path[-1]:
            path = (*path, region)
        stack.append([weight, path, region])
    else:
        raise ValueError("truncated call graph")
    while stack:
        finish()
    if not total:
        raise ValueError("no symbolized VBC dispatcher samples")
    return dict(stacks=total, inclusive=dict(inclusive), deepest=dict(deepest),
                dispatcher_leaf=dispatch_leaf)


def summarize(paths, minimum):
    if minimum < 1:
        raise ValueError("minimum must be positive")
    seen = set()
    identity = None
    windows = []
    totals = {"stacks": 0, "dispatcher_leaf": 0}
    counts = {"inclusive": Counter(), "deepest": Counter()}
    for path in paths:
        raw = path.read_bytes()
        digest = sha256(raw).hexdigest()
        if digest in seen:
            raise ValueError(f"duplicate sample {path}")
        seen.add(digest)
        text = raw.decode("utf-8")
        current = sample_identity(text)
        if identity is not None and identity != current:
            raise ValueError(f"incompatible sample interval or executable UUID in {path}")
        identity = current
        window = scan(text)
        keep = window["stacks"] >= minimum
        windows.append(dict(name=path.name, sha256=digest, included=keep, **window))
        if keep:
            for key in totals:
                totals[key] += window[key]
            for key in counts:
                counts[key].update(window[key])
    if not totals["stacks"]:
        raise ValueError("no window reached the minimum sample count")
    return dict(schema="verum.vbc-samples/1", minimum_stacks=minimum,
                interval_ms=identity[0], image_uuid=identity[1],
                windows=windows, combined={**totals, **counts})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("samples", type=Path, nargs="+")
    parser.add_argument("--minimum-stacks", type=int, default=200)
    args = parser.parse_args()
    try:
        result = summarize(args.samples, args.minimum_stacks)
    except (ValueError, OSError) as error:
        parser.error(str(error))
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
