"""Check GST's partial-observation obstruction separately from the locked vectors.

The statement concerns two distinct completions with the same observation
and an injective answer embedding. It does not establish a decision rule,
an implementation of the observer or equivalence to another formalization.
"""

import argparse
import json
from pathlib import Path
import subprocess
import sys

from check_external import TYPE, app, binder, binding, check, pi, term
import check_replay as wire
from check_replay import require, same, sha


PATH = "examples/partial-event/Projection.vr"
NAME = "projection_nonidentifiable"
SOURCE = "453f8c645a3a94da6a24a2c7bf094c9188c0704a8700273d8b8b80aebc0124b6"
STATEMENT = "00120597180268d55c73fd6d15589314c295404646e560a2f03e601b8a35d3f9"
CONTROLS = {
    "unrelated_views": ("same: Path<View>(observe(a), observe(b))",
                        "same: Path<View>(observe(a), observe(a))", "carry"),
    "reused_answer": ("same, left), right", "same, left), left", "join"),
}


def signature(*, reuse_first=False):
    """Rebuild the full Pi/Id telescope independently of the worker's term."""
    def identity(carrier, lhs, rhs):
        return {"Id": dict(ty=term(carrier), lhs=term(lhs), rhs=term(rhs))}

    injective = pi(4, 5, identity(4, app(2, 1), app(2, 0)), identity(7, 2, 1))
    telescope = [
        binder(0, "Full", TYPE), binder(1, "View", TYPE), binder(2, "Answer", TYPE),
        binder(4, "observe", pi(2, 2)), binder(6, "present", pi(3, 2)),
        binder(10, "injective", injective), binder(11, "a", 5), binder(12, "b", 6),
        binder(13, "same", identity(6, app(4, 1), app(4, 0))),
        binder(16, "apart", pi(TYPE, identity(9, 3, 2), 1)),
    ]
    # At depth 11, predict is 0, observe is 7, present is 6 and a is 4.
    # Binding the first agreement shifts a to 5 and b to 4.
    def agreement(depth, target):
        predicted = app(depth - 11, app(depth - 4, target))
        return identity(depth - 3, predicted, app(depth - 5, target))

    return telescope, pi(pi(8, 8), agreement(11, 4), agreement(12, 5 if reuse_first else 4), TYPE, 0)


def closed(*, reuse_first=False):
    telescope, goal = signature(reuse_first=reuse_first)
    return pi(*(item["domain"] for item in telescope), goal)


def refusal(source, policy, candidate, raw, control):
    old, new, call = CONTROLS[control]
    edit = (old, new)
    changed = wire.mutate_declaration(raw.decode(), NAME, binding(raw, NAME), edit).encode()
    case, _ = check(source, policy, candidate, NAME, changed, signature, edit)
    span = case["diagnostic_span"]
    marker = (call + "(").encode()
    require(changed.count(marker) == 1 and changed[span["start"]:span["end"]].startswith(marker)
            and "DomainMismatch" in case["diagnostic"]["message"],
            f"{control} must fail at the {call} application")
    return case


def qualify(root, source, candidate=None):
    raw = wire.read(root, PATH, wire.MODULE_GST)
    same(sha(raw), SOURCE, "projection source")
    same(sha(wire.encode(closed())), STATEMENT, "projection reference type")
    pinned = wire.decode(wire.read(root, "canon/verum-toolchain.json", wire.MODULE_GST))
    policy = wire.toolchain(pinned, candidate)
    native = wire.verify_pair(source, policy)
    original, judgment = check(source, policy, candidate, NAME, raw, signature, None)
    original["native"] = wire.replay(native, policy["checker"], judgment)
    controls = {name: refusal(source, policy, candidate, raw, name) for name in CONTROLS}

    # Replace the second agreement by another agreement on a. Change both
    # copies of the type so rejection must involve checking the proof term.
    wrong = closed(reuse_first=True)
    changed = dict(judgment, statement=wrong,
                   certificate=dict(judgment["certificate"], claimed_type=wrong))
    substituted = wire.replay(native, policy["checker"], changed, "rejected", "type_mismatch")
    wire.verify_pair(source, policy)
    return dict(schema="verum-gst-projection/1", gst_commit=wire.MODULE_GST, path=PATH,
                candidate=candidate, toolchain=policy, matches_gst_pin=policy == pinned,
                statement_sha256=STATEMENT, original=original, controls=controls,
                substituted_goal=substituted)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("gst", type=Path)
    cli.add_argument("source", type=Path)
    cli.add_argument("--candidate", choices=wire.CANDIDATES)
    args = cli.parse_args()
    try:
        result = qualify(args.gst, args.source.resolve(strict=True), args.candidate)
    except (OSError, ValueError, TypeError, KeyError, RecursionError, subprocess.SubprocessError) as error:
        sys.exit(f"GST projection failed: {error}")
    print(json.dumps(result, allow_nan=False))
