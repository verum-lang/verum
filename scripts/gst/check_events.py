"""Bind the quick_iff events to GST's pinned input through the live reducer.

The reducer owns parsing, label assignment, merging, and native finite
replay. The independent list proof reads the same numeric events. This
check compares their inputs and outcomes on the corpus, not all encodings.
"""
import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from check_replay import decode, encode, require, same, sha

FIXTURE = "5f5260eca8db1be23102dc63c464e500dd1e978a12568b329ae5781cc257b2e4"
EVENTS = Path(__file__).resolve().parents[2] / "crates/verum_source_proof/tests/gst_instance/events.json"
NAMES = ("ambiguity", "shared-output", "missing", "disjoint", "coordinate")


def vectors(raw, numeric):
    same(sha(raw), FIXTURE, "GST fixture source digest")
    cases = decode(raw)["cases"]
    same([case["id"] for case in cases], list(NAMES), "GST case order")
    for case, event in zip(cases, numeric, strict=True):
        yield case["id"], case, event, True
        # Change only the submitted list, keeping both canonical orders.
        extra, changed = deepcopy(case), deepcopy(event)
        extra["retained"].append("unknown-owner")
        changed["retained"].append(len(changed["candidates"]))
        yield case["id"] + "/extra", extra, changed, False
    # The second output changes only at an unobserved coordinate. Reuse the
    # observation's atom, so the controlled substitution agrees with the
    # canonical numbering even though owners are interned before observations.
    extra, changed = deepcopy(cases[1]), deepcopy(numeric[1])
    for obj in (extra, changed):
        obj["candidates"][1]["output"][1] = obj["observation"][1]
    yield "conflict", extra, changed, False


def check(reducer, name, case, event, positive, path, pin):
    data = encode(case)

    def invoke(*args):
        result = subprocess.run([reducer, *args], input=data, capture_output=True, timeout=30)
        require(result.returncode == (0 if positive else 1),
                f"{name}: exit {result.returncode}, {result.stderr[:256]!r}")
        return decode(result.stdout)

    manifest = invoke("review")
    same(manifest["schema"], "verum-gst-partial-event/1", name)
    same(manifest["profile"], "verum-source-finite/1", name)
    same(manifest["native_profile"], "verum-native/1", name)
    same(manifest["pin"], pin, f"{name}: worker digests")
    same(manifest["case_sha256"], sha(data), f"{name}: raw case")
    same(manifest["event_sha256"], sha(encode(event)), f"{name}: canonical event")
    # Each fixture fits in one segment. In the extra-owner case the
    # invented ID sorts last. In the conflict it is owner 1 who disagrees.
    owners = {row["id"] for row in event["candidates"]}.union(event["retained"])
    segments = manifest["segments"]
    same(len(segments), 1, f"{name}: segment count")
    segment = segments[0]
    same(segment["bounds"]["ordinal"], 0, f"{name}: ordinal")
    same(segment["bounds"]["slots"], dict(start=0, end=len(owners)), f"{name}: slots")
    expected = None if positive else (1 if name == "conflict" else len(owners) - 1)
    same(segment["counterexample"], expected, f"{name}: explicit counterexample")
    path.write_bytes(encode(manifest))
    same(invoke("replay", path), manifest, f"{name}: replay")
    return dict(case=manifest["case_sha256"], event=manifest["event_sha256"],
                verdict="valid" if positive else "invalid", counterexample=expected,
                manifest=sha(encode(manifest, sort=True)))


def run(source, reducer):
    reducer = reducer.resolve(strict=True)
    rows = {}
    pin = dict(source_sha256=os.environ["VERUM_SOURCE_SHA256"],
               native_sha256=os.environ["VERUM_NATIVE_SHA256"])
    inputs = EVENTS.read_bytes()
    with tempfile.TemporaryDirectory(prefix="gst-events-") as directory:
        manifest = Path(directory) / "manifest.json"
        for name, case, event, positive in vectors(source.read_bytes(), decode(inputs)):
            rows[name] = check(reducer, name, case, event, positive, manifest, pin)
    return dict(schema="verum-gst-event-comparison/1", fixture=FIXTURE,
                inputs=sha(inputs), reducer=sha(reducer.read_bytes()), pin=pin, rows=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("reducer", type=Path)
    args = parser.parse_args()
    try:
        print(json.dumps(run(args.source, args.reducer), indent=2, allow_nan=False))
    except (OSError, ValueError, TypeError, KeyError, RecursionError, subprocess.SubprocessError) as e:
        sys.exit(f"GST event comparison failed: {e}")
