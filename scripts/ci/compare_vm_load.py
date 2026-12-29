#!/usr/bin/env python3
"""Compare two trusted measure_project_image builds on one pinned LZ4 cache image.

One entry per process. The OS page cache is left intact. This does not measure
CLI admission or compilation. Only execute trusted local programs and images.
"""
import argparse
import hashlib
import json
import platform
import re
import shutil
import statistics
import sys
import tempfile
from pathlib import Path

import check_vm_retention as vm
import measure_interpreter_workloads as bench
from check_vm_retention import require


def pinned(path, sha):
    path = Path(path).resolve(strict=True)
    require(isinstance(sha, str) and re.fullmatch("[0-9a-f]{64}", sha)
            and bench.digest(path) == sha, f"unconfirmed SHA-256 for {path}")
    return path


def environment(home):
    return dict(bench.child_environment(home), RAYON_NUM_THREADS="1")


def measure(build, image, inputs, expected, pin):
    # Stage only declared inputs. Each launch starts with its own private
    # working directory and home, even for fixtures that write files.
    with tempfile.TemporaryDirectory() as root:
        app, home = Path(root) / "app", Path(root) / "home"
        app.mkdir()
        home.mkdir()
        for name, path in inputs.items():
            target = app / name
            require(not target.exists(), "aliased fixture paths")
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, target)
            pinned(target, pin["inputs"][name])
        args = [str(pinned(*build)), "--entries", "1", str(image), pin["payload_blake3"],
                str(pin["vbc_len"]), str(pin["decoded_len"]), pin["entry"]]
        process, out, err = bench.observe(args, app, home, 330, environment=environment,
                                          record_faults=True)
    require(process["rc"] == 0, f"probe failed with exit {process['rc']}: {err[:256]!r}")
    require(out == expected, "stdout differs from reference")
    require(len(err) <= 65536 and err.count(b"\n") == 1 and err.endswith(b"\n"),
            "expected one bounded JSON line")
    row = json.loads(err.decode("utf-8"), object_pairs_hook=vm.unique)
    vm.check_row(row, 1, 1, pin["payload_blake3"], pin["entry"], vm.MAX_STEPS)
    for key in ("vbc_len", "decoded_len"):
        require(row[key] == pin[key], f"changed {key}")
    heap, tables = row["vm_heap"], row["thread_value_tables"]
    vm.check_heap(heap["after_ctors"], dict.fromkeys(vm.HEAP, 0))
    vm.check_heap(heap["after_entry"], heap["after_ctors"])
    vm.check_tables(tables["after_ctors"], None)
    vm.check_tables(tables["after_entry"], tables["after_ctors"])
    return dict(process=process, probe=row, stdout_sha256=hashlib.sha256(out).hexdigest())


def metrics(sample):
    row = sample["probe"]
    times = {f"{phase}_{clock}": time for phase, values in row["load_phases"].items()
             for clock, time in values.items()}
    times.update((key, value) for key, value in row.items() if key.endswith("_ns"))
    times.update(("process_" + key.removeprefix("process_"), value)
                 for key, value in sample["process"].items() if key != "rc")
    return times


def compare(pairs):
    """Keep every pair. A missing clock makes that comparison unavailable."""
    results = {}
    base, trial = ([metrics(pair[side]) for pair in pairs] for side in ("base", "candidate"))
    for key in sorted(base[0]):
        a, b = ([sample[key] for sample in samples] for samples in (base, trial))
        if None in a or None in b:
            results[key] = None
            continue
        results[key] = dict(base=statistics.median(a), candidate=statistics.median(b),
                            delta=statistics.median(y - x for x, y in zip(a, b)),
                            ratio=statistics.median(y / x for x, y in zip(a, b)) if all(a) else None,
                            wins=sum(y < x for x, y in zip(a, b)))
    return results


def run(*, base, candidate, manifest, image, expected, app, rounds):
    vm.unsigned("rounds", rounds, 2, 256)
    require(rounds % 2 == 0, "expected even rounds for balanced A/B order")
    pin = json.loads(pinned(*manifest).read_text(encoding="utf-8"), object_pairs_hook=vm.unique)
    vm.unsigned("vbc_len", pin["vbc_len"], 5, vm.MAX_IMAGE)
    vm.unsigned("decoded_len", pin["decoded_len"], 1, vm.MAX_IMAGE)
    require(re.fullmatch("[0-9a-f]{64}", pin["payload_blake3"]), "invalid BLAKE3")
    entry = pin["entry"]
    require(isinstance(entry, str), "invalid entry")
    require(entry == "@script" or (entry.endswith(".main") and all(entry.split("."))), "invalid entry")
    image = pinned(image, pin["image_sha256"])
    require(image.stat().st_size == pin["vbc_len"], "wrong stored size")
    with image.open("rb") as stream:
        require(int.from_bytes(stream.read(4), "little") == pin["decoded_len"], "wrong LZ4 prefix")
    reference = pinned(expected, pin["result"]).read_bytes()
    builds = {"base": base, "candidate": candidate}
    for spec in builds.values():
        pinned(*spec)
    app = app.resolve(strict=True)
    require(app.is_dir() and isinstance(pin["inputs"], dict), "invalid application inputs")

    inputs = {}
    for name, sha in pin["inputs"].items():
        path = (app / name).resolve(strict=True)
        require(name == Path(name).as_posix() and not Path(name).anchor
                and ".." not in Path(name).parts and path.is_relative_to(app), "outside fixture")
        inputs[name] = pinned(path, sha)

    pairs = []
    identity = None
    for i in range(rounds):
        order = list(reversed(builds)) if i % 2 else list(builds)
        pair = dict(order=order)
        for side in order:
            sample = measure(builds[side], image, inputs, reference, pin)
            row = sample["probe"]
            observed = (row["entry_index"], row["ctor_instructions"], row["entry_instructions"])
            if identity is None:
                identity = observed
            require(observed == identity, "entry or logical instruction counts changed")
            pair[side] = sample
        pairs.append(pair)
    for spec in (*builds.values(), manifest, (image, pin["image_sha256"]), (expected, pin["result"])):
        pinned(*spec)
    return dict(schema="verum.vm-load/1", host=platform.platform(), rounds=rounds,
                manifest_sha256=manifest[1], image_sha256=pin["image_sha256"],
                binaries={key: spec[1] for key, spec in builds.items()},
                summary=compare(pairs), pairs=pairs)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for key in ("base", "candidate", "manifest"):
        parser.add_argument("--" + key, required=True, nargs=2, metavar=("FILE", "SHA256"))
    for key in ("image", "expected", "app"):
        parser.add_argument("--" + key, required=True, type=Path)
    parser.add_argument("--rounds", type=int, default=4)
    try:
        result = run(**vars(parser.parse_args()))
    except (KeyError, TypeError, ValueError, OSError, RecursionError) as exc:
        print(f"invalid VM load comparison: {exc}", file=sys.stderr)
        return 2
    print(json.dumps(result, sort_keys=True, allow_nan=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
