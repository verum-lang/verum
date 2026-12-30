#!/usr/bin/env python3
"""Check search semantics and retention on a fresh CLI image in a single VM."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tomllib

import check_vm_retention as vm
from measure_script_runtime import child_environment, digest, validate_route


FIXTURES = Path(__file__).with_name("mixed_workloads")


def oracle():
    # Byte offsets, including both endpoints and the empty needle at each offset.
    text = b"ab\0cdefab\0cdefab\0cde"
    lines = []
    for start in range(len(text) + 1):
        for end in range(start, len(text) + 1):
            part = text[start:end]
            lines.extend((text.startswith(part), text.endswith(part), text.find(part), text.rfind(part)))
    return "".join(f"{item}\n".lower() for item in lines).encode("ascii")


def kmp_oracle():
    # The periodic prefix supplies seven or eight failed anchors before
    # the first match. UTF-8 offsets and lexicographic order are bytewise.
    examples = (
        (b"", b""),
        (b"x", b"xx"),
        (b"ababa", b"a"),
        (b"aaaaa", b"aaa"),
        (b"a" * 11 + b"b", b"aaaab"),
        (b"a" * 12 + b"b", b"aaaab"),
        (b"a" * 12, b"aaaab"),
        (b"a" * 15 + b"baaaab", b"aaaab"),
        (("у" * 12 + "я").encode(), "ууууя".encode()),
        (b"a" * 12 + b"\0b", b"aaaa\0b"),
    )
    lines = []
    for text, part in examples:
        lines.extend((text.find(part), text.rfind(part), (text > part) - (text < part)))
    return "".join(f"{item}\n" for item in lines).encode("ascii")


CASES = {"ranges": oracle, "kmp": kmp_oracle}


def run(verum, probe, output, entries, case="ranges"):
    vm.unsigned("entries", entries, 2, 256)
    expected = CASES[case]()
    fixture = FIXTURES / f"{case}.vr"
    files = dict(verum=verum, probe=probe, source=fixture)
    pins = {k: digest(f) for k, f in files.items()}
    output.mkdir()
    home = output / "home"
    home.mkdir()
    source = output / fixture.name
    shutil.copyfile(fixture, source)
    (output / "expected").write_bytes(expected)

    def capture(label, command):
        p = subprocess.run(command, cwd=output, timeout=240, capture_output=True,
                           stdin=subprocess.DEVNULL, env=dict(child_environment(home), RAYON_NUM_THREADS="1"))
        (output / f"{label}.stdout").write_bytes(p.stdout)
        (output / f"{label}.stderr").write_bytes(p.stderr)
        vm.require(p.returncode == 0, f"{label} exited with {p.returncode}, see {label}.stderr")
        return p

    cli = capture("cli", [verum, "run", "--interp", source.name])
    validate_route(cli, source.stem, cached=False)
    vm.require(cli.stdout == expected, "incorrect search result from the interpreter")
    images = list((home / ".verum/script-cache").glob("*/cog.vbc"))
    vm.require(len(images) == 1, "expected exactly one cached image")
    image = images[0]
    meta = tomllib.loads(image.with_name("meta.toml").read_text(encoding="utf-8"))
    vm.require(Path(meta["source_path"]).resolve() == source and source.stat().st_size == meta["source_len"],
               "cached image belongs to a different source")
    files["image"] = image
    pins["image"] = digest(image)
    vm.unsigned("vbc_len", meta["vbc_len"], 5, vm.MAX_IMAGE)
    vm.unsigned("decoded_len", meta["decoded_len"], 1, vm.MAX_IMAGE)
    with image.open("rb") as stream:
        vm.require(image.stat().st_size == meta["vbc_len"]
                   and int.from_bytes(stream.read(4), "little") == meta["decoded_len"],
                   "image length disagrees with cache metadata")
    key = meta["payload_digest"]
    vm.require(type(key) is list and len(key) == 32 and all(type(b) is int for b in key),
               "invalid payload digest")
    payload = bytes(key).hex()
    entry = source.stem + ".main"
    capture("vm", [probe, "--entries", str(entries), image, payload,
                   str(meta["vbc_len"]), str(meta["decoded_len"]), entry])
    vm.require(digest(source) == pins["source"] and all(digest(f) == pins[k] for k, f in files.items()),
               "one of the inputs changed during replay")
    with (output / "vm.stderr").open("rb") as logs, (output / "vm.stdout").open("rb") as answers:
        report = vm.analyze(logs, answers, expected, payload_blake3=payload, entry=entry,
                            entries=entries, max_growth_bytes=0, max_growth_objects=0,
                            max_growth_table_entries=0, max_growth_table_capacity_bytes=0)
    return dict(report, sha256=pins)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("verum", type=Path)
    parser.add_argument("probe", type=Path, help="measure_project_image without heap_census")
    parser.add_argument("output", type=Path, help="new directory for raw logs, cache and report")
    parser.add_argument("--entries", type=int, default=8)
    parser.add_argument("--case", choices=CASES, default="ranges")
    args = parser.parse_args()
    try:
        report = run(args.verum.resolve(), args.probe.resolve(), args.output.resolve(), args.entries, args.case)
        result = json.dumps(report, indent=2)
        (args.output / "report.json").write_text(result + "\n", encoding="utf-8")
    except (ValueError, KeyError, OSError, RuntimeError, TypeError, subprocess.TimeoutExpired) as exc:
        print(f"invalid run: {exc}", file=sys.stderr)
        return 2
    print(result)
    return int(bool(report["exceeded"]))


if __name__ == "__main__":
    sys.exit(main())
