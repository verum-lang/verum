"""Reviewed source, build and receipt policy for GST Linux proof workers."""
import re

import check_replay as gate
from check_replay import require, same


REVISION = "0333c7d8bf7847030f13027bf9653339e95ec214"
LOCK_SHA256 = "9e969675b39849937f7208ef806189b8a47704c019763ed065c0a59f95c1536e"
TOOLCHAIN = "nightly-2026-08-20"
TOOLCHAIN_SHA256 = "959d5034bf97a4655d7442838b5ed74dfb50a3b80f7181c39c5772ff4a0dcbcf"
# The reviewed BLAKE3 checker identity and a SHA-256 pin on the same framed inputs.
CHECKER = "f9e53c77fa9bc89d610120c938ac9bd58f68b54e0fe00f7bdb98130157d63a86"
CHECKER_INPUT_SHA256 = "048ff4a410a6d0965f9ee216f03a40f2d9f38ceddf3009f488f77ec119c79b32"
TOOL_COMMITS = {"rustc": "f7d782a3be46d6bb4b9792fe69a61db389ba1769",
                "cargo": "514c56dd7321eecbfdcf9b6479519cf4edfab906"}
TARGET = "x86_64-unknown-linux-gnu"
CROSS_HOST = "aarch64-apple-darwin"
SOURCE = "verum-source-replay"
NATIVE = "verum-proof"
LINUX = "verum-linux-pair-preparation/1"
CROSS = "verum-linux-cross-preparation/1"
CROSS_COMMAND = ("CARGO_PROFILE_RELEASE_STRIP=debuginfo cargo zigbuild --frozen --release -j 1 "
                 f"--target {TARGET}.2.39 -p verum_proof -p verum_source_proof "
                 f"--features verum_proof/process --bin {NATIVE} --bin {SOURCE}")


def build_commands():
    flags = ["rustup", "run", TOOLCHAIN, "cargo", "build", "--frozen", "--release", "-j", "1"]
    return [[*flags, "-p", "verum_proof", "--features", "process", "--bin", NATIVE],
            [*flags, "-p", "verum_source_proof", "--bin", SOURCE]]


def check_versions(versions, cross):
    # The independently pinned bytes bind exact tool output. In particular, no
    # assumption about the LLVM distributor is needed for a cross candidate.
    version = r"\d+\.\d+\.\d+(?:[-+][\w.+-]+)?"
    extra = {"zig": version, "cargo-zigbuild": "cargo-zigbuild " + version,
             "llvm-readelf": rf"(?:[^\n]+ )?LLVM version {version}(?:\n[^\0]*)?"} if cross else {}
    require(isinstance(versions, dict) and versions.keys() == (TOOL_COMMITS.keys() | extra.keys())
            and all(isinstance(v, str) for v in versions.values()), "invalid preparation tools")
    for tool, pattern in extra.items():
        require(re.fullmatch(pattern, versions[tool]), f"invalid {tool} version")
    for tool, commit in TOOL_COMMITS.items():
        lines = versions[tool].splitlines()
        release = "1.100.0-nightly"
        require(lines and lines[0] == f"{tool} {release} ({commit[:9]} 2026-08-19)",
                f"unexpected {tool} version")
        for key, value in (("commit-hash", commit), ("host", CROSS_HOST if cross else TARGET),
                           ("commit-date", "2026-08-19"), ("release", release)):
            same([s for s in lines if s.startswith(key + ":")], [f"{key}: {value}"],
                 f"unexpected {tool} {key}")


def check_preparation(record, revision, pin, manifest_sha256, elaborator):
    """Validate the approved record. The caller independently measures its ABI table."""
    same(revision, REVISION, "reviewed worker revision")
    same(elaborator, gate.GST_ELABORATOR, "reviewed elaborator")
    same(pin["checker"], CHECKER, "reviewed checker")
    require(isinstance(record, dict) and record.get("schema") in (LINUX, CROSS),
            "unsupported preparation schema")
    cross = record["schema"] == CROSS
    check_versions(record.get("versions"), cross)
    require(isinstance(record.get("abi"), dict) and record["abi"].keys() == {NATIVE, SOURCE},
            "expected ABI metadata for both workers")
    expected = dict(schema=record["schema"], revision=revision, target=TARGET,
                    cargo_lock_sha256=LOCK_SHA256, checker_input_sha256=CHECKER_INPUT_SHA256,
                    manifest_sha256=manifest_sha256, pin=pin, workers_executed=False,
                    versions=record["versions"], abi=record["abi"])
    if cross:
        tools = record.get("preparation_tools")
        require(isinstance(tools, str) and re.fullmatch("[0-9a-f]{40}", tools),
                "invalid preparation tools revision")
        expected.update(qualification="cross_pending", linux_replay="not_run",
                        linux_abi="static_elf_inspection_only", host=CROSS_HOST,
                        requested_toolchain=TOOLCHAIN, toolchain_file_sha256=TOOLCHAIN_SHA256,
                        archive_inputs_checked=171, preparation_tools=tools, command=CROSS_COMMAND,
                        expected_checker=CHECKER, expected_elaborator=elaborator,
                        profiles=[gate.PI, gate.FINITE, gate.NATIVE])
    else:
        expected.update(qualification="pending", host_glibc="2.39", commands=build_commands(),
                        toolchain=TOOLCHAIN, toolchain_sha256=TOOLCHAIN_SHA256,
                        source_profiles=[gate.PI, gate.FINITE], elaborator=elaborator)
    same(record, expected, "preparation policy")
