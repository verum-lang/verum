#!/usr/bin/env python3
"""Require the version tag and the successful main CI to name the built commit."""

import json
import os
import subprocess
import sys

from check_release_assets import release_channel


def require_ci(data, repository, commit):
    runs = data["workflow_runs"]
    if not runs or data["total_count"] != len(runs):
        raise ValueError("no complete CI run history for the release commit")
    # A successful older run cannot override a failed or active rerun.
    run = max(runs, key=lambda entry: entry["run_number"])
    if (run["head_sha"] != commit or run["repository"]["full_name"] != repository
            or run["head_branch"] != "main" or run["event"] != "push"
            or run["status"] != "completed" or run["conclusion"] != "success"):
        raise ValueError(f"main CI did not qualify {commit}")
    return run["id"]


def output(*args):
    return subprocess.check_output(args, text=True, timeout=60).strip()


def check(repository, tag):
    release_channel(tag)
    commit = output("git", "rev-parse", "HEAD")
    # Resolve both lightweight and annotated tags. A queued job can outlive a tag.
    output("git", "fetch", "--no-tags", "--depth=1", "origin", f"refs/tags/{tag}")
    if output("git", "rev-parse", "FETCH_HEAD^{commit}") != commit:
        raise ValueError(f"{tag} no longer names {commit}")
    endpoint = (f"repos/{repository}/actions/workflows/ci.yml/runs"
                f"?event=push&branch=main&head_sha={commit}&per_page=100")
    run = require_ci(json.loads(output("gh", "api", endpoint)), repository, commit)
    print(f"Verified {tag} at {commit} with main CI run {run}")


if __name__ == "__main__":
    try:
        check(os.environ["GITHUB_REPOSITORY"], os.environ["GITHUB_REF_NAME"])
    except (ValueError, KeyError, TypeError, OSError, subprocess.SubprocessError) as error:
        sys.exit(f"release commit check failed: {error}")
