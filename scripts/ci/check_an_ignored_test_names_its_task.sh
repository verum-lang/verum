#!/usr/bin/env bash
# An ignored test must name its task.
# A file and line number cannot establish ownership across edits.
set -euo pipefail
cd "$(dirname "$0")/../.."
exec python3 -B scripts/ci/ignored_tests.py "$@"
