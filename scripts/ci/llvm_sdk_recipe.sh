#!/usr/bin/env bash
# Source from the repository root in both build-llvm and fetch-llvm.
# Hash files individually so boundaries matter. Ignore checkout CRLF on
# Windows, where the same inputs must select the Linux resolve job's tag.
LLVM_TAG=$(awk -F'"' '/^tag[[:space:]]*=/ {print $2}' llvm/llvm.toml)
[[ "$LLVM_TAG" =~ ^llvmorg-[0-9]+\.[0-9]+\.[0-9]+$ ]] || {
    echo "Expected one llvmorg release in llvm/llvm.toml" >&2
    exit 1
}
RECIPE=$(
    for file in llvm/llvm.toml llvm/emission-profiles.json llvm/build.sh scripts/ci/check_llvm_sdk.py \
        scripts/ci/llvm_sdk_recipe.sh .github/workflows/build-llvm.yml; do
        tr -d '\r' < "$file" | git hash-object --stdin || exit 1
    done | git hash-object --stdin
)
export PREBUILT_TAG="llvm-prebuilt-${LLVM_TAG}-${RECIPE}"
llvm_sdk_archive_name() {
    printf 'verum-llvm-%s-%s.tar.zst\n' "$LLVM_TAG" "$1"
}
