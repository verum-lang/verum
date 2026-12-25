#!/bin/bash
# Build LLVM/LLD/MLIR from source
#
# Usage:
#   ./build.sh                    # Build using llvm.toml config
#   ./build.sh --check            # Validate the installed SDK
#   ./build.sh --clean            # Remove the build and install trees
#
# Prerequisites:
#   - CMake 3.20+
#   - Python 3.11+ (SDK validation)
#   - Ninja (recommended) or Make
#   - C++ compiler (GCC 9+, Clang 12+, or MSVC 2019+)
#   - ~50GB disk space for build
#   - ~16GB RAM recommended

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CONFIG_FILE="$SCRIPT_DIR/llvm.toml"
# Colors for output
RED='\033[0;31m'
GREEN='\033[0;32m'
YELLOW='\033[1;33m'
BLUE='\033[0;34m'
NC='\033[0m' # No Color

log_info() { echo -e "${BLUE}[INFO]${NC} $1"; }
log_success() { echo -e "${GREEN}[SUCCESS]${NC} $1"; }
log_warn() { echo -e "${YELLOW}[WARN]${NC} $1" >&2; }
log_error() { echo -e "${RED}[ERROR]${NC} $1" >&2; }

# True when running under a Windows bash (Git-Bash / MSYS2 / Cygwin).
is_windows() {
    case "$(uname -s)" in
        MINGW*|MSYS*|CYGWIN*) return 0 ;;
        *) return 1 ;;
    esac
}

ROOT="${VERUM_LLVM_BUILD_ROOT:-$SCRIPT_DIR}"
if is_windows; then
    # Cargo and PowerShell pass an absolute native path on Windows.
    [[ ! "$ROOT" =~ ^[A-Za-z]:[/\\] ]] || ROOT=$(cygpath -u "$ROOT")
    [[ ! "$ROOT" =~ ^/[A-Za-z]/*$ ]] || { log_error "Cannot use a drive root"; exit 1; }
fi
[[ "$ROOT" == /* && "$ROOT" != / ]] || { echo "Use an absolute LLVM build root below /" >&2; exit 1; }
SOURCE_DIR="$ROOT/llvm-project"
BUILD_DIR="$ROOT/build"
INSTALL_DIR="$ROOT/install"

# Path to the installed llvm-config, accounting for the .exe suffix on Windows.
llvm_config_path() {
    if [[ -f "$INSTALL_DIR/bin/llvm-config.exe" ]]; then
        echo "$INSTALL_DIR/bin/llvm-config.exe"
    else
        echo "$INSTALL_DIR/bin/llvm-config"
    fi
}

# Parse llvm.toml to get configuration
parse_config() {
    if [[ ! -f "$CONFIG_FILE" ]]; then
        log_error "Config file not found: $CONFIG_FILE"
        exit 1
    fi

    # Extract values using grep + cut/awk (more reliable than sed on macOS)
    # Format: key = "value" or key = [array]
    LLVM_TAG=$(awk -F'"' '/^tag[[:space:]]*=/ {print $2}' "$CONFIG_FILE")
    LLVM_COMMIT=$(awk -F'"' '/^commit[[:space:]]*=/ {print $2}' "$CONFIG_FILE")
    [[ "$LLVM_TAG" =~ ^llvmorg-[0-9]+\.[0-9]+\.[0-9]+$ && "$LLVM_COMMIT" =~ ^[0-9a-f]{40}$ ]] || {
        log_error "Expected one release tag and a full commit in $CONFIG_FILE"
        exit 1
    }
    LLVM_VERSION="${LLVM_TAG#llvmorg-}"
    LLVM_REPO=$(grep '^repo' "$CONFIG_FILE" | head -1 | cut -d'"' -f2)
    LLVM_PROJECTS=$(grep '^projects' "$CONFIG_FILE" | cut -d'[' -f2 | cut -d']' -f1 | tr -d '" ' | tr ',' ';')
    # These simple readers accept only the canonical single-line string list.
    # An incomplete line must never silently reduce the managed profile.
    LLVM_TARGETS=$(LC_ALL=C awk '
        /^targets[[:space:]]*=/ {
            if (++lines != 1 || $0 !~ /^targets[[:space:]]*=[[:space:]]*\[[[:space:]]*"[A-Za-z][A-Za-z0-9_]*"([[:space:]]*,[[:space:]]*"[A-Za-z][A-Za-z0-9_]*")*[[:space:]]*\][[:space:]]*$/) exit 1
            sub(/^[^[]*\[/, ""); gsub(/[][:space:]"]/, "")
            n = split($0, names, ",")
            for (i = 1; i <= n; i++) if (seen[names[i]]++) exit 1
            gsub(/,/, ";"); print
        }
        END { if (lines != 1) exit 1 }
    ' "$CONFIG_FILE") || { log_error "Invalid or duplicate targets in $CONFIG_FILE"; exit 1; }
    BUILD_TYPE=$(grep '^build_type' "$CONFIG_FILE" | cut -d'"' -f2)
    SHALLOW=$(grep '^shallow' "$CONFIG_FILE" | cut -d'=' -f2 | tr -d ' ')

    # Empty build inputs must not silently select a CMake default.
    [[ -n "$LLVM_REPO" && -n "$LLVM_TARGETS" && -n "$LLVM_PROJECTS" && -n "$BUILD_TYPE" ]] || {
        log_error "Incomplete LLVM build configuration"
        exit 1
    }
}

# Targets.def controls LLVMInitializeAllTargets. Check it independently
# from the linked configuration, including extra or repeated entries.
check_targets() {
    local header="$INSTALL_DIR/include/llvm/Config/Targets.def" built
    [[ -s "$header" ]] || { log_error "Missing $header"; return 1; }
    built=$("$1" --targets-built) || { log_error "Failed to read LLVM targets from $1"; return 1; }
    LC_ALL=C awk -v required="$LLVM_TARGETS" -v reported="$built" '
        function reject(source, detail) {
            print source ": " detail > "/dev/stderr"
            bad = 1
        }
        BEGIN {
            n = split(required, list, ";")
            for (i = 1; i <= n; i++) wanted[list[i]] = 1
            gsub(/[[:space:]]+/, " ", reported)
            n = split(reported, list, " ")
            for (i = 1; i <= n; i++)
                if (!(list[i] in wanted) || built[list[i]]++)
                    reject("llvm-config --targets-built", "unexpected or duplicate backend " list[i])
        }
        /^[[:space:]]*LLVM_TARGET/ {
            if ($0 !~ /^[[:space:]]*LLVM_TARGET[[:space:]]*\([[:space:]]*[A-Za-z][A-Za-z0-9_]*[[:space:]]*\)[[:space:]]*$/) {
                reject(FILENAME, "malformed entry " $0)
                next
            }
            sub(/^[^(]*\(/, ""); gsub(/[)[:space:]]/, "")
            if (!($0 in wanted) || declared[$0]++)
                reject(FILENAME, "unexpected or duplicate backend " $0)
        }
        END {
            for (name in wanted) {
                if (!built[name]) reject("llvm-config --targets-built", "missing backend " name)
                if (!declared[name]) reject(FILENAME, "missing backend " name)
            }
            if (bad) exit 1
        }
    ' "$header" || { log_error "Expected backends from $CONFIG_FILE. Use a fresh VERUM_LLVM_BUILD_ROOT."; return 1; }
}

# A successful command alone says nothing about the LLVM API it provides.
check_install() {
    local config version name tool output
    config=$(llvm_config_path)
    [[ -x "$config" ]] || { log_error "Missing $config"; return 1; }
    version=$("$config" --version | tr -d '\r')
    [[ "$version" == "$LLVM_VERSION" ]] || {
        log_error "Expected LLVM $LLVM_VERSION at $INSTALL_DIR, found $version. Use a fresh VERUM_LLVM_BUILD_ROOT."
        return 1
    }
    printf '%s\n' "$LLVM_COMMIT" | cmp -s - "$INSTALL_DIR/verum-llvm.commit" || {
        log_error "Missing or stale LLVM source receipt for $LLVM_COMMIT"
        return 1
    }
    check_targets "$config"
    for name in llc opt llvm-link llvm-nm; do
        tool="$INSTALL_DIR/bin/$name"
        [[ ! -f "$tool.exe" ]] || tool="$tool.exe"
        [[ -x "$tool" ]] || { log_error "Missing $tool"; return 1; }
        output=$("$tool" --version | tr -d '\r')
        [[ "$(awk '/LLVM version / {print $NF}' <<< "$output")" == "$LLVM_VERSION" ]] || {
            log_error "$tool does not report LLVM $LLVM_VERSION"
            return 1
        }
    done
    if is_windows; then
        for name in libclang.dll lld-link.exe; do
            [[ -s "$INSTALL_DIR/bin/$name" ]] || { log_error "Missing bin/$name"; return 1; }
        done
    else
        local clang=libclang.so
        [[ "$(uname -s)" != Darwin ]] || clang=libclang.dylib
        [[ -s "$INSTALL_DIR/lib/$clang" ]] || { log_error "Missing lib/$clang"; return 1; }
    fi
    for name in LLVMCore LLVMTableGen MLIRIR MLIRCAPIIR MLIRCAPIRegisterEverything \
        MLIRCAPIExecutionEngine MLIRCAPITarget lldCommon lldELF lldCOFF lldMachO lldWasm; do
        [[ -s "$INSTALL_DIR/lib/lib$name.a" || -s "$INSTALL_DIR/lib/$name.lib" ]] || {
            log_error "Missing static library $name in $INSTALL_DIR/lib"; return 1
        }
    done
    for name in llvm-c/Core.h llvm-c/lto.h llvm/Config/llvm-config.h llvm/MC/TargetRegistry.h llvm/TableGen/Record.h \
        mlir/IR/OpBase.td mlir-c/IR.h mlir-c/RegisterEverything.h mlir-c/ExecutionEngine.h \
        mlir-c/Target/LLVMIR.h lld/Common/Driver.h lld/Common/Version.h lld/Common/Version.inc; do
        [[ -s "$INSTALL_DIR/include/$name" ]] || { log_error "Missing SDK header $name"; return 1; }
    done
    local header="$INSTALL_DIR/include/llvm/Config/llvm-config.h"
    if [[ "$(awk -F'"' '/^#define LLVM_VERSION_STRING / {print $2}' "$header")" != "$LLVM_VERSION" ]] ||
       grep -Eq '^#define[[:space:]]+LLVM_WITH_Z3[[:space:]]+1([[:space:]]|$)' "$header"; then
        log_error "Expected LLVM $LLVM_VERSION configured with LLVM_ENABLE_Z3_SOLVER=OFF"
        return 1
    fi
    local lld_version
    lld_version=$(awk -F'"' '/^#define LLD_VERSION_STRING / {print $2}' "$INSTALL_DIR/include/lld/Common/Version.inc")
    [[ "$lld_version" == "$LLVM_VERSION" ]] || {
        log_error "Expected LLD $LLVM_VERSION, found $lld_version"; return 1
    }
    python3 -B "$SCRIPT_DIR/../scripts/ci/check_llvm_sdk.py" --static-lto-only "$INSTALL_DIR"
    log_success "Verified $LLVM_TAG ($LLVM_COMMIT) and all configured targets"
}

verify_source() {
    local head
    head=$(git -C "$SOURCE_DIR" rev-parse --verify HEAD)
    [[ "$head" == "$LLVM_COMMIT" && -f "$SOURCE_DIR/llvm/CMakeLists.txt" ]] || {
        log_error "Expected $LLVM_TAG ($LLVM_COMMIT), found $head at $SOURCE_DIR. Use a fresh VERUM_LLVM_BUILD_ROOT."
        exit 1
    }
    git -C "$SOURCE_DIR" diff --quiet HEAD -- || { log_error "Modified LLVM source tree"; exit 1; }
}

clone_source() {
    if [[ ! -e "$SOURCE_DIR" ]]; then
        local clone_args=(--branch "$LLVM_TAG" --single-branch)
        [[ "$SHALLOW" == true ]] && clone_args+=(--depth 1)
        git clone "${clone_args[@]}" "$LLVM_REPO" "$SOURCE_DIR"
    fi
    verify_source
}

# Detect build tool (Ninja preferred)
detect_generator() {
    if command -v ninja &> /dev/null; then
        echo "Ninja"
    elif is_windows; then
        # The "Unix Makefiles" generator needs `make`, which MSVC
        # toolchains do not ship. Ninja is mandatory on Windows.
        log_error "Ninja not found — required on Windows."
        log_error "Install it: winget install Ninja-build.Ninja"
        exit 1
    else
        log_warn "Ninja not found, using Unix Makefiles (slower)"
        echo "Unix Makefiles"
    fi
}

# Detect number of parallel jobs
detect_jobs() {
    if [[ -f /proc/cpuinfo ]]; then
        # Linux
        nproc
    elif [[ "$(uname)" == "Darwin" ]]; then
        # macOS
        sysctl -n hw.ncpu
    elif [[ -n "${NUMBER_OF_PROCESSORS:-}" ]]; then
        # Windows (Git-Bash inherits NUMBER_OF_PROCESSORS from the environment)
        echo "$NUMBER_OF_PROCESSORS"
    else
        # Fallback
        echo 4
    fi
}

# LLVM's tools/lto target builds a shared library, even with the monolithic
# LLVM dylib disabled. LLVMLTO contains the C++ implementation, not the C API.
# Build the upstream C API as a separate compiler-host archive in the same
# CMake tree, with LLVM's own flags and generated headers. Leave the verified
# checkout untouched and keep this recipe inside the SDK cache key.
configure_lto_static() {
    local project="$BUILD_DIR/verum-lto-src"
    mkdir -p "$project"
    cat > "$project/CMakeLists.txt" <<'CMAKE'
add_library(LTOStatic STATIC
  "${LLVM_MAIN_SRC_DIR}/tools/lto/lto.cpp"
  "${LLVM_MAIN_SRC_DIR}/tools/lto/LTODisassembler.cpp")
add_dependencies(LTOStatic intrinsics_gen)
llvm_update_compile_flags(LTOStatic)
install(TARGETS LTOStatic ARCHIVE DESTINATION "lib${LLVM_LIBDIR_SUFFIX}" COMPONENT LTOStatic)
CMAKE
}

# Configure CMake
configure() {
    log_info "Configuring LLVM build..."

    local GENERATOR
    GENERATOR=$(detect_generator)

    log_info "CMake Generator: $GENERATOR"
    log_info "Projects: $LLVM_PROJECTS"
    log_info "Targets: $LLVM_TARGETS"
    log_info "Build Type: $BUILD_TYPE"
    configure_lto_static

    # CMake maps MinSizeRel to the selected compiler's native flags.
    # Keep caller-supplied SDK, architecture and toolchain flags intact.
    cmake -G "$GENERATOR" -B "$BUILD_DIR" -S "$SOURCE_DIR/llvm" \
        -DCMAKE_BUILD_TYPE="$BUILD_TYPE" \
        -DCMAKE_INSTALL_PREFIX="$INSTALL_DIR" \
        -DLLVM_ENABLE_PROJECTS="$LLVM_PROJECTS" \
        -DLLVM_EXTERNAL_PROJECTS=verum_lto \
        -DLLVM_EXTERNAL_VERUM_LTO_SOURCE_DIR="$BUILD_DIR/verum-lto-src" \
        -DLLVM_TARGETS_TO_BUILD="$LLVM_TARGETS" \
        \
        `# Static library configuration` \
        -DLLVM_BUILD_LLVM_DYLIB=OFF \
        -DLLVM_LINK_LLVM_DYLIB=OFF \
        -DLLVM_STATIC_LINK_CXX_STDLIB=ON \
        \
        `# Disable debugging features` \
        -DLLVM_ENABLE_ASSERTIONS=OFF \
        -DLLVM_ENABLE_EXPENSIVE_CHECKS=OFF \
        -DLLVM_ENABLE_CRASH_OVERRIDES=OFF \
        -DLLVM_ENABLE_BACKTRACES=OFF \
        \
        `# Disable optional dependencies` \
        -DLLVM_ENABLE_Z3_SOLVER=OFF \
        -DLLVM_ENABLE_ZLIB=OFF \
        -DLLVM_ENABLE_ZSTD=OFF \
        -DLLVM_ENABLE_TERMINFO=OFF \
        -DLLVM_ENABLE_LIBXML2=OFF \
        -DLLVM_ENABLE_LIBEDIT=OFF \
        -DLLVM_ENABLE_LIBPFM=OFF \
        -DLLVM_ENABLE_FFI=OFF \
        \
        `# Disable unnecessary components` \
        -DLLVM_INCLUDE_TESTS=OFF \
        -DLLVM_INCLUDE_BENCHMARKS=OFF \
        -DLLVM_INCLUDE_EXAMPLES=OFF \
        -DLLVM_INCLUDE_DOCS=OFF \
        -DLLVM_INCLUDE_GO_TESTS=OFF \
        -DLLVM_BUILD_TOOLS=ON \
        -DLLVM_BUILD_UTILS=OFF \
        \
        `# MLIR configuration` \
        -DMLIR_ENABLE_BINDINGS_PYTHON=OFF \
        -DMLIR_BUILD_MLIR_C_DYLIB=OFF \
        \
        `# Build optimization` \
        -DLLVM_OPTIMIZED_TABLEGEN=ON \
        `# Note: Cannot use LLD during bootstrap - it is built as part of LLVM` \
        \
        `# Strip symbols from installed libraries` \
        -DCMAKE_INSTALL_DO_STRIP=ON

    log_success "Configuration complete"
}

# Build LLVM
build() {
    log_info "Building LLVM (this may take 30-60 minutes)..."

    local JOBS
    JOBS="${CMAKE_BUILD_PARALLEL_LEVEL:-$(detect_jobs)}"
    [[ "$JOBS" =~ ^[1-9][0-9]*$ ]] || { log_error "Invalid positive job limit"; exit 1; }
    log_info "Using $JOBS parallel jobs"

    cmake --build "$BUILD_DIR" -j "$JOBS"

    log_success "Build complete"
}

# Install LLVM
install() {
    verify_source
    cmake --install "$BUILD_DIR"
    # Version.h includes this generated header. Some installs omit it.
    local version_inc="$BUILD_DIR/tools/lld/include/lld/Common/Version.inc"
    if [[ -s "$version_inc" ]]; then
        cp "$version_inc" "$INSTALL_DIR/include/lld/Common/Version.inc"
    fi
    printf '%s\n' "$LLVM_COMMIT" > "$INSTALL_DIR/verum-llvm.commit"
    check_install
}

clean() {
    # A custom root can contain directories unrelated to this build.
    # Validate both paths before removing either one.
    if [[ -e "$BUILD_DIR" ]] && ! grep -q '^CMAKE_PROJECT_NAME:STATIC=LLVM$' "$BUILD_DIR/CMakeCache.txt"; then
        log_error "Refusing to clean an unidentified build at $BUILD_DIR"
        return 1
    fi
    if [[ -e "$INSTALL_DIR" && ! -s "$INSTALL_DIR/verum-llvm.commit" ]]; then
        log_error "Refusing to clean an unidentified installation at $INSTALL_DIR"
        return 1
    fi
    log_info "Cleaning LLVM build and installation..."
    rm -rf -- "$BUILD_DIR" "$INSTALL_DIR"
    log_success "Clean complete"
}

# Create tarball for release
package() {
    local OS ARCH
    OS=$(uname -s | tr '[:upper:]' '[:lower:]')
    ARCH=$(uname -m)

    # Normalize arch names
    case "$ARCH" in
        x86_64) ARCH="x86_64" ;;
        aarch64|arm64) ARCH="arm64" ;;
    esac

    local ARCHIVE_NAME="llvm-${LLVM_TAG#llvmorg-}-${OS}-${ARCH}.tar.xz"

    log_info "Creating release archive: $ARCHIVE_NAME"

    cd "$ROOT"
    tar -cJf "$ARCHIVE_NAME" -C "$INSTALL_DIR" .

    log_success "Archive created: $ARCHIVE_NAME ($(du -h "$ARCHIVE_NAME" | cut -f1))"
}

# Main entry point
main() {
    log_info "LLVM Build Script for Verum"
    log_info "=============================="

    parse_config

    (( $# <= 1 )) || { log_error "Expected at most one option"; exit 2; }
    case "${1:-}" in
        --check) check_install; return ;;
        --clean) clean; return ;;
        --package) check_install; package; return ;;
        --help|-h) echo "Usage: $0 [--check|--clean|--package]"; return ;;
        "") ;;
        *) log_error "Use the configured $LLVM_TAG. Unsupported argument: $1"; exit 2 ;;
    esac
    if [[ "${VERUM_LLVM_REBUILD:-0}" != 1 && -e "$INSTALL_DIR" ]]; then
        check_install
        return
    fi
    clone_source
    if [[ "${VERUM_LLVM_REBUILD:-0}" == 1 ]]; then clean; fi
    configure
    build
    install

    log_success "LLVM build complete!"
    log_info "Install directory: $INSTALL_DIR"
    log_info ""
    log_info "To use in Rust builds, ensure this directory exists:"
    log_info "  export VERUM_LLVM_DIR=$INSTALL_DIR"
}

main "$@"
