#!/usr/bin/env pwsh
# Automated Windows build entrypoint for Verum.
#
# Steps performed:
#   1. Load the MSVC environment for the Rust host.
#   2. Select VERUM_LLVM_DIR, VERUM_LLVM_BUILD_ROOT/install, or llvm/install.
#   3. Build a missing managed SDK, then expose lld-link and libclang before Cargo.
#   4. Run cargo from the workspace root.
#
# A fresh checkout takes 1-2 h and ~50 GB of disk (LLVM + Z3 are built from
# source). Subsequent builds reuse llvm/install/ and are far faster.
#
# Prerequisites (the script verifies and reports each):
#   - Visual Studio 2019+ with the "Desktop development with C++" workload
#   - Git for Windows (provides bash, required by llvm/build.sh)
#   - winget (used to auto-install ninja if missing)
#
# Usage:
#   .\build-windows.ps1                      # release build
#   .\build-windows.ps1 -DebugBuild          # debug build
#   .\build-windows.ps1 -CargoArgs -p verum_cli   # extra args passed to cargo

[CmdletBinding()]
param(
    [switch]$DebugBuild,
    [Parameter(ValueFromRemainingArguments = $true)]
    [string[]]$CargoArgs
)

$ErrorActionPreference = 'Stop'

$repo = $PSScriptRoot
. (Join-Path $repo 'scripts\windows-llvm.ps1')
$llvmInstall = Resolve-VerumLlvmInstall -Repository $repo

Push-Location -LiteralPath $repo
try {
    $hostLine = & rustc -vV | Select-String '^host: '
    if ($LASTEXITCODE -ne 0) { throw "Could not identify the Rust host." }
    switch ("$hostLine") {
        'host: x86_64-pc-windows-msvc' { $arch = 'amd64' }
        'host: aarch64-pc-windows-msvc' { $arch = 'arm64' }
        default { throw "Unsupported Windows Rust host: $hostLine" }
    }
} finally {
    Pop-Location
}

function Find-VsInstall {
    $vswhere = "${env:ProgramFiles(x86)}\Microsoft Visual Studio\Installer\vswhere.exe"
    if (-not (Test-Path $vswhere)) {
        throw "vswhere.exe not found. Install Visual Studio 2019+ with the 'Desktop development with C++' workload."
    }
    $component = if ($arch -eq 'arm64') {
        'Microsoft.VisualStudio.Component.VC.Tools.ARM64'
    } else {
        'Microsoft.VisualStudio.Component.VC.Tools.x86.x64'
    }
    $path = & $vswhere -latest -products * `
        -requires $component `
        -property installationPath
    if (-not $path) {
        throw "No Visual Studio with the MSVC C++ toolset found. Install the 'Desktop development with C++' workload."
    }
    return $path
}

Write-Host "==> Locating Visual Studio..." -ForegroundColor Cyan
$vs = Find-VsInstall
Write-Host "    $vs"

Write-Host "==> Loading MSVC environment ($arch)..." -ForegroundColor Cyan
# vsdevcmd.bat (invoked by Enter-VsDevShell) probes for vswhere on PATH
# during init; without that, it prints "'vswhere.exe' is not recognized"
# even though the env still loads correctly. Add the VS Installer dir to
# PATH first so the cosmetic warning is suppressed.
$vsInstallerDir = "${env:ProgramFiles(x86)}\Microsoft Visual Studio\Installer"
if (Test-Path "$vsInstallerDir\vswhere.exe") {
    $env:Path = "$vsInstallerDir;$env:Path"
}
Import-Module "$vs\Common7\Tools\Microsoft.VisualStudio.DevShell.dll"
Enter-VsDevShell -VsInstallPath $vs -SkipAutomaticLocation `
    -DevCmdArguments "-arch=$arch -host_arch=amd64" | Out-Null

# ninja is mandatory: llvm/build.sh uses it as the CMake generator on Windows
# (the "Unix Makefiles" fallback needs `make`, which MSVC does not ship).
if (-not (Get-Command ninja -ErrorAction SilentlyContinue)) {
    Write-Host "==> ninja not found - installing via winget..." -ForegroundColor Yellow
    winget install --id Ninja-build.Ninja `
        --accept-source-agreements --accept-package-agreements --disable-interactivity
    $env:Path = "$env:LOCALAPPDATA\Microsoft\WinGet\Links;$env:Path"
}

# bash is required: build.rs invokes llvm/build.sh through it on Windows.
if (-not $env:VERUM_LLVM_DIR -and -not (Get-Command bash -ErrorAction SilentlyContinue)) {
    throw "bash not found. Install Git for Windows so the local LLVM build (llvm/build.sh) can run."
}

# An explicit SDK is authoritative. Never bootstrap a different prefix.
if (-not $env:VERUM_LLVM_DIR) {
    Push-Location -LiteralPath (Join-Path $repo 'llvm')
    try {
        if (Test-Path -LiteralPath $llvmInstall) {
            & bash ./build.sh --check
        } else {
            & bash ./build.sh
        }
        if ($LASTEXITCODE -ne 0) {
            throw "LLVM preparation failed at $llvmInstall (exit code $LASTEXITCODE)."
        }
    } finally {
        Pop-Location
    }
}
Set-VerumLlvmEnvironment -Repository $repo -Install $llvmInstall -Managed:(-not $env:VERUM_LLVM_DIR)
if (-not (Test-Path -LiteralPath (Join-Path $repo 'vendor/z3/CMakeLists.txt'))) {
    throw "Run git submodule update --init --depth 1 -- vendor/z3 before building."
}
Write-Host "==> Toolchain:" -ForegroundColor Cyan
foreach ($t in 'cmake', 'cl', 'ninja', 'bash', 'git', 'cargo', 'lld-link') {
    $c = Get-Command $t -ErrorAction SilentlyContinue
    Write-Host ("    {0,-9} {1}" -f $t, $(if ($c) { $c.Source } else { 'MISSING' }))
}

# Build an explicit argument array. Splatting (@var) is avoided on purpose:
# a single-element array unwraps to a scalar string, and splatting a string
# passes it character-by-character to the native command.
$cargoArgv = [System.Collections.Generic.List[string]]::new()
$cargoArgv.Add('build')
if (-not $DebugBuild) { $cargoArgv.Add('--release') }
if ($CargoArgs) { $CargoArgs | ForEach-Object { $cargoArgv.Add($_) } }
Write-Host "==> cargo $($cargoArgv -join ' ')" -ForegroundColor Cyan
# Cargo prints normal progress ("Compiling X v1.2.3") to stderr. Under
# `$ErrorActionPreference = 'Stop'` + a `2>&1`/Tee-Object/log-capture
# pipeline, PowerShell wraps each stderr line as a NativeCommandError
# and aborts the script on the first one. Relax the preference for
# the cargo call only — we still gate success on `$LASTEXITCODE`.
Push-Location -LiteralPath $repo
$prevErrorPref = $ErrorActionPreference
$ErrorActionPreference = 'Continue'
try {
    & cargo $cargoArgv.ToArray()
    $code = $LASTEXITCODE
}
finally {
    $ErrorActionPreference = $prevErrorPref
    Pop-Location
}
Write-Host "==> cargo build exit code: $code" -ForegroundColor $(if ($code -eq 0) { 'Green' } else { 'Red' })
exit $code
