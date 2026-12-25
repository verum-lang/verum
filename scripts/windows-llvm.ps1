# Keep the SDK selection identical to crates/llvm/host_llvm.rs.
function Resolve-VerumLlvmInstall {
    param(
        [Parameter(Mandatory)][string]$Repository,
        [string]$Prefix = $env:VERUM_LLVM_DIR,
        [string]$BuildRoot = $env:VERUM_LLVM_BUILD_ROOT
    )

    if ($Prefix) {
        if (-not [IO.Path]::IsPathFullyQualified($Prefix)) {
            throw "VERUM_LLVM_DIR must be an absolute path: $Prefix"
        }
        return [IO.Path]::GetFullPath($Prefix)
    }
    if (-not $BuildRoot) {
        $BuildRoot = Join-Path $Repository 'llvm'
    }
    if (-not [IO.Path]::IsPathFullyQualified($BuildRoot)) {
        throw "VERUM_LLVM_BUILD_ROOT must be an absolute path: $BuildRoot"
    }
    $root = [IO.Path]::GetFullPath($BuildRoot)
    if ([IO.Path]::GetPathRoot($root) -eq $root) {
        throw "VERUM_LLVM_BUILD_ROOT must be below the drive root."
    }
    return Join-Path $root 'install'
}

# Compare names ordinally. A list with a duplicate is not a valid profile,
# even when removing the duplicate would leave all required targets.
function Assert-VerumLlvmTargets {
    param([string[]]$Definitions, [string]$Reported, [string[]]$Required)

    $declared = [Collections.Generic.HashSet[string]]::new([StringComparer]::Ordinal)
    foreach ($line in $Definitions) {
        if ($line -cnotmatch '^\s*LLVM_TARGET') { continue }
        if ($line -cnotmatch '^\s*LLVM_TARGET\s*\(\s*([A-Za-z][A-Za-z0-9_]*)\s*\)\s*$' -or
            -not $declared.Add($Matches[1])) {
            throw "Invalid or duplicate backend in Targets.def at '$line'."
        }
    }
    $built = [Collections.Generic.HashSet[string]]::new([StringComparer]::Ordinal)
    foreach ($name in ($Reported.Trim() -split '\s+')) {
        if ($name -cnotmatch '^[A-Za-z][A-Za-z0-9_]*$' -or -not $built.Add($name)) {
            throw "Invalid or duplicate backend '$name' in llvm-config --targets-built."
        }
    }
    if (-not $built.Count -or -not $built.SetEquals($declared)) {
        throw "Targets.def ($($declared -join ' ')) disagrees with llvm-config --targets-built ($Reported)."
    }
    if ($null -ne $Required -and ($Required.Count -ne $built.Count -or -not $built.SetEquals($Required))) {
        throw "Expected LLVM backends from llvm.toml ($($Required -join ' ')), found '$Reported'. Use a fresh VERUM_LLVM_BUILD_ROOT."
    }
}

function Set-VerumLlvmEnvironment {
    param(
        [Parameter(Mandatory)][string]$Repository,
        [Parameter(Mandatory)][string]$Install,
        [switch]$Managed
    )

    $bin = Join-Path $Install 'bin'
    foreach ($name in 'llvm-config.exe', 'lld-link.exe', 'libclang.dll') {
        $tool = Join-Path $bin $name
        if (-not (Test-Path -LiteralPath $tool -PathType Leaf)) {
            throw "Missing SDK component at $tool"
        }
    }
    $toml = Join-Path $Repository 'llvm\llvm.toml'
    $pins = @(Select-String -LiteralPath $toml -Pattern '^tag\s*=\s*"llvmorg-(\d+\.\d+\.\d+)"\s*$')
    if ($pins.Count -ne 1) { throw "Expected one LLVM release in llvm\llvm.toml." }
    $expected = $pins[0].Matches[0].Groups[1].Value
    $config = Join-Path $bin 'llvm-config.exe'
    $version = & $config --version
    if ($LASTEXITCODE -ne 0 -or "$version" -cne $expected) {
        throw "Expected LLVM $expected at $Install, found '$version'."
    }
    $definitions = Get-Content -LiteralPath (Join-Path $Install 'include\llvm\Config\Targets.def') -ErrorAction Stop
    $built = & $config --targets-built
    if ($LASTEXITCODE -ne 0) { throw "Cannot read LLVM targets from $config." }
    $argsToCheck = @{Definitions=$definitions; Reported=($built -join ' ')}
    if ($Managed -or (Test-Path -LiteralPath (Join-Path $Install 'verum-llvm.commit'))) {
        $lines = @(Select-String -LiteralPath $toml -CaseSensitive -Pattern '^targets\s*=')
        if ($lines.Count -ne 1 -or
            $lines[0].Line -cnotmatch '^targets\s*=\s*\[\s*("[A-Za-z][A-Za-z0-9_]*"(?:\s*,\s*"[A-Za-z][A-Za-z0-9_]*")*)\s*\]\s*$') {
            throw "Expected a single list of LLVM backends in $toml."
        }
        $argsToCheck.Required = ($Matches[1] -replace '"', '') -split '\s*,\s*'
    }
    Assert-VerumLlvmTargets @argsToCheck
    $env:Path = "$bin;$env:Path"
    $env:LIBCLANG_PATH = $bin
    if (-not $env:VERUM_LLVM_BIN_DIR) { $env:VERUM_LLVM_BIN_DIR = $bin }
}
