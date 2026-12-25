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

function Set-VerumLlvmEnvironment {
    param([Parameter(Mandatory)][string]$Repository, [Parameter(Mandatory)][string]$Install)

    $bin = Join-Path $Install 'bin'
    foreach ($name in 'llvm-config.exe', 'lld-link.exe', 'libclang.dll') {
        $tool = Join-Path $bin $name
        if (-not (Test-Path -LiteralPath $tool -PathType Leaf)) {
            throw "Missing SDK component at $tool"
        }
    }
    $pins = @(Select-String -LiteralPath (Join-Path $Repository 'llvm\llvm.toml') -Pattern '^tag\s*=\s*"llvmorg-(\d+\.\d+\.\d+)"\s*$')
    if ($pins.Count -ne 1) { throw "Expected one LLVM release in llvm\llvm.toml." }
    $expected = $pins[0].Matches[0].Groups[1].Value
    $config = Join-Path $bin 'llvm-config.exe'
    $version = & $config --version
    if ($LASTEXITCODE -ne 0 -or "$version" -cne $expected) {
        throw "Expected LLVM $expected at $Install, found '$version'."
    }
    $env:Path = "$bin;$env:Path"
    $env:LIBCLANG_PATH = $bin
    if (-not $env:VERUM_LLVM_BIN_DIR) { $env:VERUM_LLVM_BIN_DIR = $bin }
}
