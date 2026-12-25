# Run on the Windows release hosts, using the already verified SDK.
$ErrorActionPreference = 'Stop'
$repo = [IO.Path]::GetFullPath((Join-Path $PSScriptRoot '..\..\..'))
. (Join-Path $repo 'scripts\windows-llvm.ps1')

$tokens = $syntaxErrors = $null
[void][System.Management.Automation.Language.Parser]::ParseFile(
    (Join-Path $repo 'build-windows.ps1'), [ref]$tokens, [ref]$syntaxErrors)
if ($syntaxErrors.Count) { throw ($syntaxErrors -join [Environment]::NewLine) }
$actual = Join-Path $repo 'llvm\install'
if ((Resolve-VerumLlvmInstall -Repository $repo -Prefix '' -BuildRoot '') -ne $actual) {
    throw 'Unexpected default LLVM prefix.'
}
foreach ($argsToReject in @(@{Prefix='relative'}, @{BuildRoot='relative'; Prefix=''})) {
    $rejected = $false
    try { Resolve-VerumLlvmInstall -Repository $repo @argsToReject | Out-Null }
    catch { $rejected = $true }
    if (-not $rejected) { throw 'Relative SDK path accepted.' }
}

$defs = @('#ifndef LLVM_TARGET', '#endif', 'LLVM_TARGET(X86)', 'LLVM_TARGET(AVR)')
Assert-VerumLlvmTargets -Definitions $defs -Reported "AVR X86"
Assert-VerumLlvmTargets -Definitions $defs -Reported "AVR X86" -Required @('X86', 'AVR')
foreach ($invalid in @(
    @{Definitions=$defs; Reported='AVR X86'; Required=@('AVR', 'X86', 'Mips')},
    @{Definitions=$defs; Reported='AVR X86'; Required=@('AVR', 'X86', 'X86')},
    @{Definitions=$defs; Reported='AVR x86'},
    @{Definitions=$defs; Reported='AVR X86 X86'},
    @{Definitions=$defs; Reported='AVR'},
    @{Definitions=($defs + 'LLVM_TARGET(AVR)'); Reported='AVR X86'},
    @{Definitions=($defs + 'LLVM_TARGET(AVR) etc'); Reported='AVR X86'},
    @{Definitions=@(); Reported=''}
)) {
    $rejected = $false
    try { Assert-VerumLlvmTargets @invalid }
    catch { $rejected = $true }
    if (-not $rejected) { throw 'Invalid SDK target set accepted.' }
}

# A junction keeps the full installation in place while exercising actual
# executable lookup and invocation through an absolute path with spaces.
$root = Join-Path $env:RUNNER_TEMP ("Verum SDK " + [guid]::NewGuid())
$prefix = Join-Path $root 'install'
New-Item -ItemType Directory -Path $root | Out-Null
try {
    New-Item -ItemType Junction -Path $prefix -Target $actual | Out-Null
    try {
        $managed = Resolve-VerumLlvmInstall -Repository $repo -Prefix '' -BuildRoot $root
        $external = Resolve-VerumLlvmInstall -Repository $repo -Prefix $prefix -BuildRoot 'ignored'
        if ($managed -ne $prefix -or $external -ne $prefix) { throw 'SDK precedence changed.' }
        $env:VERUM_LLVM_BIN_DIR = $null
        Set-VerumLlvmEnvironment -Repository $repo -Install $external
        $bin = Join-Path $prefix 'bin'
        if ($env:LIBCLANG_PATH -ne $bin -or $env:VERUM_LLVM_BIN_DIR -ne $bin) {
            throw 'Wrong bindgen or LLVM tool directory.'
        }
        $linker = (Get-Command lld-link.exe -CommandType Application | Select-Object -First 1).Source
        if ($linker -ne (Join-Path $bin 'lld-link.exe')) { throw "Wrong linker: $linker" }
    } finally {
        [IO.Directory]::Delete($prefix, $false)
    }
} finally {
    [IO.Directory]::Delete($root, $false)
}
