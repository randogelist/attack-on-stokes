param(
    [Parameter(Mandatory = $true)]
    [ValidateNotNullOrEmpty()]
    [string]$OutputDirectory
)

$ErrorActionPreference = 'Stop'

$rootResult = & git rev-parse --show-toplevel
if ($LASTEXITCODE -ne 0 -or !$rootResult) {
    throw 'Run this script from inside a full attack-on-stokes Git checkout.'
}
$repoRoot = $rootResult.Trim()

if ([IO.Path]::IsPathRooted($OutputDirectory) -or
    $OutputDirectory -match '(^|[\\/])\.\.([\\/]|$)') {
    throw 'OutputDirectory must be a safe repository-relative path.'
}

$source = Join-Path $repoRoot 'native-kernel/tools/zeta7_source_editor_uncompiled.c'
$map = Join-Path $repoRoot 'native-kernel/zeta7-source-editor.tsv'
if (!(Test-Path -LiteralPath $source -PathType Leaf)) { throw "C source missing: $source" }
if (!(Test-Path -LiteralPath $map -PathType Leaf)) { throw "Source map missing: $map" }

$out = Join-Path $repoRoot $OutputDirectory
if (Test-Path -LiteralPath $out) {
    throw "Output already exists; choose a fresh directory: $out"
}

$compiler = $null
foreach ($candidate in @('cl.exe', 'clang.exe', 'gcc.exe')) {
    $found = Get-Command $candidate -ErrorAction SilentlyContinue
    if ($found) { $compiler = $found; break }
}
if (!$compiler) {
    throw 'No installed C11 compiler found. Open a configured Visual Studio Developer PowerShell, or add clang/gcc to PATH. No compiler will be installed automatically.'
}

$tempRoot = [IO.Path]::GetTempPath()
$tempDir = Join-Path $tempRoot ("zeta7-source-editor-" + $PID)
if (Test-Path -LiteralPath $tempDir) { throw "Temporary build directory already exists: $tempDir" }
New-Item -ItemType Directory -Path $tempDir | Out-Null
$exe = Join-Path $tempDir 'zeta7-source-editor.exe'
$compileExit = 1

try {
    if ($compiler.Name -like 'cl*') {
        $obj = Join-Path $tempDir 'zeta7_source_editor.obj'
        Push-Location $tempDir
        try {
            & $compiler.Source /nologo /std:c11 /O2 /W4 /D_CRT_SECURE_NO_WARNINGS "/Fo:$obj" "/Fe:$exe" $source
            $compileExit = $LASTEXITCODE
        }
        finally { Pop-Location }
    }
    else {
        & $compiler.Source -std=c11 -O2 -Wall -Wextra -D_CRT_SECURE_NO_WARNINGS $source -o $exe
        $compileExit = $LASTEXITCODE
    }

    if ($compileExit -ne 0 -or !(Test-Path -LiteralPath $exe -PathType Leaf)) {
        throw "C source-editor build failed (exit $compileExit). The source remains marked _uncompiled."
    }

    & $exe --repo $repoRoot --map 'native-kernel/zeta7-source-editor.tsv' --out $OutputDirectory
    $runExit = $LASTEXITCODE
    if ($runExit -ne 0) {
        throw "Source closure harvesting failed (exit $runExit). Inspect unresolved-imports.tsv in the new output directory."
    }

    Write-Output 'ZETA7_SOURCE_CLOSURE_HARVEST_COMPLETE'
    Write-Output "OUTPUT=$out"
    Write-Output 'CLASSIFICATION=SOURCE_CLOSURE_HARVESTED_NOT_NATIVE'
}
finally {
    if (Test-Path -LiteralPath $tempDir) {
        Remove-Item -LiteralPath $tempDir -Recurse -Force
    }
}
