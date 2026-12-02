#requires -Version 5.1
[CmdletBinding()]
param(
    [ValidateSet('Local')][string]$Mode = 'Local',
    [string]$Root = 'C:\G4330',
    [string]$BaseProject,
    [Alias('Threads')][ValidateRange(1,256)][int]$Processors = 16
)
Set-StrictMode -Version 2
$ErrorActionPreference = 'Stop'
$utf8 = [Text.UTF8Encoding]::new($false)
[Console]::OutputEncoding = $utf8
$OutputEncoding = $utf8
$toolchain = 'leanprover/lean4:v4.33.0'
$prerequisites = @('CInfSmall.Admission', 'C_INF_SIGMA_ZERO_SMALL_GLOBAL_REGULARITY', 'AnalyticalEmporerIdentity')
$targets = @('ModifiedNSE', 'ModifiedNSEChecks')

function Format-Message([string]$Line) {
    # Older installations include revision identifiers in directory names and compiler banners.
    return ($Line -replace '(?i)(?<![0-9a-f])[0-9a-f]{12,}(?![0-9a-f])','[revision]')
}

function Set-ChangedText([string]$Path, [string]$Value) {
    if ([IO.File]::Exists($Path) -and [string]::Equals([IO.File]::ReadAllText($Path), $Value, [StringComparison]::Ordinal)) { return }
    [void][IO.Directory]::CreateDirectory([IO.Path]::GetDirectoryName($Path))
    $tmp = $Path + '.new'
    [IO.File]::WriteAllText($tmp, $Value, $utf8)
    if ([IO.File]::Exists($Path)) {
        [IO.File]::Replace($tmp, $Path, [System.Management.Automation.Language.NullString]::Value)
    } else {
        [IO.File]::Move($tmp, $Path)
    }
}

function Get-BaseProject {
    $marker = '.lake/build/lib/lean/NSEABReduction.olean'
    if ($BaseProject) {
        $path = (Get-Item -LiteralPath $BaseProject).FullName
        if (-not [IO.File]::Exists((Join-Path $path $marker))) { throw 'BaseProject must contain the completed NSEABReduction object.' }
        return $path
    }
    $parent = Join-Path $Root 'nseab-4330'
    $found = @()
    if ([IO.Directory]::Exists($parent)) {
        $found = @(Get-ChildItem -LiteralPath $parent -Directory | Where-Object {
            [IO.File]::Exists((Join-Path $_.FullName $marker))
        })
    }
    if ($found.Count -eq 1) { return $found[0].FullName }
    $history = Join-Path $parent 'runs'
    if ($found.Count -gt 1 -and [IO.Directory]::Exists($history)) {
        $installed = @{}
        foreach ($cache in $found) { $installed[$cache.FullName] = $cache.FullName }
        # The v5 runner names run directories in chronological UTC order.
        foreach ($run in (Get-ChildItem -LiteralPath $history -Directory | Sort-Object Name -Descending)) {
            $file = Join-Path $run.FullName 'receipt.json'
            if (-not [IO.File]::Exists($file)) { continue }
            try {
                $receipt = [IO.File]::ReadAllText($file) | ConvertFrom-Json
                if ($receipt.runnerVersion -ne 5 -or $receipt.target -cne 'NSEABReduction' -or
                    $receipt.result -cne 'LOCAL_NSEAB_REDUCTION_BUILD_AND_AXIOMS_PASS' -or
                    -not [IO.Path]::IsPathRooted($receipt.projectPath)) { continue }
                $path = [IO.Path]::GetFullPath($receipt.projectPath).TrimEnd([IO.Path]::DirectorySeparatorChar,[IO.Path]::AltDirectorySeparatorChar)
                if ($installed.ContainsKey($path)) { return $installed[$path] }
            } catch { continue }
        }
    }
    throw "Found $($found.Count) matching caches and no v5 receipt selects one. Supply -BaseProject with the completed NSEAB v5 project directory."
}

function Get-CompilerBin {
    $candidates = @()
    foreach ($elanDir in @($env:ELAN_HOME, (Join-Path $env:USERPROFILE '.elan'))) {
        if ($elanDir) { $candidates += Join-Path $elanDir 'toolchains/leanprover--lean4---v4.33.0/bin' }
    }
    $onPath = Get-Command lean.exe -CommandType Application -ErrorAction SilentlyContinue | Select-Object -First 1
    if ($onPath) { $candidates += Split-Path $onPath.Source -Parent }
    foreach ($bin in $candidates) {
        if ([IO.File]::Exists((Join-Path $bin 'lean.exe')) -and
            [IO.File]::Exists((Join-Path $bin 'lake.exe')) -and
            [IO.File]::Exists((Join-Path $bin '../lib/lean/Init.olean'))) { return $bin }
    }
    throw 'The native Windows Lean 4.33.0 installation was not found. Set ELAN_HOME or put its toolchain bin directory on PATH.'
}

function Add-SourceTree([string]$PackageDir, [string]$Project) {
    $source = Join-Path $PackageDir 'src'
    $stage = Join-Path $Project 'src'
    $modules = @{}
    foreach ($file in (Get-ChildItem -LiteralPath $source -File -Recurse -Filter '*.lean')) {
        $rel = $file.FullName.Substring($source.Length + 1).Replace('\','/')
        if ($rel -cnotmatch '^(?:[A-Za-z_][A-Za-z0-9_]*/)*[A-Za-z_][A-Za-z0-9_]*\.lean$') { throw "Unsupported Lean module path: $rel" }
        $moduleName = $rel.Substring(0,$rel.Length-5).Replace('/','.')
        $modules[$moduleName] = $true
        Set-ChangedText (Join-Path $stage $rel) ([IO.File]::ReadAllText($file.FullName))
    }
    foreach ($name in $targets) {
        if (-not $modules.ContainsKey($name)) { throw "Missing packaged entry module $name." }
    }
    # Expire outputs for removed modules so old objects cannot satisfy a deleted import.
    foreach ($old in (Get-ChildItem -LiteralPath $stage -File -Recurse -Filter '*.lean')) {
        $rel = $old.FullName.Substring($stage.Length + 1).Replace('\','/')
        $stem = $rel.Substring(0,$rel.Length-5)
        if ($modules.ContainsKey($stem.Replace('/','.'))) { continue }
        [IO.File]::Delete($old.FullName)
        foreach ($suffix in @('.olean','.olean.private','.olean.server','.ilean','.ir','.trace')) {
            $part = Join-Path $Project ('.lake/build/lib/lean/' + $stem + $suffix)
            if ([IO.File]::Exists($part)) { [IO.File]::Delete($part) }
        }
    }
    return ($modules.Keys | Sort-Object)
}

function Get-LocalEntries([string]$Base) {
    $lock = [IO.File]::ReadAllText((Join-Path $Base 'lake-manifest.json')) | ConvertFrom-Json
    if ($lock.name -cne 'material' -or $lock.packagesDir -cne '.lake/packages') { throw 'Expected the completed NSEAB v5 material project and its dependency lock.' }
    $packageDir = Join-Path $Base $lock.packagesDir
    $git = (Get-Command git.exe -CommandType Application -ErrorAction Stop | Select-Object -First 1).Source
    foreach ($dep in $lock.packages) {
        if ($dep.type -cne 'git' -or $dep.name -cnotmatch '^[A-Za-z0-9_-]+$') { throw 'Unsupported dependency in the base project lock.' }
        $checkout = Join-Path $packageDir $dep.name
        if (-not [IO.Directory]::Exists($checkout)) { throw "Missing cached checkout for $($dep.name)." }
        $head = & $git -C $checkout rev-parse --verify HEAD
        if ($LASTEXITCODE -ne 0 -or ([string]$head).Trim() -cne $dep.rev) { throw "The installed $($dep.name) revision differs from the base lock." }
        if ($dep.subDir) { $checkout = Join-Path $checkout $dep.subDir }
        if (-not [IO.File]::Exists((Join-Path $checkout $dep.configFile))) { throw "Missing Lake configuration for $($dep.name)." }
        [ordered]@{ name = $dep.name; scope = $dep.scope; type = 'path'; dir = $checkout.Replace('\','/');
            configFile = $dep.configFile; manifestFile = $dep.manifestFile; inherited = $true }
    }
    [ordered]@{ name = 'material'; scope = ''; type = 'path'; dir = $Base.Replace('\','/');
        configFile = 'lakefile.toml'; manifestFile = 'lake-manifest.json'; inherited = $false }
}

function Invoke-ModuleBuild([string[]]$Names, [string]$Description) {
    $banner = "Modified NSE v2.25 | $Description"
    [Console]::WriteLine($banner)
    $writer.WriteLine($banner)
    $requested = @($Names | ForEach-Object { '+' + $_ })
    $placeholder = $false
    $showOnConsole = $true
    # Windows PowerShell wraps native stderr in ErrorRecords.
    $ErrorActionPreference = 'Continue'
    try {
        & $lakeExe --keep-toolchain --no-ansi --no-cache --quiet --log-level=warning build @requested 2>&1 | ForEach-Object {
            $line = Format-Message ([string]$_)
            $writer.WriteLine($line)
            # Keep old cached warnings in the log and show diagnostics from new jobs.
            if ($line -match '^\S+ \[\d+/\d+\]') {
                $showOnConsole = $line -notmatch '^\S+ \[\d+/\d+\] Replayed '
            } elseif ($line -match '^(?:error:|fatal:)') {
                $showOnConsole = $true
            }
            if ($showOnConsole -and $line -notmatch '^trace: \.>') {
                [Console]::WriteLine($line)
            }
            if ($line -match "(?i)declaration uses [^\w]*sorry\b") { $placeholder = $true }
        }
        $code = $LASTEXITCODE
    } finally { $ErrorActionPreference = 'Stop' }
    if ($code -ne 0) { throw "$Description failed (Lake exit code $code)." }
    if ($placeholder) { throw 'Lean reported a proof placeholder while compiling.' }
    foreach ($name in $Names) {
        $obj = [IO.FileInfo]::new((Join-Path $project ('.lake/build/lib/lean/' + $name.Replace('.','/') + '.olean')))
        if (-not $obj.Exists -or $obj.Length -eq 0) { throw "Missing compiled module $name after $Description." }
    }
}

$lease = $null
$writer = $null
$pushed = $false
$success = $false
try {
    $Root = [IO.Path]::GetFullPath($Root)
    $base = Get-BaseProject
    if ([IO.File]::ReadAllText((Join-Path $base 'lean-toolchain')).Trim() -cne $toolchain) { throw 'The base cache does not use Lean 4.33.0.' }
    $bin = Get-CompilerBin
    $project = Join-Path $Root 'modified-nse-4330-v2'
    [void][IO.Directory]::CreateDirectory($project)
    $lease = [IO.File]::Open((Join-Path $project 'build.lock'),'OpenOrCreate','ReadWrite','None')
    $log = Join-Path $project 'last-build.log'
    $writer = [IO.StreamWriter]::new($log,$false,$utf8)
    $writer.AutoFlush = $true
    $entries = @(Get-LocalEntries $base)
    $moduleNames = @(Add-SourceTree $PSScriptRoot $project)
    # Lake schedules imports by matching globs. Some namespaces have no root source file.
    $moduleGlobs = ($moduleNames | ForEach-Object { '"' + $_ + '"' }) -join ', '
    $baseToml = (ConvertTo-Json -InputObject ($base.Replace('\','/')) -Compress)
    $config = @"
name = "modified_nse_overlay"
version = "0.2.25"
defaultTargets = ["ModifiedNSEBundle"]
fixedToolchain = true
builtinLint = false

[[require]]
name = "material"
path = $baseToml

[[lean_lib]]
name = "ModifiedNSEBundle"
srcDir = "src"
roots = ["ModifiedNSE", "ModifiedNSEChecks"]
globs = [$moduleGlobs]
weakLeanArgs = ["-Dlinter.all=false", "-Dlinter.extra=false"]
"@
    $manifest = [ordered]@{version = '1.2.0'; name = 'modified_nse_overlay'; lakeDir = '.lake';
        packagesDir = '.lake/packages'; fixedToolchain = $true; packages = $entries}
    Set-ChangedText (Join-Path $project 'lakefile.toml') $config
    Set-ChangedText (Join-Path $project 'lake-manifest.json') ($manifest | ConvertTo-Json -Depth 12)
    Set-ChangedText (Join-Path $project 'lean-toolchain') ($toolchain + [Environment]::NewLine)
    foreach ($name in @('LEAN_PATH','LEAN_SRC_PATH','LEAN_GITHASH','LEAN','LAKE','LAKE_CONFIG','LAKE_OVERRIDE_LEAN','LAKE_PACKAGES_DIR','LEAN_SYSROOT')) {
        [Environment]::SetEnvironmentVariable($name,$null,'Process')
    }
    $env:ELAN_TOOLCHAIN = $toolchain
    $env:LEAN_NUM_THREADS = [string][Math]::Min($Processors,[Environment]::ProcessorCount)
    $env:PATH = $bin + [IO.Path]::PathSeparator + $env:PATH
    $env:NO_COLOR = '1'
    Push-Location -LiteralPath $project
    $pushed = $true
    $compiler = Join-Path $bin 'lean.exe'
    $version = (& $compiler --version | Out-String).Trim()
    if ($LASTEXITCODE -ne 0 -or $version -notmatch '\bversion 4\.33\.0, x86_64-w64-windows-gnu\b') { throw 'The installed compiler must be native x86-64 Windows Lean 4.33.0.' }
    $header = "Modified NSE v2.25 | Using the existing NSEAB project and $($entries.Count - 1) local dependency checkouts."
    [Console]::WriteLine($header)
    $writer.WriteLine($header)
    $lakeExe = Join-Path $bin 'lake.exe'
    Invoke-ModuleBuild -Names $prerequisites -Description 'Building CInfSmall and Emperor prerequisites'
    Invoke-ModuleBuild -Names $targets -Description 'Building ModifiedNSE and typed checks'
    $success = $true
    $message = 'Local build complete: ModifiedNSE and ModifiedNSEChecks.'
    $writer.WriteLine($message)
    [Console]::WriteLine($message)
} catch {
    $message = Format-Message $_.Exception.Message
    if ($writer) { $writer.WriteLine("error: $message") }
    [Console]::Error.WriteLine("error: $message")
} finally {
    if ($pushed) { Pop-Location }
    if ($writer) {
        $writer.Dispose()
        [Console]::WriteLine((Format-Message "Log: $log"))
    }
    if ($lease) { $lease.Dispose() }
}
if ($success) { exit 0 }
exit 1
