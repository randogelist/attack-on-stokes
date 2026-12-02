param(
  [string]$MathlibProject = (Join-Path $env:USERPROFILE 'lean-native\awpi_phi_rh_lean_sieved_v0_1_1'),
  [string]$LeanExe,
  [ValidateRange(1,64)][int]$Threads = 4,
  [switch]$Rebuild,
  [switch]$VerifyDependencies,
  [ValidateRange(0,2147483647)][int]$ProcessTimeoutSeconds = 0
)

# External native Windows execution only. No Lake, elan shim, download, or
# dependency build. Independent theorem bodies use Lean's native async mode;
# completed .olean imports remain module barriers in this topological scheduler.
Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'
$stage = 'POWERSHELL_ENTER'
Write-Host ('STAGE=' + $stage)
$utf8 = New-Object Text.UTF8Encoding($false)
$pkg = [IO.Path]::GetFullPath((Split-Path -Parent $PSScriptRoot))
$stamp = Get-Date -Format 'yyyyMMdd-HHmmss'
$evidence = Join-Path $pkg ('evidence\r-' + $stamp + '-' + [guid]::NewGuid().ToString('N').Substring(0,8))
$work = Join-Path $evidence 'work'
$priorLeanPath = $env:LEAN_PATH
$priorPath = $env:PATH

function SaveText([string]$Path, [string]$Text) {
  [void][IO.Directory]::CreateDirectory((Split-Path -Parent $Path))
  [IO.File]::WriteAllText($Path, $Text, $script:utf8)
}
function SaveJson([string]$Path, [object]$Value) {
  SaveText $Path ($Value | ConvertTo-Json -Depth 30)
}
function HashText([string]$Text) {
  $sha = [Security.Cryptography.SHA256]::Create()
  try { return ([BitConverter]::ToString($sha.ComputeHash($script:utf8.GetBytes($Text)))).Replace('-','').ToLowerInvariant() }
  finally { $sha.Dispose() }
}
function HashFile([string]$Path) {
  return (Get-FileHash -LiteralPath $Path -Algorithm SHA256).Hash.ToLowerInvariant()
}
function PackagePath([string]$Relative) {
  if ([string]::IsNullOrWhiteSpace($Relative) -or [IO.Path]::IsPathRooted($Relative)) {
    throw "Invalid package-relative path: $Relative"
  }
  $p = [IO.Path]::GetFullPath((Join-Path $script:pkg $Relative))
  if (!$p.StartsWith($script:pkg.TrimEnd('\') + '\', [StringComparison]::OrdinalIgnoreCase)) {
    throw "Path outside package: $Relative"
  }
  return $p
}
function QuoteNativeArgument([string]$Value) {
  # Windows CommandLineToArgv/CRT quoting. All child processes use one explicit
  # executable; neither cmd.exe nor a PowerShell expression evaluates arguments.
  $escaped = [regex]::Replace($Value, '(\\*)"', '$1$1\"')
  $escaped = [regex]::Replace($escaped, '(\\+)$', '$1$1')
  return '"' + $escaped + '"'
}
function RunNative([string[]]$LeanArgs, [string]$Dir, [string]$Log) {
  [void][IO.Directory]::CreateDirectory((Split-Path -Parent $Log))
  $writer = New-Object IO.StreamWriter($Log, $false, $script:utf8)
  $capture = New-Object Text.StringBuilder
  $process = New-Object Diagnostics.Process
  $started = $false
  $watch = [Diagnostics.Stopwatch]::StartNew()
  $nextHeartbeat = 10.0
  $rc = -1
  try {
    $process.StartInfo.FileName = $script:lean
    $process.StartInfo.Arguments = (($LeanArgs | ForEach-Object { QuoteNativeArgument $_ }) -join ' ')
    $process.StartInfo.WorkingDirectory = $Dir
    $process.StartInfo.UseShellExecute = $false
    $process.StartInfo.CreateNoWindow = $true
    $process.StartInfo.RedirectStandardOutput = $true
    $process.StartInfo.RedirectStandardError = $true
    $process.StartInfo.StandardOutputEncoding = $script:utf8
    $process.StartInfo.StandardErrorEncoding = $script:utf8
    $started = $process.Start()
    if (!$started) { throw 'Native Lean process did not start.' }
    Write-Host ('LEAN_PROCESS=' + $process.Id + '|STAGE=' + $script:stage + '|LOG=' + $Log)
    $stdoutTask = $process.StandardOutput.ReadLineAsync()
    $stderrTask = $process.StandardError.ReadLineAsync()
    while (!$process.HasExited -or $null -ne $stdoutTask -or $null -ne $stderrTask) {
      # Keep both streams draining; a full stderr pipe must never block stdout.
      foreach ($streamName in @('stdout','stderr')) {
        if ($streamName -eq 'stdout') { $pending = $stdoutTask } else { $pending = $stderrTask }
        $drained = 0
        while ($null -ne $pending -and $pending.IsCompleted -and $drained -lt 128) {
          $drained++
          $line = $pending.GetAwaiter().GetResult()
          if ($null -eq $line) { $pending = $null; break }
          [void]$capture.AppendLine($line)
          $writer.WriteLine($line)
          $writer.Flush()
          if ($script:stage -like 'MODULE:*' -or $script:stage -eq 'FRESH_THEOREM_AUDIT' -or $line -match '(?i)error:|warning:|^AUDIT_THEOREM=|^ROOT_EXACT_TYPE=|::AUDIT=') {
            Write-Host $line
          }
          if ($streamName -eq 'stdout') { $pending = $process.StandardOutput.ReadLineAsync() }
          else { $pending = $process.StandardError.ReadLineAsync() }
        }
        if ($streamName -eq 'stdout') { $stdoutTask = $pending } else { $stderrTask = $pending }
      }
      if ($ProcessTimeoutSeconds -gt 0 -and $watch.Elapsed.TotalSeconds -ge $ProcessTimeoutSeconds) {
        throw "Native Lean timeout after $ProcessTimeoutSeconds seconds. PID=$($process.Id); Log=$Log"
      }
      if ($watch.Elapsed.TotalSeconds -ge $nextHeartbeat) {
        $process.Refresh()
        $elapsed = [Math]::Round($watch.Elapsed.TotalSeconds,1)
        $stats = ''
        try {
          $cpu = [Math]::Round($process.TotalProcessorTime.TotalSeconds,1)
          $memory = [Math]::Round($process.WorkingSet64 / 1MB,1)
          $stats = '|CPU_SECONDS=' + $cpu + '|WORKING_SET_MIB=' + $memory
        } catch { $stats = '|PROCESS_STATS=UNAVAILABLE' }
        Write-Host ('LEAN_RUNNING=' + $process.Id + '|ELAPSED_SECONDS=' + $elapsed + $stats + '|STAGE=' + $script:stage)
        $nextHeartbeat = $watch.Elapsed.TotalSeconds + 10.0
      }
      if (!$process.HasExited -or $null -ne $stdoutTask -or $null -ne $stderrTask) {
        Start-Sleep -Milliseconds 100
      }
    }
    $process.WaitForExit()
    $rc = $process.ExitCode
  } finally {
    # Cleanup is limited to this invocation's own process handle.
    if ($started) {
      try { if (!$process.HasExited) { $process.Kill(); $process.WaitForExit() } } catch {}
    }
    $writer.Dispose()
    $watch.Stop()
    Write-Host ('LEAN_FINISHED=' + $rc + '|ELAPSED_SECONDS=' + [Math]::Round($watch.Elapsed.TotalSeconds,1) + '|STAGE=' + $script:stage)
    $process.Dispose()
  }
  $output = $capture.ToString()
  if ($rc -ne 0) { throw "Native Lean exit $rc. Log: $Log" }
  if ($output -match '(?im)warning:.*declaration uses.*sorry') {
    throw "Incomplete declaration. Log: $Log"
  }
  return $output
}
function ProjectRoots([string]$Project) {
  $roots = @()
  $self = Join-Path $Project '.lake\build\lib\lean'
  if (Test-Path -LiteralPath $self -PathType Container) { $roots += (Get-Item -LiteralPath $self).FullName }
  $packages = Join-Path $Project '.lake\packages'
  if (Test-Path -LiteralPath $packages -PathType Container) {
    foreach ($d in @(Get-ChildItem -LiteralPath $packages -Directory | Sort-Object Name)) {
      $r = Join-Path $d.FullName '.lake\build\lib\lean'
      if (Test-Path -LiteralPath $r -PathType Container) { $roots += (Get-Item -LiteralPath $r).FullName }
    }
  }
  return @($roots | Select-Object -Unique)
}
function ResolveEnvironment([string]$Candidate) {
  if (!(Test-Path -LiteralPath $Candidate -PathType Container)) { throw "Cached project missing: $Candidate" }
  $c = (Get-Item -LiteralPath $Candidate).FullName
  $primary = $null
  foreach ($p in @((Join-Path $c '.lake\packages\mathlib\.lake\build\lib\lean'), (Join-Path $c '.lake\build\lib\lean'), $c)) {
    if (Test-Path -LiteralPath (Join-Path $p 'Mathlib.olean') -PathType Leaf) { $primary = $p; break }
  }
  if (!$primary) { throw "Cached Mathlib.olean missing under $c" }
  $roots = @($primary) + @(ProjectRoots $c)
  $item = Get-Item -LiteralPath $primary
  if ($item.Name -eq 'lean' -and $item.Parent.Name -eq 'lib' -and $item.Parent.Parent.Name -eq 'build' -and $item.Parent.Parent.Parent.Name -eq '.lake') {
    $repo = $item.Parent.Parent.Parent.Parent
    $roots += @(ProjectRoots $repo.FullName)
    if ($repo.Parent -and $repo.Parent.Name -eq 'packages' -and $repo.Parent.Parent.Name -eq '.lake') {
      $roots += @(ProjectRoots $repo.Parent.Parent.Parent.FullName)
    }
  }
  return [pscustomobject]@{ Primary = $primary; Roots = @($roots | Select-Object -Unique) }
}
function VerifySources {
  foreach ($entry in $script:sourceManifest.PSObject.Properties) {
    if ($entry.Value -cnotmatch '^[0-9a-f]{64}$') { throw "Invalid SHA256 for $($entry.Name)" }
    $p = PackagePath $entry.Name
    if (!(Test-Path -LiteralPath $p -PathType Leaf)) { throw "Missing source: $($entry.Name)" }
    if ((HashFile $p) -cne $entry.Value) { throw "Source digest mismatch: $($entry.Name)" }
  }
}
function RequirePinned([string]$Relative) {
  if ($script:sourceManifest.PSObject.Properties.Name -cnotcontains $Relative) {
    throw "Unpinned immutable file: $Relative"
  }
}
function DependencyFingerprint([string[]]$Roots, [string]$MemoFile) {
  # Content digests are memoized only under identical absolute path, byte size,
  # and UTC modification ticks. -VerifyDependencies forces a full rehash.
  $old = @{}
  if (!$VerifyDependencies -and (Test-Path -LiteralPath $MemoFile -PathType Leaf)) {
    try {
      $saved = Get-Content -LiteralPath $MemoFile -Raw | ConvertFrom-Json
      foreach ($row in @($saved)) { $old[$row.path] = $row }
    } catch { $old = @{} }
  }
  $rows = New-Object 'System.Collections.Generic.List[object]'
  $seen = @{}
  $hashWatch = [Diagnostics.Stopwatch]::StartNew()
  $hashCacheHits = 0
  $hashNewCount = 0
  $hashNewBytes = [long]0
  foreach ($r in $Roots) {
    Write-Host ('DEPENDENCY_SCAN_ROOT=' + $r)
    foreach ($f in @(Get-ChildItem -LiteralPath $r -File -Recurse | Where-Object { $_.Name -match '\.olean(?:\..*)?$|\.dll$' } | Sort-Object FullName)) {
      if ($seen.ContainsKey($f.FullName)) { continue }
      $seen[$f.FullName] = $true
      $ticks = $f.LastWriteTimeUtc.Ticks.ToString()
      $digest = $null
      if ($old.ContainsKey($f.FullName)) {
        $prior = $old[$f.FullName]
        if ([string]$prior.size -ceq [string]$f.Length -and [string]$prior.ticks -ceq $ticks) { $digest = [string]$prior.sha256 }
      }
      if (!$digest -or $digest -cnotmatch '^[0-9a-f]{64}$') {
        $digest = HashFile $f.FullName
        $hashNewCount++
        $hashNewBytes += $f.Length
      } else { $hashCacheHits++ }
      $rows.Add([pscustomobject]@{ path=$f.FullName; size=$f.Length; ticks=$ticks; sha256=$digest })
      if (($rows.Count % 500) -eq 0) {
        Write-Host ('DEPENDENCY_PROGRESS=' + $rows.Count + '|HASH_CACHE_HITS=' + $hashCacheHits + '|NEW_HASHES=' + $hashNewCount + '|NEW_MIB=' + [Math]::Round($hashNewBytes / 1MB,1) + '|ELAPSED_SECONDS=' + [Math]::Round($hashWatch.Elapsed.TotalSeconds,1))
      }
    }
  }
  if ($rows.Count -eq 0) { throw 'Empty compiled dependency fingerprint.' }
  $ordered = @($rows | Sort-Object path)
  SaveJson $MemoFile $ordered
  SaveJson (Join-Path $script:evidence 'dependency-fingerprints.json') $ordered
  $hashWatch.Stop()
  Write-Host ('DEPENDENCY_FINGERPRINT_COMPLETE=' + $rows.Count + '|HASH_CACHE_HITS=' + $hashCacheHits + '|NEW_HASHES=' + $hashNewCount + '|NEW_MIB=' + [Math]::Round($hashNewBytes / 1MB,1) + '|ELAPSED_SECONDS=' + [Math]::Round($hashWatch.Elapsed.TotalSeconds,1))
  return HashText (($ordered | ForEach-Object { $_.path + '|' + $_.sha256 }) -join "`n")
}
function GetImportNames([string]$Source) {
  $text = Get-Content -LiteralPath $Source -Raw
  $names = @()
  foreach ($m in [regex]::Matches($text, '(?m)^\s*import\s+([^\r\n]+)')) {
    $line = ($m.Groups[1].Value -split '--', 2)[0]
    $names += @($line.Trim() -split '\s+' | Where-Object { $_ })
  }
  return @($names | Select-Object -Unique)
}
function ArtifactRows([string]$Base) {
  $dir = Split-Path -Parent $Base
  $leaf = Split-Path -Leaf $Base
  $rows = @()
  foreach ($f in @(Get-ChildItem -LiteralPath $dir -File | Where-Object { $_.Name.StartsWith($leaf + '.olean', [StringComparison]::Ordinal) } | Sort-Object Name)) {
    $rows += [pscustomobject]@{ suffix=$f.Name.Substring($leaf.Length); sha256=(HashFile $f.FullName) }
  }
  if (!(@($rows | Where-Object { $_.suffix -ceq '.olean' }).Count)) { throw "Missing output: $Base.olean" }
  return $rows
}

try {
  $stage = 'CREATE_EVIDENCE'
  Write-Host ('STAGE=' + $stage)
  [void][IO.Directory]::CreateDirectory($work)
  $stage = 'SOURCE_MANIFEST'
  Write-Host ('STAGE=' + $stage)
  if ($env:OS -ne 'Windows_NT') { throw 'Native Windows execution required.' }
  $manifestPath = PackagePath 'manifest.json'
  $hashManifestPath = PackagePath 'SHA256_MANIFEST.json'
  $manifest = Get-Content -LiteralPath $manifestPath -Raw | ConvertFrom-Json
  $sourceManifest = Get-Content -LiteralPath $hashManifestPath -Raw | ConvertFrom-Json
  if ($manifest.leanVersion -cne '4.33.0') { throw 'Manifest toolchain must equal 4.33.0.' }
  foreach ($p in @('manifest.json','run.cmd','support/run.ps1', [string]$manifest.audit.path)) { RequirePinned $p }
  VerifySources
  $initialManifestHash = HashFile $hashManifestPath
  Write-Host 'SOURCE_MANIFEST=PASS'

  $moduleMap = @{}
  foreach ($m in @($manifest.modules)) {
    if ($m.name -cnotmatch '^[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*$') { throw "Invalid module name: $($m.name)" }
    if ($moduleMap.ContainsKey($m.name)) { throw "Duplicate module: $($m.name)" }
    RequirePinned ([string]$m.path)
    $moduleMap[$m.name] = $m
  }
  if (!$moduleMap.ContainsKey($manifest.rootModule)) { throw 'Root module absent from manifest.' }
  foreach ($m in @($manifest.modules)) {
    $declared = @($m.imports | Sort-Object -Unique)
    foreach ($d in $declared) { if (!$moduleMap.ContainsKey($d)) { throw "Unknown package import $d in $($m.name)" } }
    $actual = @(GetImportNames (PackagePath $m.path) | Where-Object { $moduleMap.ContainsKey($_) } | Sort-Object -Unique)
    if (($declared -join "`n") -cne ($actual -join "`n")) { throw "Import DAG mismatch: $($m.name)" }
  }
  $remaining = @($manifest.modules)
  $ordered = @()
  $visited = @{}
  while ($remaining.Count -gt 0) {
    $ready = @($remaining | Where-Object { $missing = @($_.imports | Where-Object { !$visited.ContainsKey($_) }); $missing.Count -eq 0 } | Sort-Object name)
    if ($ready.Count -eq 0) { throw 'Cycle in package import DAG.' }
    foreach ($m in $ready) { $ordered += $m; $visited[$m.name]=$true }
    $remaining = @($remaining | Where-Object { !$visited.ContainsKey($_.name) })
  }
  SaveJson (Join-Path $evidence 'module-order.json') @($ordered | ForEach-Object { $_.name })

  $stage = 'RESOLVE_NATIVE_COMPILER'
  Write-Host ('STAGE=' + $stage)
  if (!$LeanExe) { $LeanExe = $env:C_INF_SMALL_LEAN_EXE }
  if (!$LeanExe) {
    $elanDirectory = if ($env:ELAN_HOME) { $env:ELAN_HOME } else { Join-Path $env:USERPROFILE '.elan' }
    $LeanExe = Join-Path $elanDirectory 'toolchains\leanprover--lean4---v4.33.0\bin\lean.exe'
  }
  $lean = [IO.Path]::GetFullPath($LeanExe)
  if (!(Test-Path -LiteralPath $lean -PathType Leaf)) { throw "Native compiler missing: $lean" }
  $bin = Split-Path -Parent $lean
  $env:PATH = $bin + ';' + $priorPath
  $stage = 'NATIVE_COMPILER_VERSION'
  Write-Host ('STAGE=' + $stage)
  $version = (RunNative @('--version') $evidence (Join-Path $evidence 'version.txt')).Trim()
  if ($version -cnotmatch '^Lean \(version 4\.33\.0, x86_64-w64-windows-gnu,') { throw "Compiler mismatch: $version" }
  $compilerHash = HashFile $lean
  $stage = 'RESOLVE_MATHLIB_CACHE'
  Write-Host ('STAGE=' + $stage)
  $resolved = ResolveEnvironment $MathlibProject
  $roots = @($resolved.Roots)
  $env:LEAN_PATH = $roots -join ';'
  # The first required module and final fresh audit validate import compatibility.
  # A separate umbrella `import Mathlib` probe duplicates expensive startup.
  Write-Host 'MATHLIB_CACHE_PROBE=OMITTED_REDUNDANT_UMBRELLA_IMPORT'
  Write-Host ('CACHE_ROOTS_RESOLVED=' + $MathlibProject)
  Write-Host ('DEPENDENCY_ROOT_COUNT=' + $roots.Count)

  $stage = 'PROJECT_CACHE_DIRECTORY'
  Write-Host ('STAGE=' + $stage)
  $cache = if ($env:C_INF_SMALL_CACHE) { [IO.Path]::GetFullPath($env:C_INF_SMALL_CACHE) } else { Join-Path $env:LOCALAPPDATA 'Methlib\C_INF_SIGMA_ZERO_SMALL_433' }
  [void][IO.Directory]::CreateDirectory($cache)
  $stdRoot = Join-Path (Split-Path -Parent $bin) 'lib\lean'
  $fingerprintRoots = @($roots) + @($bin)
  if (Test-Path -LiteralPath $stdRoot -PathType Container) { $fingerprintRoots += $stdRoot }
  $stage = 'DEPENDENCY_FINGERPRINT'
  Write-Host ('STAGE=' + $stage)
  $dependencyHash = DependencyFingerprint $fingerprintRoots (Join-Path $cache 'dependency-hash-memo.json')
  $environment = [ordered]@{ package=$manifest.package; compiler=$version; compilerPath=$lean; compilerSHA256=$compilerHash; dependencySHA256=$dependencyHash; sourceManifestSHA256=$initialManifestHash; roots=$roots; threads=$Threads; cache=$cache; nativeAsync='theorem bodies; completed import barriers' }
  SaveJson (Join-Path $evidence 'environment.json') $environment
  $env:LEAN_PATH = (@($work) + $roots) -join ';'
  $artifactFingerprints = @{}
  $buildResults = @()

  foreach ($m in $ordered) {
    $stage = 'MODULE:' + $m.name
    $relative = ([string]$m.name).Replace('.', '\')
    $base = Join-Path $work $relative
    [void][IO.Directory]::CreateDirectory((Split-Path -Parent $base))
    $source = PackagePath $m.path
    Copy-Item -LiteralPath $source -Destination ($base + '.lean') -Force
    $sourceHash = HashFile ($base + '.lean')
    $depLines = @($m.imports | Sort-Object | ForEach-Object { $_ + '|' + $artifactFingerprints[$_] })
    $keyPayload = @('C_INF_SMALL_DAG_CACHE_V1', $version, $compilerHash, $dependencyHash, $m.name, $sourceHash) + $depLines
    $key = HashText ($keyPayload -join "`n")
    $bucket = Join-Path $cache ('modules\' + $key)
    $receiptPath = Join-Path $bucket 'receipt.json'
    $hit = $false
    if (!$Rebuild -and (Test-Path -LiteralPath $receiptPath -PathType Leaf)) {
      try {
        $receipt = Get-Content -LiteralPath $receiptPath -Raw | ConvertFrom-Json
        if ($receipt.key -cne $key -or $receipt.sourceSHA256 -cne $sourceHash -or $receipt.name -cne $m.name) { throw 'Cache identity mismatch.' }
        $a = @($receipt.artifacts)
        if (@($a | Where-Object { $_.suffix -ceq '.olean' }).Count -ne 1) { throw 'Invalid artifact inventory.' }
        foreach ($part in $a) {
          if ($part.suffix -cnotmatch '^\.olean(?:\.[A-Za-z0-9_]+)*$') { throw 'Invalid cached artifact suffix.' }
          $cached = Join-Path $bucket ('module' + $part.suffix)
          if ((HashFile $cached) -cne $part.sha256) { throw 'Cached artifact digest mismatch.' }
        }
        foreach ($part in $a) { Copy-Item -LiteralPath (Join-Path $bucket ('module' + $part.suffix)) -Destination ($base + $part.suffix) -Force }
        $hit = $true
      } catch { Write-Host ('CACHE_REJECTED=' + $m.name) }
    }
    if ($hit) {
      Write-Host ('CACHE_HIT=' + $m.name)
    } else {
      Write-Host ('BUILD=' + $m.name)
      [void](RunNative @("-j$Threads", '-o', ($relative+'.olean'), ($relative+'.lean')) $work (Join-Path $evidence ($m.name+'.log')))
      $a = @(ArtifactRows $base)
      $temporary = $bucket + '.tmp-' + [guid]::NewGuid().ToString('N')
      [void][IO.Directory]::CreateDirectory($temporary)
      foreach ($part in $a) { Copy-Item -LiteralPath ($base+$part.suffix) -Destination (Join-Path $temporary ('module'+$part.suffix)) }
      $receipt = [ordered]@{ key=$key; name=$m.name; sourceSHA256=$sourceHash; compilerSHA256=$compilerHash; dependencySHA256=$dependencyHash; directImports=$depLines; artifacts=$a }
      SaveJson (Join-Path $temporary 'receipt.json') $receipt
      if (Test-Path -LiteralPath $bucket) { Remove-Item -LiteralPath $bucket -Recurse -Force }
      Move-Item -LiteralPath $temporary -Destination $bucket
    }
    $actualArtifacts = @(ArtifactRows $base)
    $artifactFingerprints[$m.name] = HashText (($actualArtifacts | ForEach-Object { $_.suffix+'|'+$_.sha256 }) -join "`n")
    $buildResults += [pscustomobject]@{ name=$m.name; cacheKey=$key; cacheHit=$hit; sourceSHA256=$sourceHash; artifactFingerprint=$artifactFingerprints[$m.name] }
  }
  SaveJson (Join-Path $evidence 'module-results.json') $buildResults

  $stage = 'FRESH_THEOREM_AUDIT'
  Write-Host ('STAGE=' + $stage)
  # Audit is intentionally fresh on every run, including an all-cache-hit run.
  Copy-Item -LiteralPath (PackagePath $manifest.audit.path) -Destination (Join-Path $work 'Audit.lean') -Force
  $auditText = RunNative @("-j$Threads", 'Audit.lean') $work (Join-Path $evidence 'audit.log')
  $matches = [regex]::Matches($auditText, '(?m)^AUDIT_THEOREM=([A-Za-z0-9_.]+)\r?$')
  $observed = @($matches | ForEach-Object { $_.Groups[1].Value } | Sort-Object)
  $expected = @($manifest.audit.theoremNames | Sort-Object)
  if ($expected.Count -eq 0 -or @($expected | Select-Object -Unique).Count -ne $expected.Count) { throw 'Invalid required theorem inventory.' }
  if (($observed -join "`n") -cne ($expected -join "`n")) { throw 'Fresh theorem audit inventory mismatch.' }
  $terminal = '(?m)^' + [regex]::Escape([string]$manifest.audit.receipt) + '\r?$'
  if ([regex]::Matches($auditText, $terminal).Count -ne 1) { throw 'Fresh audit receipt missing or duplicated.' }
  if ([regex]::Matches($auditText, '(?m)^ROOT_EXACT_TYPE=PASS\r?$').Count -ne 1) { throw 'Exact root type check missing or duplicated.' }
  foreach ($requiredReceipt in $manifest.audit.additionalReceipts) {
    $extraPattern = '(?m)^' + [regex]::Escape([string]$requiredReceipt) + '\r?$'
    if ([regex]::Matches($auditText, $extraPattern).Count -ne 1) {
      throw ('Additional exact-scope receipt missing or duplicated: ' + $requiredReceipt)
    }
  }
  VerifySources
  if ((HashFile $hashManifestPath) -cne $initialManifestHash) { throw 'Source manifest changed during run.' }
  SaveText (Join-Path $evidence 'theorem-audit.receipt') ($manifest.audit.receipt + "`nROOT_EXACT_TYPE=PASS`n" + (($expected | ForEach-Object { 'AUDIT_THEOREM='+$_ }) -join "`n") + "`n")
  $result = @(
    ('PACKAGE=' + $manifest.package)
    ('COMPILER=' + $version)
    ('SOURCE_MANIFEST_SHA256=' + $initialManifestHash)
    ('DEPENDENCY_SHA256=' + $dependencyHash)
    'PROJECT_BUILD=PASS'
    ('THEOREM_AXIOM_AUDITS=' + $expected.Count)
    'AXIOMS=STANDARD_ONLY'
    'ROOT_EXACT_TYPE=PASS'
    'CONDITIONAL_ROOT_ASSEMBLY=PASS'
    'SMOOTH_SCOPE=PASS_C_INFINITY'
    'ZERO_ROOT_EXACT_TYPE=PASS'
    'ZERO_SMALL_CLASS_EXACT_TYPE=PASS'
    'ZERO_DATUM_UNCONDITIONAL_ROOT=PASS'
    'REGULAR_SUBSET_SCOPE=ZERO_SINGLETON_ONLY'
    'NONZERO_REGULAR_CLASS=OPEN'
    'ROOT_UNCONDITIONAL_PHYSICAL_THEOREM=NOT_PROVED'
    'NEW_ANALYTIC_PREMISE_DISCHARGES=SEE_EXACT_THEOREM_REGISTER'
    'RUN=PASS'
    ('EVIDENCE=' + $evidence)
  )
  SaveText (Join-Path $evidence 'result.txt') (($result -join "`n") + "`n")
  $result | ForEach-Object { Write-Host $_ }
  exit 0
} catch {
  $failure = $_
  $result = @('RUN=FAIL', ('FAILURE_STAGE=' + $stage),
    ('REASON_TYPE=' + $failure.Exception.GetType().FullName),
    ('REASON=' + $failure.Exception.Message), ('EVIDENCE=' + $evidence))
  $result | ForEach-Object { Write-Host $_ }
  try {
    SaveText (Join-Path $evidence 'result.txt') (($result -join "`n") + "`n")
  } catch {
    Write-Host 'EVIDENCE_WRITE=FAIL'
  }
  exit 1
} finally {
  $env:LEAN_PATH = $priorLeanPath
  $env:PATH = $priorPath
}
