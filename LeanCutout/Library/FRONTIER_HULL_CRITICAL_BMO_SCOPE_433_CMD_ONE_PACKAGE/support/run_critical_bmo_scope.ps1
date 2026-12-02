param(
  [string]$MathlibProject,
  [switch]$FullRehash,
  [switch]$Rebuild
)

$ErrorActionPreference='Stop'
$pkg=Split-Path -Parent $PSScriptRoot
$utf8=New-Object Text.UTF8Encoding($false)
$baseRunner=Join-Path $PSScriptRoot 'run.ps1'
$extensionSource=Join-Path $pkg 'FRONTIER_HULL_NSE_B_EXTENSION.lean'
$certificateSource=Join-Path $pkg 'FRONTIER_HULL_NSE_B_CERTIFICATE.lean'
$decaySource=Join-Path $pkg 'FRONTIER_HULL_NSE_B_DECAY_REALIZATION.lean'
$l3Source=Join-Path $pkg 'FRONTIER_HULL_NSE_B_L3_LIMIT_REALIZATION.lean'
$l2Source=Join-Path $pkg 'FRONTIER_HULL_NSE_B_L2_MAJORANT_REALIZATION.lean'
$linfSource=Join-Path $pkg 'FRONTIER_HULL_NSE_B_LINF_L2_REALIZATION.lean'
$smoothSource=Join-Path $pkg 'FRONTIER_HULL_NSE_B_SMOOTH_REALIZATION.lean'
$energySource=Join-Path $pkg 'FRONTIER_HULL_NSE_B_ENERGY_DECAY_REALIZATION.lean'
$compactSource=Join-Path $pkg 'FRONTIER_HULL_NSE_B_COMPACT_INTEGRABILITY_REALIZATION.lean'
$eventualSource=Join-Path $pkg 'FRONTIER_HULL_NSE_B_EVENTUAL_CELL_BOUND_REALIZATION.lean'
$weightedSource=Join-Path $pkg 'FRONTIER_HULL_NSE_B_WEIGHTED_ENERGY_MONOTONE_REALIZATION.lean'
$derivativeSource=Join-Path $pkg 'FRONTIER_HULL_NSE_B_WEIGHTED_ENERGY_DERIVATIVE_REALIZATION.lean'
$energyPoincareSource=Join-Path $pkg 'FRONTIER_HULL_NSE_B_ENERGY_POINCARE_REALIZATION.lean'
$criticalBmoScopeSource=Join-Path $pkg 'FRONTIER_HULL_CRITICAL_BMO_SCOPE.lean'
$ev=Join-Path $pkg ('evidence\critical-bmo-scope-r-'+[guid]::NewGuid().ToString('N'))
[void][IO.Directory]::CreateDirectory($ev)

function Save([string]$path,$lines){[IO.File]::WriteAllLines($path,[string[]]@($lines),$utf8)}
function HashFile([string]$path){(Get-FileHash -LiteralPath $path -Algorithm SHA256).Hash.ToLowerInvariant()}
function Current-PowerShellEngine {
  $proc=Get-Process -Id $PID -ErrorAction SilentlyContinue
  if($proc -and $proc.Path -and (Test-Path -LiteralPath $proc.Path -PathType Leaf)){return $proc.Path}
  $p=if($PSVersionTable.PSEdition -eq 'Core'){Join-Path $PSHOME 'pwsh.exe'}else{Join-Path $PSHOME 'powershell.exe'}
  if(Test-Path -LiteralPath $p -PathType Leaf){return $p}
  throw 'Unable to identify current PowerShell executable.'
}
function RunNative {
  param(
    [Parameter(Mandatory=$true)][string[]]$CliArgs,
    [Parameter(Mandatory=$true)][string]$WorkingDirectory,
    [Parameter(Mandatory=$true)][string]$LogPath
  )
  if(Test-Path -LiteralPath $LogPath){Remove-Item -LiteralPath $LogPath -Force}
  Push-Location -LiteralPath $WorkingDirectory
  try {
    $ErrorActionPreference='Continue'
    & $script:lean @CliArgs 2>&1 | Tee-Object -FilePath $LogPath | ForEach-Object { Write-Host $_.ToString() }
    $rc=$LASTEXITCODE
  } finally { Pop-Location }
  if($rc -ne 0){throw "Lean exit $rc. Log: $LogPath"}
  $raw=if(Test-Path -LiteralPath $LogPath){[IO.File]::ReadAllText($LogPath,$utf8)}else{''}
  if($raw -match "(?im)warning:.*declaration uses 'sorry'"){throw "Incomplete proof. Log: $LogPath"}
}
function AuditReports([string]$log,[string[]]$names){
  $raw=[IO.File]::ReadAllText($log,$utf8);$reported=@{};$allowed=@('propext','Classical.choice','Quot.sound')
  $space='[ \t\r\n]*';$token='[A-Za-z][A-Za-z0-9_.]*'
  $list="\A'(?<name>[A-Za-z0-9_.]+)' depends on axioms:${space}\[(?<items>${space}${token}(?:${space},${space}${token})*${space})\]\z"
  $none="\A'(?<name>[A-Za-z0-9_.]+)' does not depend on any axioms\z"
  foreach($chunk in [regex]::Split($raw,"(?m)(?=^[ \t]*')")){
    $report=$chunk.Trim();if($report.Length -eq 0){continue}
    if($report -cmatch $list){$name=$Matches['name'];foreach($ax in ($Matches['items'] -split ',')){if($allowed -cnotcontains $ax.Trim()){throw "Unapproved axiom $ax in $name"}}}
    elseif($report -cmatch $none){$name=$Matches['name']}
    else{throw "Malformed audit report: $report"}
    if($names -cnotcontains $name -or $reported.ContainsKey($name)){throw "Unexpected or duplicate audit: $name"}
    $reported[$name]=$true
  }
  foreach($name in $names){if(!$reported.ContainsKey($name)){throw "Missing axiom report: $name"}}
}
function FindValidBaseEvidence {
  $root=Join-Path $pkg 'evidence'
  if(!(Test-Path -LiteralPath $root -PathType Container)){return $null}
  foreach($dir in @(Get-ChildItem -LiteralPath $root -Directory -Filter 'r-*' | Sort-Object LastWriteTime -Descending)){
    $result=Join-Path $dir.FullName 'result.txt';$inputs=Join-Path $dir.FullName 'inputs.txt';$module=Join-Path $dir.FullName 'modules\FEF_B_POSITIVE_TIME.olean'
    if(!(Test-Path -LiteralPath $result -PathType Leaf) -or !(Test-Path -LiteralPath $inputs -PathType Leaf) -or !(Test-Path -LiteralPath $module -PathType Leaf)){continue}
    $lines=@(Get-Content -LiteralPath $result -Encoding UTF8)
    if(($lines -contains 'RUN=PASS') -and ($lines -contains 'AXIOMS=STANDARD_ONLY') -and ($lines -contains 'PACKAGE=FEF_B_POSITIVE_TIME_433')){return $dir.FullName}
  }
  return $null
}
function Sha256Text([string]$text){
  $sha=[Security.Cryptography.SHA256]::Create()
  try{return [BitConverter]::ToString($sha.ComputeHash($utf8.GetBytes($text))).Replace('-','').ToLowerInvariant()}
  finally{$sha.Dispose()}
}
function BuildCachedModule {
  param(
    [Parameter(Mandatory=$true)][string]$Module,
    [Parameter(Mandatory=$true)][string]$SourcePath,
    [Parameter(Mandatory=$true)][string]$CacheRoot,
    [Parameter(Mandatory=$true)][string]$KeySalt,
    [Parameter(Mandatory=$true)][string]$Work,
    [Parameter(Mandatory=$true)][string]$LogName
  )
  $local=Join-Path $Work ($Module+'.lean')
  $olean=Join-Path $Work ($Module+'.olean')
  Copy-Item -LiteralPath $SourcePath -Destination $local -Force
  [void][IO.Directory]::CreateDirectory($CacheRoot)
  $key=Sha256Text ((HashFile $SourcePath)+"`n"+$KeySalt)
  $cacheDir=Join-Path $CacheRoot $key.Substring(0,32)
  $cached=Join-Path $cacheDir ($Module+'.olean')
  if(!$Rebuild -and (Test-Path -LiteralPath $cached -PathType Leaf) -and (Get-Item -LiteralPath $cached).Length -gt 0){
    Copy-Item -LiteralPath $cached -Destination $olean -Force
    Write-Host "CACHE_HIT=$Module"
  } else {
    Write-Host "BUILD=$Module"
    RunNative -CliArgs @('-j4','-o',($Module+'.olean'),($Module+'.lean')) -WorkingDirectory $Work -LogPath (Join-Path $ev $LogName)
    [void][IO.Directory]::CreateDirectory($cacheDir)
    Copy-Item -LiteralPath $olean -Destination $cached -Force
  }
  if(!(Test-Path -LiteralPath $olean -PathType Leaf) -or (Get-Item -LiteralPath $olean).Length -eq 0){throw "Missing compiled module $Module"}
}

try {
  Write-Host "EVIDENCE=$ev"
  foreach($src in @($extensionSource,$certificateSource,$decaySource,$l3Source,$l2Source,$linfSource,$smoothSource,$energySource,$compactSource,$eventualSource,$weightedSource,$derivativeSource,$energyPoincareSource)){if(!(Test-Path -LiteralPath $src -PathType Leaf)){throw "Missing source: $src"}}

  $baseEvidence=$null
  if(!$Rebuild -and !$FullRehash){$baseEvidence=FindValidBaseEvidence}
  if($baseEvidence){
    Write-Host "FAST_BASE_EVIDENCE_HIT=$baseEvidence"
  } else {
    if(!(Test-Path -LiteralPath $baseRunner -PathType Leaf)){throw "Missing base runner: $baseRunner"}
    $ps=Current-PowerShellEngine
    $baseArgs=@('-NoLogo','-NoProfile','-NonInteractive','-ExecutionPolicy','Bypass','-File',$baseRunner)
    if($MathlibProject){$baseArgs+=@('-MathlibProject',$MathlibProject)}
    if($FullRehash){$baseArgs+='-FullRehash'}
    if($Rebuild){$baseArgs+='-Rebuild'}
    $baseLog=Join-Path $ev 'base-run.log'
    Write-Host 'BASE_RUN=START_LIVE'
    & $ps @baseArgs 2>&1 | Tee-Object -FilePath $baseLog | ForEach-Object { Write-Host $_.ToString() }
    $baseRc=$LASTEXITCODE
    Write-Host "BASE_RUN_EXIT=$baseRc"
    if($baseRc -ne 0){throw 'Base FEF_B_POSITIVE_TIME runner failed.'}
    $line=Get-Content -LiteralPath $baseLog -Encoding UTF8 | Where-Object {$_ -clike 'EVIDENCE=*'} | Select-Object -Last 1
    if(!$line){throw 'Base runner did not report EVIDENCE.'}
    $baseEvidence=$line.Substring('EVIDENCE='.Length)
  }

  $baseResult=Join-Path $baseEvidence 'result.txt';$inputs=Join-Path $baseEvidence 'inputs.txt'
  if(!(Test-Path -LiteralPath $baseResult -PathType Leaf) -or -not ((Get-Content -LiteralPath $baseResult -Encoding UTF8) -contains 'RUN=PASS')){throw "Invalid base evidence: $baseEvidence"}
  $leanPathLine=Get-Content -LiteralPath $inputs -Encoding UTF8 | Where-Object {$_ -clike 'LEAN_PATH=*'} | Select-Object -First 1
  if(!$leanPathLine){throw "Missing LEAN_PATH in $inputs"}
  $baseLeanPath=$leanPathLine.Substring('LEAN_PATH='.Length)
  Write-Host 'BASE_FEF_B_POSITIVE_TIME=PASS'

  $elan=if($env:ELAN_HOME){$env:ELAN_HOME}else{Join-Path $env:USERPROFILE '.elan'}
  $bin=Join-Path $elan 'toolchains\leanprover--lean4---v4.33.0\bin';$lean=Join-Path $bin 'lean.exe'
  if(!(Test-Path -LiteralPath $lean -PathType Leaf)){throw "Missing Lean 4.33.0: $lean"}
  $env:PATH="$bin;$env:PATH";$script:lean=$lean
  Write-Host "LEAN_EXE=$lean"
  Write-Host 'LEAN_VERSION_PROBE=START'
  RunNative -CliArgs @('--version') -WorkingDirectory $ev -LogPath (Join-Path $ev 'version.txt')
  $version=[IO.File]::ReadAllText((Join-Path $ev 'version.txt')).Trim();Write-Host 'LEAN_VERSION_PROBE=PASS'
  if($version -cnotmatch '^Lean \(version 4\.33\.0, x86_64-w64-windows-gnu,'){throw "Unexpected compiler: $version"}

  $work=Join-Path $ev 'modules';[void][IO.Directory]::CreateDirectory($work)
  $env:LEAN_PATH=$baseLeanPath
  $salt=(HashFile $inputs)+"`n"+$version
  $extensionCache=if($env:FEF_FRONTIER_CACHE_DIR){[IO.Path]::GetFullPath($env:FEF_FRONTIER_CACHE_DIR)}else{Join-Path $env:LOCALAPPDATA 'Fefferman\frontier-hull-nse-b-433'}
  BuildCachedModule -Module 'FRONTIER_HULL_NSE_B_EXTENSION' -SourcePath $extensionSource -CacheRoot $extensionCache -KeySalt $salt -Work $work -LogName 'extension-build.log'
  Write-Host 'EXTENSION_BUILD=PASS'

  $env:LEAN_PATH=(@($work,$baseLeanPath)-join ';')
  $certificateCache=if($env:FEF_FRONTIER_CERTIFICATE_CACHE_DIR){[IO.Path]::GetFullPath($env:FEF_FRONTIER_CERTIFICATE_CACHE_DIR)}else{Join-Path $env:LOCALAPPDATA 'Fefferman\frontier-hull-nse-b-certificate-433'}
  $certificateSalt=$salt+"`n"+(HashFile $extensionSource)
  BuildCachedModule -Module 'FRONTIER_HULL_NSE_B_CERTIFICATE' -SourcePath $certificateSource -CacheRoot $certificateCache -KeySalt $certificateSalt -Work $work -LogName 'certificate-build.log'
  Write-Host 'CERTIFICATE_BUILD=PASS'

  $env:LEAN_PATH=(@($work,$baseLeanPath)-join ';')
  $decayCache=if($env:FEF_FRONTIER_DECAY_CACHE_DIR){[IO.Path]::GetFullPath($env:FEF_FRONTIER_DECAY_CACHE_DIR)}else{Join-Path $env:LOCALAPPDATA 'Fefferman\frontier-hull-nse-b-decay-realization-433'}
  $decaySalt=$certificateSalt+"`n"+(HashFile $certificateSource)
  BuildCachedModule -Module 'FRONTIER_HULL_NSE_B_DECAY_REALIZATION' -SourcePath $decaySource -CacheRoot $decayCache -KeySalt $decaySalt -Work $work -LogName 'decay-realization-build.log'
  Write-Host 'DECAY_REALIZATION_BUILD=PASS'


  $env:LEAN_PATH=(@($work,$baseLeanPath)-join ';')
  $l3Cache=if($env:FEF_FRONTIER_L3_LIMIT_CACHE_DIR){[IO.Path]::GetFullPath($env:FEF_FRONTIER_L3_LIMIT_CACHE_DIR)}else{Join-Path $env:LOCALAPPDATA 'Fefferman\frontier-hull-nse-b-l3-limit-realization-433'}
  $l3Salt=$decaySalt+"`n"+(HashFile $decaySource)
  BuildCachedModule -Module 'FRONTIER_HULL_NSE_B_L3_LIMIT_REALIZATION' -SourcePath $l3Source -CacheRoot $l3Cache -KeySalt $l3Salt -Work $work -LogName 'l3-limit-realization-build.log'
  Write-Host 'L3_LIMIT_REALIZATION_BUILD=PASS'

  $env:LEAN_PATH=(@($work,$baseLeanPath)-join ';')
  $l2Cache=if($env:FEF_FRONTIER_L2_MAJORANT_CACHE_DIR){[IO.Path]::GetFullPath($env:FEF_FRONTIER_L2_MAJORANT_CACHE_DIR)}else{Join-Path $env:LOCALAPPDATA 'Fefferman\frontier-hull-nse-b-l2-majorant-realization-433'}
  $l2Salt=$l3Salt+"`n"+(HashFile $l3Source)
  BuildCachedModule -Module 'FRONTIER_HULL_NSE_B_L2_MAJORANT_REALIZATION' -SourcePath $l2Source -CacheRoot $l2Cache -KeySalt $l2Salt -Work $work -LogName 'l2-majorant-realization-build.log'
  Write-Host 'L2_MAJORANT_REALIZATION_BUILD=PASS'

  $env:LEAN_PATH=(@($work,$baseLeanPath)-join ';')
  $linfCache=if($env:FEF_FRONTIER_LINF_L2_CACHE_DIR){[IO.Path]::GetFullPath($env:FEF_FRONTIER_LINF_L2_CACHE_DIR)}else{Join-Path $env:LOCALAPPDATA 'Fefferman\frontier-hull-nse-b-linf-l2-realization-433'}
  $linfSalt=$l2Salt+"`n"+(HashFile $l2Source)
  BuildCachedModule -Module 'FRONTIER_HULL_NSE_B_LINF_L2_REALIZATION' -SourcePath $linfSource -CacheRoot $linfCache -KeySalt $linfSalt -Work $work -LogName 'linf-l2-realization-build.log'
  Write-Host 'LINF_L2_REALIZATION_BUILD=PASS'

  $env:LEAN_PATH=(@($work,$baseLeanPath)-join ';')
  $smoothCache=if($env:FEF_FRONTIER_SMOOTH_REALIZATION_CACHE_DIR){[IO.Path]::GetFullPath($env:FEF_FRONTIER_SMOOTH_REALIZATION_CACHE_DIR)}else{Join-Path $env:LOCALAPPDATA 'Fefferman\frontier-hull-nse-b-smooth-realization-433'}
  $smoothSalt=$linfSalt+"`n"+(HashFile $linfSource)
  BuildCachedModule -Module 'FRONTIER_HULL_NSE_B_SMOOTH_REALIZATION' -SourcePath $smoothSource -CacheRoot $smoothCache -KeySalt $smoothSalt -Work $work -LogName 'smooth-realization-build.log'
  Write-Host 'SMOOTH_REALIZATION_BUILD=PASS'

  $env:LEAN_PATH=(@($work,$baseLeanPath)-join ';')
  $energyCache=if($env:FEF_FRONTIER_ENERGY_DECAY_CACHE_DIR){[IO.Path]::GetFullPath($env:FEF_FRONTIER_ENERGY_DECAY_CACHE_DIR)}else{Join-Path $env:LOCALAPPDATA 'Fefferman\frontier-hull-nse-b-energy-decay-realization-433'}
  $energySalt=$smoothSalt+"`n"+(HashFile $smoothSource)
  BuildCachedModule -Module 'FRONTIER_HULL_NSE_B_ENERGY_DECAY_REALIZATION' -SourcePath $energySource -CacheRoot $energyCache -KeySalt $energySalt -Work $work -LogName 'energy-decay-realization-build.log'
  Write-Host 'ENERGY_DECAY_REALIZATION_BUILD=PASS'

  $env:LEAN_PATH=(@($work,$baseLeanPath)-join ';')
  $compactCache=if($env:FEF_FRONTIER_COMPACT_INTEGRABILITY_CACHE_DIR){[IO.Path]::GetFullPath($env:FEF_FRONTIER_COMPACT_INTEGRABILITY_CACHE_DIR)}else{Join-Path $env:LOCALAPPDATA 'Fefferman\frontier-hull-nse-b-compact-integrability-realization-433'}
  $compactSalt=$energySalt+"`n"+(HashFile $energySource)
  BuildCachedModule -Module 'FRONTIER_HULL_NSE_B_COMPACT_INTEGRABILITY_REALIZATION' -SourcePath $compactSource -CacheRoot $compactCache -KeySalt $compactSalt -Work $work -LogName 'compact-integrability-realization-build.log'
  Write-Host 'COMPACT_INTEGRABILITY_REALIZATION_BUILD=PASS'

  $env:LEAN_PATH=(@($work,$baseLeanPath)-join ';')
  $eventualCache=if($env:FEF_FRONTIER_EVENTUAL_CELL_ENERGY_CACHE_DIR){[IO.Path]::GetFullPath($env:FEF_FRONTIER_EVENTUAL_CELL_ENERGY_CACHE_DIR)}else{Join-Path $env:LOCALAPPDATA 'Fefferman\frontier-hull-nse-b-eventual-cell-energy-realization-433'}
  $eventualSalt=$compactSalt+"`n"+(HashFile $compactSource)
  BuildCachedModule -Module 'FRONTIER_HULL_NSE_B_EVENTUAL_CELL_BOUND_REALIZATION' -SourcePath $eventualSource -CacheRoot $eventualCache -KeySalt $eventualSalt -Work $work -LogName 'eventual-cell-bound-realization-build.log'
  Write-Host 'EVENTUAL_CELL_BOUND_REALIZATION_BUILD=PASS'

  $env:LEAN_PATH=(@($work,$baseLeanPath)-join ';')
  $weightedCache=if($env:FEF_FRONTIER_WEIGHTED_ENERGY_CACHE_DIR){[IO.Path]::GetFullPath($env:FEF_FRONTIER_WEIGHTED_ENERGY_CACHE_DIR)}else{Join-Path $env:LOCALAPPDATA 'Fefferman\frontier-hull-nse-b-weighted-energy-monotone-realization-433'}
  $weightedSalt=$eventualSalt+"`n"+(HashFile $eventualSource)
  BuildCachedModule -Module 'FRONTIER_HULL_NSE_B_WEIGHTED_ENERGY_MONOTONE_REALIZATION' -SourcePath $weightedSource -CacheRoot $weightedCache -KeySalt $weightedSalt -Work $work -LogName 'weighted-energy-monotone-realization-build.log'
  Write-Host 'WEIGHTED_ENERGY_MONOTONE_REALIZATION_BUILD=PASS'

  $env:LEAN_PATH=(@($work,$baseLeanPath)-join ';')
  $derivativeCache=if($env:FEF_FRONTIER_WEIGHTED_ENERGY_DERIVATIVE_CACHE_DIR){[IO.Path]::GetFullPath($env:FEF_FRONTIER_WEIGHTED_ENERGY_DERIVATIVE_CACHE_DIR)}else{Join-Path $env:LOCALAPPDATA 'Fefferman\frontier-hull-nse-b-weighted-energy-derivative-realization-433'}
  $derivativeSalt=$weightedSalt+"`n"+(HashFile $weightedSource)
  BuildCachedModule -Module 'FRONTIER_HULL_NSE_B_WEIGHTED_ENERGY_DERIVATIVE_REALIZATION' -SourcePath $derivativeSource -CacheRoot $derivativeCache -KeySalt $derivativeSalt -Work $work -LogName 'weighted-energy-derivative-realization-build.log'
  Write-Host 'WEIGHTED_ENERGY_DERIVATIVE_REALIZATION_BUILD=PASS'

  $env:LEAN_PATH=(@($work,$baseLeanPath)-join ';')
  $energyPoincareCache=if($env:FEF_FRONTIER_ENERGY_POINCARE_CACHE_DIR){[IO.Path]::GetFullPath($env:FEF_FRONTIER_ENERGY_POINCARE_CACHE_DIR)}else{Join-Path $env:LOCALAPPDATA 'Fefferman\frontier-hull-nse-b-energy-poincare-realization-433'}
  $energyPoincareSalt=$derivativeSalt+"`n"+(HashFile $derivativeSource)
  BuildCachedModule -Module 'FRONTIER_HULL_NSE_B_ENERGY_POINCARE_REALIZATION' -SourcePath $energyPoincareSource -CacheRoot $energyPoincareCache -KeySalt $energyPoincareSalt -Work $work -LogName 'energy-poincare-realization-build.log'
  Write-Host 'ENERGY_POINCARE_REALIZATION_BUILD=PASS'

  $env:LEAN_PATH=(@($work,$baseLeanPath)-join ';')
  $criticalBmoScopeCache=if($env:FEF_FRONTIER_CRITICAL_BMO_SCOPE_CACHE_DIR){[IO.Path]::GetFullPath($env:FEF_FRONTIER_CRITICAL_BMO_SCOPE_CACHE_DIR)}else{Join-Path $env:LOCALAPPDATA 'Fefferman\frontier-hull-critical-bmo-scope-433'}
  $criticalBmoScopeSalt=$energyPoincareSalt+"`n"+(HashFile $energyPoincareSource)
  BuildCachedModule -Module 'FRONTIER_HULL_CRITICAL_BMO_SCOPE' -SourcePath $criticalBmoScopeSource -CacheRoot $criticalBmoScopeCache -KeySalt $criticalBmoScopeSalt -Work $work -LogName 'critical-bmo-scope-build.log'
  Write-Host 'CRITICAL_BMO_SCOPE_BUILD=PASS'

  $targets=@(
    'Fefferman.ConcreteReal.AdjustedB.FrontierHull.frontier_hull_subset_h12',
    'Fefferman.ConcreteReal.AdjustedB.FrontierHull.frontier_hull_subset_bmoInv',
    'Fefferman.ConcreteReal.AdjustedB.FrontierHull.frontier_hull_regular_bmoInv',
    'Fefferman.ConcreteReal.AdjustedB.FrontierHull.small_h12_mem_unified_frontier',
    'Fefferman.ConcreteReal.AdjustedB.FrontierHull.unified_frontier_subset_h12',
    'Fefferman.ConcreteReal.AdjustedB.FrontierHull.unified_frontier_subset_bmoInv',
    'Fefferman.ConcreteReal.AdjustedB.FrontierHull.unified_frontier_regular_bmoInv',
    'Fefferman.ConcreteReal.AdjustedB.FrontierHull.arbitrarily_large_regular_bmoInv',
    'Fefferman.ConcreteReal.AdjustedB.FrontierHull.FRONTIER_HULL_CRITICAL_BMO_SCOPE'
  )
  $confirm=@('import FRONTIER_HULL_CRITICAL_BMO_SCOPE','set_option format.width 100000')+@($targets|ForEach-Object{'#print axioms '+$_})
  Save (Join-Path $work 'ConfirmCriticalBMOScopeAxioms.lean') $confirm
  $auditLog=Join-Path $ev 'axioms.log'
  RunNative -CliArgs @('-j4','ConfirmCriticalBMOScopeAxioms.lean') -WorkingDirectory $work -LogPath $auditLog
  AuditReports $auditLog $targets
  Write-Host 'AXIOMS=STANDARD_ONLY'

  $result=@(
    'PACKAGE=FRONTIER_HULL_CRITICAL_BMO_SCOPE_433',
    ('EVIDENCE_RUN_ID='+(Split-Path -Leaf $ev)),
    'BASE_FEF_B_POSITIVE_TIME=PASS',
    'EXTENSION_BUILD=PASS',
    'CERTIFICATE_BUILD=PASS',
    'DECAY_REALIZATION_BUILD=PASS',
    'L3_LIMIT_REALIZATION_BUILD=PASS',
    'L2_MAJORANT_REALIZATION_BUILD=PASS',
    'LINF_L2_REALIZATION_BUILD=PASS',
    'SMOOTH_REALIZATION_BUILD=PASS',
    'ENERGY_DECAY_REALIZATION_BUILD=PASS',
    'COMPACT_INTEGRABILITY_REALIZATION_BUILD=PASS',
    'EVENTUAL_CELL_BOUND_REALIZATION_BUILD=PASS',
    'WEIGHTED_ENERGY_MONOTONE_REALIZATION_BUILD=PASS',
    'WEIGHTED_ENERGY_DERIVATIVE_REALIZATION_BUILD=PASS',
    'ENERGY_POINCARE_REALIZATION_BUILD=PASS',
    'CRITICAL_BMO_SCOPE_BUILD=PASS',
    "THEOREM_AXIOM_AUDITS=$($targets.Count)",
    'AXIOMS=STANDARD_ONLY',
    'FRONTIER_CRITICAL_BMO_SCOPE_A_TIER=PASS',
    'STRUCTURED_H12_BMOINV_SCOPE=PASS',
    'UNIFIED_SMALL_H12_AND_FRONTIER_CLASS=PASS',
    'ARBITRARILY_LARGE_REGULAR_BMOINV_DATA=PASS',
    'CRITICAL_BMO_SCOPE=EXPLICIT_SEMANTIC_PREMISE',
    'ENERGY_POINCARE_REALIZATION=EXPLICIT_ANALYTIC_PREMISE',
    'CONDITIONAL_FORMAL_CLOSURE=PASS',
    'UNCONDITIONAL_CONCRETE_H12_BMOINV_HULL=NOT_CLAIMED',
    'RUN=PASS'
  )
  Save (Join-Path $ev 'result.txt') $result
  $result|ForEach-Object{Write-Host $_}
  exit 0
} catch {
  $result=@('RUN=FAIL',('REASON='+$_.Exception.Message));Save (Join-Path $ev 'result.txt') $result;$result|ForEach-Object{Write-Host $_};exit 1
}
