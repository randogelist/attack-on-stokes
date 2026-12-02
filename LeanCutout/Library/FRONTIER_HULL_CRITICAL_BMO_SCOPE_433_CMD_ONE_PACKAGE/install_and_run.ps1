param(
  [string]$BaseDir,
  [string]$MathlibProject,
  [switch]$FullRehash,
  [switch]$Rebuild
)

$ErrorActionPreference='Stop'
$pkg=Split-Path -Parent $MyInvocation.MyCommand.Path
$extension=Join-Path $pkg 'FRONTIER_HULL_NSE_B_EXTENSION.lean'
$certificate=Join-Path $pkg 'FRONTIER_HULL_NSE_B_CERTIFICATE.lean'
$decay=Join-Path $pkg 'FRONTIER_HULL_NSE_B_DECAY_REALIZATION.lean'
$l3=Join-Path $pkg 'FRONTIER_HULL_NSE_B_L3_LIMIT_REALIZATION.lean'
$l2=Join-Path $pkg 'FRONTIER_HULL_NSE_B_L2_MAJORANT_REALIZATION.lean'
$linf=Join-Path $pkg 'FRONTIER_HULL_NSE_B_LINF_L2_REALIZATION.lean'
$smooth=Join-Path $pkg 'FRONTIER_HULL_NSE_B_SMOOTH_REALIZATION.lean'
$energy=Join-Path $pkg 'FRONTIER_HULL_NSE_B_ENERGY_DECAY_REALIZATION.lean'
$compact=Join-Path $pkg 'FRONTIER_HULL_NSE_B_COMPACT_INTEGRABILITY_REALIZATION.lean'
$eventual=Join-Path $pkg 'FRONTIER_HULL_NSE_B_EVENTUAL_CELL_BOUND_REALIZATION.lean'
$weighted=Join-Path $pkg 'FRONTIER_HULL_NSE_B_WEIGHTED_ENERGY_MONOTONE_REALIZATION.lean'
$derivative=Join-Path $pkg 'FRONTIER_HULL_NSE_B_WEIGHTED_ENERGY_DERIVATIVE_REALIZATION.lean'
$energyPoincare=Join-Path $pkg 'FRONTIER_HULL_NSE_B_ENERGY_POINCARE_REALIZATION.lean'
$criticalBmoScope=Join-Path $pkg 'FRONTIER_HULL_CRITICAL_BMO_SCOPE.lean'
$status=Join-Path $pkg 'FRONTIER_HULL_CRITICAL_BMO_SCOPE_A_TIER.txt'
$runner=Join-Path $pkg 'support\run_critical_bmo_scope.ps1'
$markerDir=Join-Path $env:LOCALAPPDATA 'Fefferman'
$marker=Join-Path $markerDir 'FEF_B_ADJUSTED_DIR.txt'

function Current-PowerShellEngine {
  $proc=Get-Process -Id $PID -ErrorAction SilentlyContinue
  if($proc -and $proc.Path -and (Test-Path -LiteralPath $proc.Path -PathType Leaf)){return $proc.Path}
  $p=if($PSVersionTable.PSEdition -eq 'Core'){Join-Path $PSHOME 'pwsh.exe'}else{Join-Path $PSHOME 'powershell.exe'}
  if(Test-Path -LiteralPath $p -PathType Leaf){return $p}
  throw 'Unable to identify current PowerShell executable.'
}
function Is-Base([string]$path){
  if(!$path){return $false}
  try{$full=[IO.Path]::GetFullPath($path)}catch{return $false}
  return ((Test-Path -LiteralPath (Join-Path $full 'FEF_B_POSITIVE_TIME.lean') -PathType Leaf) -and
          (Test-Path -LiteralPath (Join-Path $full 'support\run.ps1') -PathType Leaf) -and
          (Test-Path -LiteralPath (Join-Path $full 'base') -PathType Container))
}
function Add-Candidate([System.Collections.Generic.List[string]]$list,[string]$path){
  if(!$path){return};try{$full=[IO.Path]::GetFullPath($path)}catch{return}
  Write-Host "PROBE_BASE=$full"
  if((Is-Base $full) -and !$list.Contains($full)){[void]$list.Add($full)}
}
function Find-Base {
  $found=New-Object 'System.Collections.Generic.List[string]'
  Add-Candidate $found $BaseDir
  Add-Candidate $found $env:FEF_B_ADJUSTED_DIR
  if(Test-Path -LiteralPath $marker -PathType Leaf){Add-Candidate $found ((Get-Content -LiteralPath $marker -Encoding UTF8 | Select-Object -First 1).Trim())}
  $rel='NSE_ABCD_UNCONDITIONAL_IMPLICATION\FEFFERMAN_ADJUSTED\FEFFERMAN_B_ADJUSTED'
  $roots=@((Get-Location).Path,(Join-Path $env:USERPROFILE 'Methlib'),(Join-Path $env:USERPROFILE 'lean-native\Methlib'),(Join-Path $env:USERPROFILE 'source\repos\Methlib'),(Join-Path $env:USERPROFILE 'Documents\Methlib'),(Join-Path $env:USERPROFILE 'Desktop\Methlib'),(Join-Path $env:USERPROFILE 'Downloads\Methlib')) | Where-Object {$_} | Select-Object -Unique
  foreach($root in $roots){Add-Candidate $found (Join-Path $root $rel);Add-Candidate $found $root}
  if($found.Count -eq 0){
    $searchRoots=@((Join-Path $env:USERPROFILE 'lean-native'),(Join-Path $env:USERPROFILE 'source\repos'),(Join-Path $env:USERPROFILE 'Documents'),(Join-Path $env:USERPROFILE 'Desktop'),(Join-Path $env:USERPROFILE 'Downloads')) | Where-Object {Test-Path -LiteralPath $_ -PathType Container} | Select-Object -Unique
    foreach($root in $searchRoots){
      Write-Host "SEARCH_ROOT=$root"
      $hits=@(Get-ChildItem -LiteralPath $root -Filter 'FEF_B_POSITIVE_TIME.lean' -File -Recurse -ErrorAction SilentlyContinue | Select-Object -First 5)
      foreach($hit in $hits){Add-Candidate $found $hit.Directory.FullName}
      if($found.Count -gt 0){break}
    }
  }
  if($found.Count -eq 0){throw 'Could not locate FEFFERMAN_B_ADJUSTED. Set FEF_B_ADJUSTED_DIR or pass -BaseDir.'}
  $selected=$found[0]
  [void][IO.Directory]::CreateDirectory($markerDir)
  [IO.File]::WriteAllText($marker,$selected,(New-Object Text.UTF8Encoding($false)))
  return $selected
}

try {
  Write-Host 'PACKAGE_PAYLOAD_CHECK=START'
  foreach($required in @($extension,$certificate,$decay,$l3,$l2,$linf,$smooth,$energy,$compact,$eventual,$weighted,$derivative,$energyPoincare,$criticalBmoScope,$status,$runner)){if(!(Test-Path -LiteralPath $required -PathType Leaf)){throw "Missing payload: $required"}}
  Write-Host 'PACKAGE_PAYLOAD_CHECK=PASS'
  Write-Host 'BASE_DISCOVERY=START'
  $target=Find-Base
  Write-Host "TARGET_FEF_B_ADJUSTED=$target"
  Write-Host 'BASE_DISCOVERY=PASS'
  $targetSupport=Join-Path $target 'support';[void][IO.Directory]::CreateDirectory($targetSupport)
  Copy-Item -LiteralPath $extension -Destination (Join-Path $target 'FRONTIER_HULL_NSE_B_EXTENSION.lean') -Force
  Copy-Item -LiteralPath $certificate -Destination (Join-Path $target 'FRONTIER_HULL_NSE_B_CERTIFICATE.lean') -Force
  Copy-Item -LiteralPath $decay -Destination (Join-Path $target 'FRONTIER_HULL_NSE_B_DECAY_REALIZATION.lean') -Force
  Copy-Item -LiteralPath $l3 -Destination (Join-Path $target 'FRONTIER_HULL_NSE_B_L3_LIMIT_REALIZATION.lean') -Force
  Copy-Item -LiteralPath $l2 -Destination (Join-Path $target 'FRONTIER_HULL_NSE_B_L2_MAJORANT_REALIZATION.lean') -Force
  Copy-Item -LiteralPath $linf -Destination (Join-Path $target 'FRONTIER_HULL_NSE_B_LINF_L2_REALIZATION.lean') -Force
  Copy-Item -LiteralPath $smooth -Destination (Join-Path $target 'FRONTIER_HULL_NSE_B_SMOOTH_REALIZATION.lean') -Force
  Copy-Item -LiteralPath $energy -Destination (Join-Path $target 'FRONTIER_HULL_NSE_B_ENERGY_DECAY_REALIZATION.lean') -Force
  Copy-Item -LiteralPath $compact -Destination (Join-Path $target 'FRONTIER_HULL_NSE_B_COMPACT_INTEGRABILITY_REALIZATION.lean') -Force
  Copy-Item -LiteralPath $eventual -Destination (Join-Path $target 'FRONTIER_HULL_NSE_B_EVENTUAL_CELL_BOUND_REALIZATION.lean') -Force
  Copy-Item -LiteralPath $weighted -Destination (Join-Path $target 'FRONTIER_HULL_NSE_B_WEIGHTED_ENERGY_MONOTONE_REALIZATION.lean') -Force
  Copy-Item -LiteralPath $derivative -Destination (Join-Path $target 'FRONTIER_HULL_NSE_B_WEIGHTED_ENERGY_DERIVATIVE_REALIZATION.lean') -Force
  Copy-Item -LiteralPath $energyPoincare -Destination (Join-Path $target 'FRONTIER_HULL_NSE_B_ENERGY_POINCARE_REALIZATION.lean') -Force
  Copy-Item -LiteralPath $criticalBmoScope -Destination (Join-Path $target 'FRONTIER_HULL_CRITICAL_BMO_SCOPE.lean') -Force
  Copy-Item -LiteralPath $status -Destination (Join-Path $target 'FRONTIER_HULL_CRITICAL_BMO_SCOPE_A_TIER.txt') -Force
  Copy-Item -LiteralPath $runner -Destination (Join-Path $targetSupport 'run_critical_bmo_scope.ps1') -Force
  Write-Host 'INSTALL=PASS'
  $engine=Current-PowerShellEngine
  $childArgs=@('-NoLogo','-NoProfile','-NonInteractive','-ExecutionPolicy','Bypass','-File',(Join-Path $targetSupport 'run_critical_bmo_scope.ps1'))
  if($MathlibProject){$childArgs+=@('-MathlibProject',$MathlibProject)}
  if($FullRehash){$childArgs+='-FullRehash'}
  if($Rebuild){$childArgs+='-Rebuild'}
  Write-Host "CHILD_POWERSHELL_ENGINE=$engine"
  Write-Host 'CRITICAL_BMO_SCOPE_RUNNER=START'
  & $engine @childArgs
  $rc=$LASTEXITCODE
  Write-Host "CRITICAL_BMO_SCOPE_RUNNER_EXIT=$rc"
  if($rc -ne 0){throw "Critical-BMO scope runner failed with exit code $rc"}
  Write-Host 'ONE_PACKAGE_RUN=PASS'
  exit 0
} catch {
  Write-Host 'ONE_PACKAGE_RUN=FAIL';Write-Host ('REASON='+$_.Exception.Message);exit 1
}
