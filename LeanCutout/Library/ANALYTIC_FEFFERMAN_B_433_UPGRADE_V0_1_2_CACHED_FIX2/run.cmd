@echo off
setlocal EnableExtensions EnableDelayedExpansion

set "PACKAGE_ROOT=%~dp0"
set "VERSION=ANALYTIC_FEFFERMAN_B_433_UPGRADE_V0_1_2_CACHED_FIX2"
set "BASE_THEOREM=CondFeffB.COND_FEFF_B_OBSTRUCT"
set "TOP=AnalyticFeffermanB.ANALYTIC_FEFFERMAN_B_OBSTRUCT"
set "PRIOR="
set "LEAN_NUM_THREADS=8"

if not defined ELAN_HOME set "ELAN_HOME=%USERPROFILE%\.elan"
if not defined LEAN_EXE set "LEAN_EXE=%ELAN_HOME%\toolchains\leanprover--lean4---v4.33.0\bin\lean.exe"

if not "%~1"=="" call :acceptCandidate "%~f1"
if not defined PRIOR if defined COND_FEFF_B_EVIDENCE call :acceptCandidate "%COND_FEFF_B_EVIDENCE%"

rem Exact evidence recorded by the established A-tier package.
if not defined PRIOR call :acceptCandidate "%USERPROFILE%\Downloads\COND_FEFF_B_OBSTRUCT_433_FIX5\evidence\r-14451-13052-25954"
if not defined PRIOR call :acceptCandidate "%USERPROFILE%\COND_FEFF_B_OBSTRUCT_433_FIX5\evidence\r-14451-13052-25954"
if not defined PRIOR call :acceptCandidate "%USERPROFILE%\LeanRuns\COND_FEFF_B_OBSTRUCT_433_FIX5\evidence\r-14451-13052-25954"

rem Bounded cache discovery. No repository scan and no network operation.
if not defined PRIOR call :scanPackagePattern "%USERPROFILE%\Downloads\COND_FEFF_B_OBSTRUCT_433_FIX5*"
if not defined PRIOR call :scanPackagePattern "%USERPROFILE%\COND_FEFF_B_OBSTRUCT_433_FIX5*"
if not defined PRIOR call :scanPackagePattern "%USERPROFILE%\LeanRuns\COND_FEFF_B_OBSTRUCT_433_FIX5*"
if not defined PRIOR call :scanPackagePattern "%USERPROFILE%\Downloads\*FEFF_B_OBSTRUCT*"

if not defined PRIOR (
  echo ERROR=CACHED_COND_FEFF_B_EVIDENCE_NOT_FOUND
  echo NETWORK=NOT_USED
  echo BASELINE_RECOMPILATION=NOT_USED
  echo EXPECTED_DIRECT_RUN=COND_FEFF_B_OBSTRUCT_433_FIX5\evidence\r-14451-13052-25954
  echo USAGE=run.cmd "C:\path\to\COND_FEFF_B_OBSTRUCT_433_FIX5\evidence\r-..."
  exit /b 2
)

if not exist "%LEAN_EXE%" (
  echo ERROR=LEAN_4_33_NOT_FOUND
  echo EXPECTED=%LEAN_EXE%
  exit /b 2
)

for /f "delims=" %%V in ('"%LEAN_EXE%" --version') do if not defined LEAN_VERSION set "LEAN_VERSION=%%V"
echo(!LEAN_VERSION!| findstr.exe /b /c:"Lean (version 4.33.0," >nul
if errorlevel 1 (
  echo ERROR=LEAN_VERSION_MISMATCH_EXPECTED_4_33_0
  echo OBSERVED=!LEAN_VERSION!
  exit /b 2
)
echo(!LEAN_VERSION!| findstr.exe /i /c:"windows" >nul
if errorlevel 1 (
  echo ERROR=NATIVE_WINDOWS_LEAN_REQUIRED
  echo OBSERVED=!LEAN_VERSION!
  exit /b 2
)

set "NATIVE_PATHS="
for /f "usebackq delims=" %%L in ("%PRIOR%\native-paths.txt") do (
  if defined NATIVE_PATHS (
    set "NATIVE_PATHS=!NATIVE_PATHS!;%%L"
  ) else (
    set "NATIVE_PATHS=%%L"
  )
)
if not defined NATIVE_PATHS (
  echo ERROR=CACHED_NATIVE_PATHS_EMPTY
  exit /b 2
)

set "WORK_ROOT=%USERPROFILE%\LeanRuns\%VERSION%"
if not exist "%WORK_ROOT%\evidence" mkdir "%WORK_ROOT%\evidence" >nul 2>&1
if not exist "%WORK_ROOT%\evidence" (
  echo ERROR=WORK_ROOT_CREATION_FAILED
  exit /b 2
)

:makeRunId
set "RUNID=r-%RANDOM%-%RANDOM%-%RANDOM%"
set "EV=%WORK_ROOT%\evidence\%RUNID%"
if exist "%EV%" goto makeRunId
mkdir "%EV%\src" || exit /b 2
mkdir "%EV%\lib" || exit /b 2

copy /y "%PACKAGE_ROOT%ANALYTIC_FEFFERMAN_B.lean" "%EV%\src\ANALYTIC_FEFFERMAN_B.lean" >nul || exit /b 2
copy /y "%PACKAGE_ROOT%Audit.lean" "%EV%\src\Audit.lean" >nul || exit /b 2
copy /y "%PACKAGE_ROOT%FreshAudit.lean" "%EV%\src\FreshAudit.lean" >nul || exit /b 2

>"%EV%\base-evidence.txt" echo %PRIOR%
>"%EV%\lean-version.log" echo !LEAN_VERSION!

set "LEAN_PATH=%EV%\lib;%PRIOR%\lib;%NATIVE_PATHS%"
set "STAGE=compile_upgrade"

echo PACKAGE=%VERSION%
echo MODE=NATIVE_WINDOWS_CACHED_EDGE_ONLY
echo NETWORK=NOT_USED
echo BASELINE_RECOMPILATION=NOT_USED
echo BASE_EVIDENCE=%PRIOR%
echo BASE_OLEAN=%PRIOR%\lib\COND_FEFF_B_OBSTRUCT.olean
echo LEAN_EXE=%LEAN_EXE%
echo !LEAN_VERSION!
echo EVIDENCE=%EV%
echo COMPILE_TARGET=ANALYTIC_FEFFERMAN_B.lean

pushd "%EV%\src" || exit /b 2

"%LEAN_EXE%" -j8 -o "%EV%\lib\ANALYTIC_FEFFERMAN_B.olean" ANALYTIC_FEFFERMAN_B.lean >"%EV%\build.log" 2>&1
if errorlevel 1 goto fail
findstr.exe /l /c:"declaration uses 'sorry'" "%EV%\build.log" >nul && goto fail
if not exist "%EV%\lib\ANALYTIC_FEFFERMAN_B.olean" goto fail

echo COMPILE_UPGRADE=PASS
set "STAGE=compile_signature"
"%LEAN_EXE%" -j8 -o "%EV%\lib\Audit.olean" Audit.lean >"%EV%\signature.log" 2>&1
if errorlevel 1 goto fail
findstr.exe /l /c:"declaration uses 'sorry'" "%EV%\signature.log" >nul && goto fail
if not exist "%EV%\lib\Audit.olean" goto fail

echo SIGNATURE_CHECK=PASS
set "STAGE=theorem_axiom_audit"
"%LEAN_EXE%" -j8 FreshAudit.lean >"%EV%\audit.log" 2>&1
if errorlevel 1 goto fail
findstr.exe /l /c:"declaration uses 'sorry'" "%EV%\audit.log" >nul && goto fail

call :requireAudit "AnalyticFeffermanB.globalSolution_timeAnalyticAtZero"
if errorlevel 1 goto fail
call :requireAudit "AnalyticFeffermanB.ANALYTIC_FEFFERMAN_B_iff_repository_B"
if errorlevel 1 goto fail
call :requireAudit "AnalyticFeffermanB.shearDatum_spatiallyAnalytic_sigma_periodic"
if errorlevel 1 goto fail
call :requireAudit "AnalyticFeffermanB.shearTrace_not_timeAnalyticAtZero"
if errorlevel 1 goto fail
call :requireAudit "AnalyticFeffermanB.ANALYTIC_FEFFERMAN_B_COUNTEREXAMPLE"
if errorlevel 1 goto fail
call :requireAudit "AnalyticFeffermanB.ANALYTIC_FEFFERMAN_B_OBSTRUCT"
if errorlevel 1 goto fail

>"%EV%\result.tmp" echo RUN=PASS
>>"%EV%\result.tmp" echo LEAN=4.33.0
>>"%EV%\result.tmp" echo MODE=NATIVE_WINDOWS_CACHED_EDGE_ONLY
>>"%EV%\result.tmp" echo NETWORK=NOT_USED
>>"%EV%\result.tmp" echo BASELINE_RECOMPILATION=NOT_USED
>>"%EV%\result.tmp" echo BASE_EVIDENCE=%PRIOR%
>>"%EV%\result.tmp" echo BASE_THEOREM=%BASE_THEOREM%
>>"%EV%\result.tmp" echo BASE_THEOREM_AXIOM_AUDIT=STANDARD_ONLY
>>"%EV%\result.tmp" echo THEOREM=%TOP%
>>"%EV%\result.tmp" echo THEOREM_AXIOM_AUDITS=6
>>"%EV%\result.tmp" echo THEOREM_AXIOM_AUDIT=STANDARD_ONLY
>>"%EV%\result.tmp" echo ROOT_AXIOMS=propext,Classical.choice,Quot.sound
>>"%EV%\result.tmp" echo SCOPE=ANALYTIC_FEFFERMAN_B_FROZEN_NAME_UPGRADE
move /y "%EV%\result.tmp" "%EV%\result.txt" >nul || goto fail

type "%EV%\audit.log"
type "%EV%\result.txt"
echo GOODWORKFLOWFRONTIER::%VERSION%::FINAL=ANALYTIC_FEFFERMAN_B_OBSTRUCTION_AUDITED_FROM_CACHED_BASE
popd
exit /b 0

:fail
echo ERROR=RUN_FAILED
echo STAGE=%STAGE%
echo EVIDENCE=%EV%
if exist "%EV%\build.log" type "%EV%\build.log"
if exist "%EV%\signature.log" type "%EV%\signature.log"
if exist "%EV%\audit.log" type "%EV%\audit.log"
popd
exit /b 1

:requireAudit
findstr.exe /l /c:"AXIOM_AUDIT_PASS=[%~1]" "%EV%\audit.log" >nul
if errorlevel 1 (
  echo ERROR=MISSING_AXIOM_AUDIT_%~1
  exit /b 1
)
exit /b 0

:acceptCandidate
if defined PRIOR exit /b 0
if "%~1"=="" exit /b 0
for %%I in ("%~1") do set "CAND=%%~fI"

if exist "!CAND!\result.txt" if exist "!CAND!\lib\COND_FEFF_B_OBSTRUCT.olean" if exist "!CAND!\native-paths.txt" (
  findstr.exe /x /l /c:"RUN=PASS" "!CAND!\result.txt" >nul || exit /b 0
  findstr.exe /x /l /c:"THEOREM=CondFeffB.COND_FEFF_B_OBSTRUCT" "!CAND!\result.txt" >nul || exit /b 0
  findstr.exe /x /l /c:"THEOREM_AXIOM_AUDIT=STANDARD_ONLY" "!CAND!\result.txt" >nul || exit /b 0
  set "PRIOR=!CAND!"
  exit /b 0
)

if exist "!CAND!\evidence\." call :scanEvidenceParent "!CAND!\evidence"
if not defined PRIOR if exist "!CAND!\r-*" call :scanEvidenceParent "!CAND!"
exit /b 0

:scanEvidenceParent
if defined PRIOR exit /b 0
if not exist "%~1\." exit /b 0
for /f "delims=" %%D in ('dir /b /ad /o:-d "%~1\r-*" 2^>nul') do if not defined PRIOR call :acceptCandidate "%~1\%%D"
exit /b 0

:scanPackagePattern
if defined PRIOR exit /b 0
for /d %%P in (%~1) do if not defined PRIOR call :acceptCandidate "%%~fP"
exit /b 0
