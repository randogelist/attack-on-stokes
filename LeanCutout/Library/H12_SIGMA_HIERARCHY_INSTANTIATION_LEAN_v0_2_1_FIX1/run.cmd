@echo off
setlocal EnableExtensions EnableDelayedExpansion

set "TARGET=H12_SIGMA_HIERARCHY_INSTANTIATION"
set "PACKAGE=H12_SIGMA_HIERARCHY_INSTANTIATION_LEAN_v0_2_1_FIX1"
set "CACHE_ROOT=%USERPROFILE%\lean-native\awpi_phi_rh_lean_sieved_v0_1_1"
set "EVIDENCE=%USERPROFILE%\LeanRuns\H12_SIGMA_HIERARCHY_INSTANTIATION_v0_2_1_FIX1"
set "OUT=%EVIDENCE%\out"
set "BASE_DIR=%~dp0"
set "NEW_SOURCE=%BASE_DIR%H12_SIGMA_HIERARCHY_INSTANTIATION.lean"

if exist "%EVIDENCE%" rmdir /s /q "%EVIDENCE%"
mkdir "%EVIDENCE%" >nul 2>&1
mkdir "%OUT%" >nul 2>&1

> "%EVIDENCE%\FULL_LOG.txt" echo GOODWORKFLOWFRONTIER::%TARGET%::START
>> "%EVIDENCE%\FULL_LOG.txt" echo TOOLCHAIN_REQUIRED=Lean_4.33.0_native_Windows
>> "%EVIDENCE%\FULL_LOG.txt" echo CACHE_POLICY=EXISTING_PREBUILT_MATHLIB_ONLY
>> "%EVIDENCE%\FULL_LOG.txt" echo NETWORK=NOT_USED
>> "%EVIDENCE%\FULL_LOG.txt" echo LAKE=NOT_USED
>> "%EVIDENCE%\FULL_LOG.txt" echo LOCAL_LEAN_BY_ASSISTANT=NOT_USED

for %%F in (
  H12_FOURIER_FOUNDATIONS.lean
  H12_SPECTRAL_ENERGY_BRIDGE.lean
  H12_CRITICAL_ABSORPTION.lean
  H12_SIGMA_SMALL_INSTANTIATION.lean
  H12_SIGMA_HIERARCHY_INSTANTIATION.lean
) do (
  if not exist "%BASE_DIR%%%F" (
    echo SOURCE=FAIL_MISSING_%%F
    >> "%EVIDENCE%\FULL_LOG.txt" echo SOURCE=FAIL_MISSING_%%F
    exit /b 1
  )
)

set "LEAN_EXE=%USERPROFILE%\.elan\toolchains\leanprover--lean4---v4.33.0\bin\lean.exe"
if not exist "%LEAN_EXE%" set "LEAN_EXE=%USERPROFILE%\.elan\bin\lean.exe"
if not exist "%LEAN_EXE%" (
  echo LEAN_EXE=FAIL_NOT_FOUND
  >> "%EVIDENCE%\FULL_LOG.txt" echo LEAN_EXE=FAIL_NOT_FOUND
  exit /b 1
)

"%LEAN_EXE%" --version > "%EVIDENCE%\lean-version.txt" 2>&1
type "%EVIDENCE%\lean-version.txt"
type "%EVIDENCE%\lean-version.txt" >> "%EVIDENCE%\FULL_LOG.txt"
findstr /c:"4.33.0" "%EVIDENCE%\lean-version.txt" >nul
if errorlevel 1 (
  echo LEAN_VERSION=FAIL_EXPECTED_4.33.0
  >> "%EVIDENCE%\FULL_LOG.txt" echo LEAN_VERSION=FAIL_EXPECTED_4.33.0
  exit /b 1
)

if not exist "%CACHE_ROOT%" (
  echo CACHE_ROOT=FAIL_NOT_FOUND
  >> "%EVIDENCE%\FULL_LOG.txt" echo CACHE_ROOT=FAIL_NOT_FOUND
  exit /b 1
)

set "LEAN_PATH=%OUT%;%BASE_DIR%"
set /a PREBUILT_DEP_PATHS=0
set "MATHLIB_CACHE_READY=0"

if exist "%CACHE_ROOT%\.lake\build\lib\lean" (
  set "LEAN_PATH=!LEAN_PATH!;%CACHE_ROOT%\.lake\build\lib\lean"
  set /a PREBUILT_DEP_PATHS+=1
  if exist "%CACHE_ROOT%\.lake\build\lib\lean\Mathlib.olean" set "MATHLIB_CACHE_READY=1"
)

for /d %%P in ("%CACHE_ROOT%\.lake\packages\*") do (
  if exist "%%~fP\.lake\build\lib\lean" (
    set "LEAN_PATH=!LEAN_PATH!;%%~fP\.lake\build\lib\lean"
    set /a PREBUILT_DEP_PATHS+=1
    if exist "%%~fP\.lake\build\lib\lean\Mathlib.olean" set "MATHLIB_CACHE_READY=1"
  )
)

if defined LEAN_PATH_EXTERNAL set "LEAN_PATH=!LEAN_PATH!;%LEAN_PATH_EXTERNAL%"
set "LEAN_NUM_THREADS=16"

if "!MATHLIB_CACHE_READY!"=="0" (
  echo MATHLIB_CACHE=FAIL_Mathlib.olean_NOT_FOUND
  >> "%EVIDENCE%\FULL_LOG.txt" echo MATHLIB_CACHE=FAIL_Mathlib.olean_NOT_FOUND
  exit /b 1
)

echo LEAN_EXE=%LEAN_EXE%
echo CACHE_ROOT=%CACHE_ROOT%
echo PACKAGE_ROOT=%BASE_DIR%
echo PREBUILT_DEP_PATHS=!PREBUILT_DEP_PATHS!
echo MATHLIB_CACHE=READY
>> "%EVIDENCE%\FULL_LOG.txt" echo LEAN_EXE=%LEAN_EXE%
>> "%EVIDENCE%\FULL_LOG.txt" echo CACHE_ROOT=%CACHE_ROOT%
>> "%EVIDENCE%\FULL_LOG.txt" echo PACKAGE_ROOT=%BASE_DIR%
>> "%EVIDENCE%\FULL_LOG.txt" echo PREBUILT_DEP_PATHS=!PREBUILT_DEP_PATHS!
>> "%EVIDENCE%\FULL_LOG.txt" echo MATHLIB_CACHE=READY

findstr /i /n /c:"sorry" /c:"admit" /c:"axiom " "%NEW_SOURCE%" > "%EVIDENCE%\source-escape-scan.txt"
if not errorlevel 1 (
  type "%EVIDENCE%\source-escape-scan.txt"
  echo PROOF_ESCAPE_SCAN=FAIL
  >> "%EVIDENCE%\FULL_LOG.txt" echo PROOF_ESCAPE_SCAN=FAIL
  exit /b 1
)
echo PROOF_ESCAPE_SCAN=PASS
echo PROOF_ESCAPE_SCAN=PASS>> "%EVIDENCE%\FULL_LOG.txt"

certutil -hashfile "%NEW_SOURCE%" SHA256 > "%EVIDENCE%\source-sha256.txt" 2>&1
type "%EVIDENCE%\source-sha256.txt" >> "%EVIDENCE%\FULL_LOG.txt"

call :compile H12_FOURIER_FOUNDATIONS 01 || exit /b 1
call :compile H12_SPECTRAL_ENERGY_BRIDGE 02 || exit /b 1
call :compile H12_CRITICAL_ABSORPTION 03 || exit /b 1
call :compile H12_SIGMA_SMALL_INSTANTIATION 04 || exit /b 1
call :compile H12_SIGMA_HIERARCHY_INSTANTIATION 05 || exit /b 1

set "AUDIT_SOURCE=%EVIDENCE%\Audit.lean"
> "%AUDIT_SOURCE%" echo import H12_SIGMA_HIERARCHY_INSTANTIATION
>> "%AUDIT_SOURCE%" echo #check H12SigmaHierarchyInstantiation.H12SigmaCarrier
>> "%AUDIT_SOURCE%" echo #check H12SigmaHierarchyInstantiation.H12Sigma
>> "%AUDIT_SOURCE%" echo #check H12SigmaHierarchyInstantiation.H12Sigma0
>> "%AUDIT_SOURCE%" echo #check H12SigmaHierarchyInstantiation.H12SigmaSmall
>> "%AUDIT_SOURCE%" echo #check H12SigmaHierarchyInstantiation.H12Sigma0Small
>> "%AUDIT_SOURCE%" echo #check H12SigmaHierarchyInstantiation.H12_SIGMA0_TO_SIGMA
>> "%AUDIT_SOURCE%" echo #check H12SigmaHierarchyInstantiation.H12_SIGMA_SMALL_TO_SIGMA
>> "%AUDIT_SOURCE%" echo #check H12SigmaHierarchyInstantiation.H12_SIGMA0_SMALL_TO_SIGMA0
>> "%AUDIT_SOURCE%" echo #check H12SigmaHierarchyInstantiation.H12_SIGMA0_SMALL_TO_SIGMA_SMALL
>> "%AUDIT_SOURCE%" echo #check H12SigmaHierarchyInstantiation.H12_SIGMA_HIERARCHY_INSTANTIATION
>> "%AUDIT_SOURCE%" echo #print axioms H12SigmaHierarchyInstantiation.hhalfNorm_sq
>> "%AUDIT_SOURCE%" echo #print axioms H12SigmaHierarchyInstantiation.sigma0Small_initialSmall
>> "%AUDIT_SOURCE%" echo #print axioms H12SigmaHierarchyInstantiation.H12_SIGMA0_SMALL_LEGACY_CERTIFICATE
>> "%AUDIT_SOURCE%" echo #print axioms H12SigmaHierarchyInstantiation.H12_SIGMA_HIERARCHY_INSTANTIATION

pushd "%EVIDENCE%" >nul 2>&1
if errorlevel 1 (
  echo AUDIT_ROOT=FAIL_PUSHD_EVIDENCE
  >> "%EVIDENCE%\FULL_LOG.txt" echo AUDIT_ROOT=FAIL_PUSHD_EVIDENCE
  exit /b 1
)

"%LEAN_EXE%" -j 16 -o "out\Audit.olean" "Audit.lean" > "06_THEOREM_AXIOM_AUDIT.log" 2>&1
set "RC=!ERRORLEVEL!"
popd >nul 2>&1

type "%EVIDENCE%\06_THEOREM_AXIOM_AUDIT.log" >> "%EVIDENCE%\FULL_LOG.txt"
if not "!RC!"=="0" (
  type "%EVIDENCE%\06_THEOREM_AXIOM_AUDIT.log"
  echo THEOREM_AXIOM_AUDIT=FAIL_COMPILE
  >> "%EVIDENCE%\FULL_LOG.txt" echo THEOREM_AXIOM_AUDIT=FAIL_COMPILE
  exit /b 1
)

type "%EVIDENCE%\06_THEOREM_AXIOM_AUDIT.log"

findstr /i /c:"sorryAx" /c:"ofReduceBool" "%EVIDENCE%\06_THEOREM_AXIOM_AUDIT.log" > "%EVIDENCE%\unapproved-axiom-scan.txt"
if not errorlevel 1 (
  type "%EVIDENCE%\unapproved-axiom-scan.txt"
  echo THEOREM_AXIOM_AUDIT=FAIL_UNAPPROVED_AXIOM
  >> "%EVIDENCE%\FULL_LOG.txt" echo THEOREM_AXIOM_AUDIT=FAIL_UNAPPROVED_AXIOM
  exit /b 1
)

findstr /c:"H12_SIGMA_HIERARCHY_INSTANTIATION" "%EVIDENCE%\06_THEOREM_AXIOM_AUDIT.log" >nul
if errorlevel 1 (
  echo THEOREM_SIGNATURE_CHECK=FAIL
  >> "%EVIDENCE%\FULL_LOG.txt" echo THEOREM_SIGNATURE_CHECK=FAIL
  exit /b 1
)

echo THEOREM_SIGNATURE_CHECK=PASS
echo THEOREM_AXIOM_AUDIT=PASS_NO_SORRYAX_OR_OFREDUCEBOOL
echo STATUS=A_TIER_CANDIDATE_PENDING_AXIOM_LIST_REVIEW
echo EVIDENCE=%EVIDENCE%
echo GOODWORKFLOWFRONTIER::%TARGET%::RUN=PASS

>> "%EVIDENCE%\FULL_LOG.txt" echo THEOREM_SIGNATURE_CHECK=PASS
>> "%EVIDENCE%\FULL_LOG.txt" echo THEOREM_AXIOM_AUDIT=PASS_NO_SORRYAX_OR_OFREDUCEBOOL
>> "%EVIDENCE%\FULL_LOG.txt" echo STATUS=A_TIER_CANDIDATE_PENDING_AXIOM_LIST_REVIEW
>> "%EVIDENCE%\FULL_LOG.txt" echo GOODWORKFLOWFRONTIER::%TARGET%::RUN=PASS
exit /b 0

:compile
set "MOD=%~1"
set "IDX=%~2"
echo COMPILE=%MOD%
"%LEAN_EXE%" -j 16 -o "%OUT%\%MOD%.olean" "%BASE_DIR%%MOD%.lean" > "%EVIDENCE%\%IDX%_%MOD%.log" 2>&1
set "RC=!ERRORLEVEL!"
type "%EVIDENCE%\%IDX%_%MOD%.log" >> "%EVIDENCE%\FULL_LOG.txt"
if not "!RC!"=="0" (
  type "%EVIDENCE%\%IDX%_%MOD%.log"
  echo COMPILE_%MOD%=FAIL
  >> "%EVIDENCE%\FULL_LOG.txt" echo COMPILE_%MOD%=FAIL
  exit /b 1
)
echo COMPILE_%MOD%=PASS
>> "%EVIDENCE%\FULL_LOG.txt" echo COMPILE_%MOD%=PASS
exit /b 0
