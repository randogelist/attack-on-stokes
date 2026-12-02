@echo off
setlocal EnableExtensions DisableDelayedExpansion

for %%D in ("%~dp0.") do set "PKG=%%~fD"
set "VERSION=FINITE_FOURIER_SHEAR_GLOBAL_REGULARITY_433_v0_1_4_CMD_ONLY_FIX4_construction"
set "TARGET=FINITE_FOURIER_SHEAR_GLOBAL_REGULARITY"
set "EXPECTED_SOURCE=d76edd6947c7afdbcc3b6890bcf39cf5415e79988b9e7f335ac61c44593b9792"
set "EXPECTED_SIGNATURE=1b0d73fd51c7a9df32bba1d39b9919dc93d1fac5a76ae930df80ccc28c10110d"
set "EXPECTED_AUDIT=0d41ee9dbf313ba3fc128b34246cb23b58e38f80363b458e414b9e3cbd22ec6e"
set "EXPECTED_COUNT=12"

set "SOURCE0=%PKG%\%TARGET%.lean"
set "SIG0=%PKG%\Signature.lean"
set "AUD0=%PKG%\Audit.lean"

set "CERT=%SystemRoot%\System32\certutil.exe"
set "FIND=%SystemRoot%\System32\findstr.exe"

if not defined ELAN_HOME set "ELAN_HOME=%USERPROFILE%\.elan"
set "EXE=%ELAN_HOME%\toolchains\leanprover--lean4---v4.33.0\bin\lean.exe"
if defined LEAN_EXE set "EXE=%LEAN_EXE%"

if not exist "%SOURCE0%" goto :source_missing
if not exist "%SIG0%" goto :signature_missing
if not exist "%AUD0%" goto :audit_missing
if not exist "%EXE%" goto :lean_missing

set "RUNROOT=%USERPROFILE%\LeanRuns\%VERSION%"
set "EVROOT=%RUNROOT%\evidence"
if not exist "%EVROOT%\." mkdir "%EVROOT%" 2>nul

:new_ev
set "EV=%EVROOT%\r-%RANDOM%-%RANDOM%-%RANDOM%"
mkdir "%EV%" 2>nul
if errorlevel 1 goto :new_ev
mkdir "%EV%\src" 2>nul
mkdir "%EV%\lib" 2>nul
mkdir "%EV%\logs" 2>nul

echo PACKAGE=%VERSION%
echo MODE=NATIVE_WINDOWS_CMD_ONLY_CACHED_EXTENSION
echo POWERSHELL=NOT_USED
echo NETWORK=NOT_USED
echo EVIDENCE=%EV%

copy /b /y "%SOURCE0%" "%EV%\src\%TARGET%.lean" >nul
if errorlevel 1 goto :copy_fail
copy /b /y "%SIG0%" "%EV%\src\Signature.lean" >nul
if errorlevel 1 goto :copy_fail
copy /b /y "%AUD0%" "%EV%\src\Audit.lean" >nul
if errorlevel 1 goto :copy_fail

set "SOURCE=%EV%\src\%TARGET%.lean"
set "SIG=%EV%\src\Signature.lean"
set "AUD=%EV%\src\Audit.lean"

"%EXE%" --version >"%EV%\logs\lean-version.log" 2>&1
if errorlevel 1 goto :version_fail
type "%EV%\logs\lean-version.log"
"%FIND%" /l /c:"version 4.33.0," "%EV%\logs\lean-version.log" >nul
if errorlevel 1 goto :version_mismatch

call :digest "%SOURCE%"
if errorlevel 1 goto :hash_fail
set "SOURCE_HASH=%DIGEST%"
if /i not "%SOURCE_HASH%"=="%EXPECTED_SOURCE%" goto :source_hash_mismatch

call :digest "%SIG%"
if errorlevel 1 goto :hash_fail
set "SIG_HASH=%DIGEST%"
if /i not "%SIG_HASH%"=="%EXPECTED_SIGNATURE%" goto :signature_hash_mismatch

call :digest "%AUD%"
if errorlevel 1 goto :hash_fail
set "AUD_HASH=%DIGEST%"
if /i not "%AUD_HASH%"=="%EXPECTED_AUDIT%" goto :audit_hash_mismatch

"%FIND%" /n /i /c:"sorry" /c:"admit" /c:"native_decide" /r /c:"^[ ]*axiom[ ]" "%SOURCE%" >"%EV%\logs\forbidden.log" 2>nul
if not errorlevel 1 goto :forbidden

rem -----------------------------------------------------------------
rem Known-good Lean 4.33 Mathlib / transitive library path.
rem -----------------------------------------------------------------
set "LEAN_PATH_FILE=%USERPROFILE%\LeanRuns\HVR_BOREL_ACTUAL_XI_WIDDER_PACKET_433_v0_5_5_CMD_ONLY_FIX5_construction\evidence\r-27698-12680-30839\lean-path.txt"
set "BASE_LEAN_PATH="
if exist "%LEAN_PATH_FILE%" (
  for /f "usebackq tokens=1,* delims==" %%A in ("%LEAN_PATH_FILE%") do if /i "%%A"=="LEAN_PATH" set "BASE_LEAN_PATH=%%B"
  echo CACHE_SOURCE=%LEAN_PATH_FILE%
)

if not defined BASE_LEAN_PATH if exist "%USERPROFILE%\Downloads\C_SEARCH_LEAN_VERIFY_ACTUAL_XI_433_v0_1_0\_build\lib\lean\Mathlib.olean" (
  set "BASE_LEAN_PATH=%USERPROFILE%\Downloads\C_SEARCH_LEAN_VERIFY_ACTUAL_XI_433_v0_1_0\_build\lib\lean"
  echo CACHE_SOURCE=C_SEARCH_LEAN_VERIFY_ACTUAL_XI_433_v0_1_0
)

if not defined BASE_LEAN_PATH goto :mathlib_missing

rem -----------------------------------------------------------------
rem Locate already-built ConcreteABCDUnifiedClosure.lean object.
rem Arg1 may be a package/evidence/cache directory.
rem -----------------------------------------------------------------
set "BASELIB="
if not "%~1"=="" call :find_base "%~f1"

if not defined BASELIB (
  set "KNOWNB=%USERPROFILE%\Downloads\COND_FEFF_B_OBSTRUCT_433_FIX5"
  if exist "%KNOWNB%\." call :find_base "%KNOWNB%"
)

if not defined BASELIB (
  set "KNOWNB=%USERPROFILE%\Downloads\FEF_NSE_ABCD_A_TIER_UNIFIED_CLOSURE_LEAN"
  if exist "%KNOWNB%\." call :find_base "%KNOWNB%"
)

if not defined BASELIB if exist "%USERPROFILE%\LeanRuns\COND_FEFF_B_OBSTRUCT_433_FIX5\." (
  call :find_base "%USERPROFILE%\LeanRuns\COND_FEFF_B_OBSTRUCT_433_FIX5"
)

if not defined BASELIB if exist "%USERPROFILE%\Downloads\." (
  for /f "delims=" %%F in ('where /r "%USERPROFILE%\Downloads" ConcreteABCDUnifiedClosure.olean 2^>nul') do if not defined BASELIB set "BASELIB=%%~dpF"
)

if not defined BASELIB if exist "%USERPROFILE%\LeanRuns\." (
  for /f "delims=" %%F in ('where /r "%USERPROFILE%\LeanRuns" ConcreteABCDUnifiedClosure.olean 2^>nul') do if not defined BASELIB set "BASELIB=%%~dpF"
)

if not defined BASELIB goto :base_missing
echo CONCRETE_NSE_BASE=%BASELIB%

set "LEAN_PATH=%BASELIB%;%BASE_LEAN_PATH%"
>"%EV%\lean-path.txt" echo LEAN_PATH=%LEAN_PATH%

echo COMPILE_TARGET=%TARGET%.lean
pushd "%EV%\src"
if errorlevel 1 goto :compile_fail
"%EXE%" -j4 -o "%EV%\lib\%TARGET%.olean" "%TARGET%.lean" >"%EV%\logs\run-build.log" 2>&1
set "RC=%ERRORLEVEL%"
popd
if not "%RC%"=="0" goto :compile_fail
if not exist "%EV%\lib\%TARGET%.olean" goto :compile_fail
echo COMPILE=PASS

set "LEAN_PATH=%EV%\lib;%LEAN_PATH%"

pushd "%EV%\src"
if errorlevel 1 goto :signature_fail
"%EXE%" -j4 Signature.lean >"%EV%\logs\run-signature.log" 2>&1
set "RC=%ERRORLEVEL%"
popd
if not "%RC%"=="0" goto :signature_fail
type "%EV%\logs\run-signature.log"
"%FIND%" /l /c:"sorryAx" "%EV%\logs\run-signature.log" >nul
if not errorlevel 1 goto :sorry_detected
echo SIGNATURE_CHECK=PASS

pushd "%EV%\src"
if errorlevel 1 goto :audit_fail
"%EXE%" -j4 Audit.lean >"%EV%\logs\run-audit.log" 2>&1
set "RC=%ERRORLEVEL%"
popd
if not "%RC%"=="0" goto :audit_fail
type "%EV%\logs\run-audit.log"

"%FIND%" /l /c:"sorryAx" "%EV%\logs\run-audit.log" >nul
if not errorlevel 1 goto :sorry_detected

set "COUNT=0"
call :audit_presence "FiniteFourierShear.profile_hasDerivAt_space"
if errorlevel 1 goto :audit_fail
call :audit_presence "FiniteFourierShear.slope_hasDerivAt_space"
if errorlevel 1 goto :audit_fail
call :audit_presence "FiniteFourierShear.profile_hasDerivAt_time"
if errorlevel 1 goto :audit_fail
call :audit_presence "FiniteFourierShear.velocity_smooth"
if errorlevel 1 goto :audit_fail
call :audit_presence "FiniteFourierShear.convection_zero"
if errorlevel 1 goto :audit_fail
call :audit_presence "FiniteFourierShear.divergence_zero"
if errorlevel 1 goto :audit_fail
call :audit_presence "FiniteFourierShear.momentum"
if errorlevel 1 goto :audit_fail
call :audit_presence "FiniteFourierShear.datum_admissible"
if errorlevel 1 goto :audit_fail
call :audit_presence "FiniteFourierShear.global_solution"
if errorlevel 1 goto :audit_fail
call :audit_presence "FiniteFourierShear.has_global_solution"
if errorlevel 1 goto :audit_fail
call :audit_presence "FiniteFourierShear.FINITE_FOURIER_SHEAR_GLOBAL_REGULARITY"
if errorlevel 1 goto :audit_fail
call :audit_presence "FiniteFourierShear.datum_mem_class"
if errorlevel 1 goto :audit_fail

if not "%COUNT%"=="%EXPECTED_COUNT%" goto :audit_fail

call :sanitize_audit
if errorlevel 1 goto :audit_fail

echo THEOREM_AXIOM_AUDIT=STANDARD_ONLY

>"%EV%\result.txt" echo RUN=PASS
>>"%EV%\result.txt" echo LEAN=4.33.0
>>"%EV%\result.txt" echo PACKAGE=%VERSION%
>>"%EV%\result.txt" echo SOURCE_SHA256=%SOURCE_HASH%
>>"%EV%\result.txt" echo SIGNATURE_SHA256=%SIG_HASH%
>>"%EV%\result.txt" echo AUDIT_SHA256=%AUD_HASH%
>>"%EV%\result.txt" echo COMPILE=PASS
>>"%EV%\result.txt" echo SIGNATURE_CHECK=PASS
>>"%EV%\result.txt" echo THEOREM=FiniteFourierShear.FINITE_FOURIER_SHEAR_GLOBAL_REGULARITY
>>"%EV%\result.txt" echo THEOREM_AXIOM_AUDITS=%COUNT%
>>"%EV%\result.txt" echo THEOREM_AXIOM_AUDIT=STANDARD_ONLY
>>"%EV%\result.txt" echo ROOT_AXIOMS=propext,Classical.choice,Quot.sound
>>"%EV%\result.txt" echo CLASS=FINITE_FOURIER_SHEAR_ARBITRARY_AMPLITUDE
>>"%EV%\result.txt" echo SMALLNESS_PREMISE=NONE
>>"%EV%\result.txt" echo PHYSICAL_NSE_SEMANTICS=Fefferman.ConcreteReal.realAnalysis
>>"%EV%\result.txt" echo NEXT_EXTENSION=SMOOTH_SHEAR_THEN_H12_SHEAR
>>"%EV%\result.txt" echo FIX2=RUNNER_CONTROL_FLOW_REBUILT
>>"%EV%\result.txt" echo FIX3=LOCAL_SOURCE_ELABORATION_REPAIRS
>>"%EV%\result.txt" echo FIX4=CANONICAL_DECAY_AND_EXPLICIT_CONVECTION_REWRITE
>>"%EV%\result.txt" echo GOODWORKFLOWFRONTIER::%VERSION%::FINAL=FINITE_FOURIER_SHEAR_REGULARITY_AUDIT_PASS
type "%EV%\result.txt"
echo EVIDENCE=%EV%
endlocal & exit /b 0

:find_base
set "SEARCHROOT=%~1"
if not exist "%SEARCHROOT%\." exit /b 0
for /f "delims=" %%F in ('where /r "%SEARCHROOT%" ConcreteABCDUnifiedClosure.olean 2^>nul') do if not defined BASELIB set "BASELIB=%%~dpF"
exit /b 0

:digest
set "DIGEST="
"%CERT%" -hashfile "%~1" SHA256 >"%EV%\hash.tmp" 2>&1
if errorlevel 1 exit /b 1
"%FIND%" /r /i /x /c:"[0-9a-f][0-9a-f ]*" "%EV%\hash.tmp" >"%EV%\hashhex.tmp"
if errorlevel 1 exit /b 1
for /f "usebackq delims=" %%H in ("%EV%\hashhex.tmp") do set "DIGEST=%%H"
if not defined DIGEST exit /b 1
set "DIGEST=%DIGEST: =%"
if "%DIGEST:~63,1%"=="" exit /b 1
if not "%DIGEST:~64,1%"=="" exit /b 1
exit /b 0

:audit_presence
set "THM=%~1"
set "REPORTS=0"
for /f "usebackq delims=" %%L in ("%EV%\logs\run-audit.log") do (
  echo %%L | "%FIND%" /l /c:"'%THM%' depends on axioms:" >nul
  if not errorlevel 1 set /a REPORTS+=1 >nul
  echo %%L | "%FIND%" /l /c:"'%THM%' does not depend on any axioms" >nul
  if not errorlevel 1 set /a REPORTS+=1 >nul
)
if not "%REPORTS%"=="1" exit /b 1
set /a COUNT+=1 >nul
echo AXIOM_AUDIT_PASS=[%THM%]
exit /b 0

:sanitize_audit
setlocal EnableDelayedExpansion
set "BAD="
for /f "usebackq delims=" %%L in ("%EV%\logs\run-audit.log") do (
  set "LINE=%%L"
  set "LINE=!LINE:FiniteFourierShear.profile_hasDerivAt_space=!"
  set "LINE=!LINE:FiniteFourierShear.slope_hasDerivAt_space=!"
  set "LINE=!LINE:FiniteFourierShear.profile_hasDerivAt_time=!"
  set "LINE=!LINE:FiniteFourierShear.velocity_smooth=!"
  set "LINE=!LINE:FiniteFourierShear.convection_zero=!"
  set "LINE=!LINE:FiniteFourierShear.divergence_zero=!"
  set "LINE=!LINE:FiniteFourierShear.momentum=!"
  set "LINE=!LINE:FiniteFourierShear.datum_admissible=!"
  set "LINE=!LINE:FiniteFourierShear.global_solution=!"
  set "LINE=!LINE:FiniteFourierShear.has_global_solution=!"
  set "LINE=!LINE:FiniteFourierShear.FINITE_FOURIER_SHEAR_GLOBAL_REGULARITY=!"
  set "LINE=!LINE:FiniteFourierShear.datum_mem_class=!"
  set "LINE=!LINE:propext=!"
  set "LINE=!LINE:Classical.choice=!"
  set "LINE=!LINE:Quot.sound=!"
  set "LINE=!LINE:does not depend on any axioms=!"
  set "LINE=!LINE:depends on axioms:=!"
  set "LINE=!LINE:[=!"
  set "LINE=!LINE:]=!"
  set "LINE=!LINE:,=!"
  set "LINE=!LINE:'=!"
  set "LINE=!LINE: =!"
  if defined LINE set "BAD=1"
)
if defined BAD (
  endlocal & exit /b 1
)
endlocal & exit /b 0

:source_missing
echo RUN=FAIL
echo REASON=SOURCE_MISSING
exit /b 2

:signature_missing
echo RUN=FAIL
echo REASON=SIGNATURE_MISSING
exit /b 2

:audit_missing
echo RUN=FAIL
echo REASON=AUDIT_MISSING
exit /b 2

:lean_missing
echo RUN=FAIL
echo REASON=LEAN_4_33_0_NOT_FOUND
exit /b 2

:copy_fail
echo RUN=FAIL
echo REASON=EVIDENCE_COPY_FAILED
echo EVIDENCE=%EV%
exit /b 2

:version_fail
echo RUN=FAIL
echo REASON=LEAN_VERSION_PROBE_FAILED
echo EVIDENCE=%EV%
exit /b 2

:version_mismatch
echo RUN=FAIL
echo REASON=LEAN_VERSION_MISMATCH
echo EVIDENCE=%EV%
exit /b 2

:hash_fail
echo RUN=FAIL
echo REASON=HASH_FAILED
echo EVIDENCE=%EV%
exit /b 2

:source_hash_mismatch
echo RUN=FAIL
echo REASON=SOURCE_HASH_MISMATCH
echo EVIDENCE=%EV%
exit /b 2

:signature_hash_mismatch
echo RUN=FAIL
echo REASON=SIGNATURE_HASH_MISMATCH
echo EVIDENCE=%EV%
exit /b 2

:audit_hash_mismatch
echo RUN=FAIL
echo REASON=AUDIT_HASH_MISMATCH
echo EVIDENCE=%EV%
exit /b 2

:forbidden
echo RUN=FAIL
echo REASON=FORBIDDEN_SOURCE_TOKEN
type "%EV%\logs\forbidden.log"
echo EVIDENCE=%EV%
exit /b 2

:mathlib_missing
echo RUN=FAIL
echo REASON=CACHED_MATHLIB_NOT_FOUND
echo EVIDENCE=%EV%
exit /b 2

:base_missing
echo RUN=FAIL
echo REASON=CONCRETE_ABCD_BASE_NOT_FOUND
echo HINT=Pass the COND_FEFF_B_OBSTRUCT package/evidence/cache root as argument 1.
echo EVIDENCE=%EV%
exit /b 2

:compile_fail
echo RUN=FAIL
echo REASON=COMPILE_FAILED
if exist "%EV%\logs\run-build.log" type "%EV%\logs\run-build.log"
echo EVIDENCE=%EV%
exit /b 2

:signature_fail
echo RUN=FAIL
echo REASON=SIGNATURE_CHECK_FAILED
if exist "%EV%\logs\run-signature.log" type "%EV%\logs\run-signature.log"
echo EVIDENCE=%EV%
exit /b 2

:audit_fail
echo RUN=FAIL
echo REASON=THEOREM_AXIOM_AUDIT_FAILED
if exist "%EV%\logs\run-audit.log" type "%EV%\logs\run-audit.log"
echo EVIDENCE=%EV%
exit /b 2

:sorry_detected
echo RUN=FAIL
echo REASON=SORRYAX_DETECTED
echo EVIDENCE=%EV%
exit /b 2
