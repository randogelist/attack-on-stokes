@echo off
setlocal EnableExtensions EnableDelayedExpansion
echo NSE_NOH_N02_v0_1_1_LAUNCHER=STARTED
echo COMMAND_SHELL=CMD_ONLY
echo POWERSHELL=NOT_INVOKED
set "PACKAGE_DIR=%~dp0"
set "SOURCE_DIR=%USERPROFILE%\Downloads\NSE_NOH_CACHED_FIX16"
set "CACHE_ROOT=%USERPROFILE%\lean-native\awpi_phi_rh_lean_sieved_v0_1_1"
set "TOOLCHAIN=%USERPROFILE%\.elan\toolchains\leanprover--lean4---v4.33.0"
set "LEAN_EXE=%TOOLCHAIN%\bin\lean.exe"
set "MATHLIB=%CACHE_ROOT%\.lake\packages\mathlib\.lake\build\lib\lean"
set "THREADS=16"
if not exist "%SOURCE_DIR%\NSE_NOH.lean" (
  echo RUN=FAIL: ORIGINAL_FIX16_SOURCE_MISSING
  echo EXPECTED=%SOURCE_DIR%\NSE_NOH.lean
  exit /b 11
)
if not exist "%LEAN_EXE%" (
  echo RUN=FAIL: LEAN_433_COMPILER_MISSING
  echo EXPECTED=%LEAN_EXE%
  exit /b 12
)
if not exist "%MATHLIB%\Mathlib.olean" (
  echo RUN=FAIL: MATHLIB_OLEAN_MISSING
  echo EXPECTED=%MATHLIB%\Mathlib.olean
  exit /b 13
)
if not exist "%TOOLCHAIN%\lib\lean" (
  echo RUN=FAIL: LEAN_CORE_LIBRARY_MISSING
  exit /b 14
)
set "BUILD_DIR=%TEMP%\NSE_NOH_N02_v011_%RANDOM%_%RANDOM%"
echo BUILD_DIR_REQUESTED=!BUILD_DIR!
mkdir "!BUILD_DIR!" 2>nul
if errorlevel 1 (
  echo RUN=FAIL: BUILD_DIR_CREATE_DENIED
  echo DIRECTORY=!BUILD_DIR!
  exit /b 15
)
set "LEAN_PATH=!BUILD_DIR!"
if exist "%CACHE_ROOT%\.lake\build\lib\lean" set "LEAN_PATH=!LEAN_PATH!;%CACHE_ROOT%\.lake\build\lib\lean"
for /d %%D in ("%CACHE_ROOT%\.lake\packages\*") do (
  if exist "%%~fD\.lake\build\lib\lean" set "LEAN_PATH=!LEAN_PATH!;%%~fD\.lake\build\lib\lean"
)
set "LEAN_PATH=!LEAN_PATH!;%TOOLCHAIN%\lib\lean"
echo PACKAGE=NSE_NOH_N02_A_TIER_CANDIDATE_v0_1_1_FASTCACHE
echo MODE=EXTERNAL_NATIVE_WINDOWS_OFFLINE_CACHE
echo SOURCE_PACKAGE=!SOURCE_DIR!
echo COMPILER=!LEAN_EXE!
echo MATHLIB_CACHE=FOUND
echo MATHLIB_OLEAN_DIR=!MATHLIB!
echo THREADS=!THREADS!
echo DEPENDENCY_UPDATE=NOT_INVOKED
echo CACHE_DOWNLOAD=NOT_INVOKED
echo LAKE=NOT_INVOKED
echo ROOT_STATUS=CONDITIONAL
echo N02_ANALYTIC_FOURIER_BRIDGE=OPEN
echo N02_ALGEBRAIC_SPECTRAL_SPLIT=EXTERNALLY_PASS_FIX1
echo N02_CANONICAL_SPLIT=BUILD_CANDIDATE
echo COMPILER_VERSION_BEGIN
"%LEAN_EXE%" --version
if errorlevel 1 (
  echo RUN=FAIL: COMPILER_VERSION_CHECK_FAILED
  exit /b 16
)
echo COMPILER_VERSION_END
echo MODULE_BUILD=START
call :BuildModule "NSE_NOH"
if errorlevel 1 goto :module_fail
for %%F in ("%SOURCE_DIR%\NSE_NOH*.lean") do (
  call :BuildModule "%%~nF"
  if errorlevel 1 goto :module_fail
)
call :BuildModule "NSE_NOH_N02"
if errorlevel 1 goto :module_fail
call :BuildModule "NSE_NOH_N02_Split"
if errorlevel 1 goto :module_fail
echo MODULE_BUILD=PASS
set "AUDIT_SOURCE=!BUILD_DIR!\NSE_NOH_ExplicitAudit.lean"
set "AUDIT_OUT=!BUILD_DIR!\run-NSE_NOH_ExplicitAudit.out.log"
set "AUDIT_ERR=!BUILD_DIR!\run-NSE_NOH_ExplicitAudit.err.log"
>"!AUDIT_SOURCE!" echo import NSE_NOH
for %%F in ("%SOURCE_DIR%\NSE_NOH*.lean") do (
  if /I not "%%~nF"=="NSE_NOH" >>"!AUDIT_SOURCE!" echo import %%~nF
)
>>"!AUDIT_SOURCE!" echo import NSE_NOH_N02
>>"!AUDIT_SOURCE!" echo import NSE_NOH_N02_Split
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.from_analytic_ports
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.from_geometry_ports
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.GeometricLift.toNOHSolution
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.pointwiseX1Invariant_iff_exists_lift
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.modeEmbedding2_add
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.planarModesAddEquiv
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.x1zero_triad_target
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.n02_restrict_embed
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.n02_embed_injective
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.n02_embed_restrict
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.n02_mode0_complex_ne_zero
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.n02_support_of_mode_derivative_zero
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.n02_mode_derivative_zero_of_support
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.n02_mode_derivative_zero_iff_support
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.n02_coeff_reconstruct
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.n02_coeff_determined_by_planar
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.n02_planar_solenoidal_of_threeD
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.n02_threeD_solenoidal_of_planar
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.n02_divfree_iff_planar_under_support
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.n02_lift_support
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.n02_lift_derivative_zero
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.n02_extract_lift
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.n02_lift_extract
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.n02_lift_injective
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.n02_lift_range_iff
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.n02_extract_join_exact
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.n02_full_spectral_split
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.n02_planar_solenoidal_join
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.n02_full_solenoidal_join
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.n02_energy_join_at
>>"!AUDIT_SOURCE!" echo #print axioms NSE_NOH.n02_energy_join_finset
>>"!AUDIT_SOURCE!" echo #check NSE_NOH.NSE_NOH
echo AXIOM_AUDIT=START
"%LEAN_EXE%" -j %THREADS% "!AUDIT_SOURCE!" 1>"!AUDIT_OUT!" 2>"!AUDIT_ERR!"
if errorlevel 1 (
  echo AXIOM_AUDIT=FAIL: AUDIT_COMPILATION
  call :PrintDiagnostics "!AUDIT_OUT!" "!AUDIT_ERR!"
  goto :failure
)
findstr /I /C:"sorryAx" "!AUDIT_OUT!" >nul 2>nul
if not errorlevel 1 (
  echo AXIOM_AUDIT=FAIL: SORRYAX_PRESENT
  goto :failure
)
set /a AUDIT_COUNT=0
set "AUDIT_UNAPPROVED="
for /f "usebackq tokens=2 delims=[]" %%A in (`findstr /C:"depends on axioms:" "!AUDIT_OUT!"`) do (
  set /a AUDIT_COUNT+=1 >nul
  set "THEOREM_AXIOMS=%%A"
  set "THEOREM_AXIOMS=!THEOREM_AXIOMS:,= !"
  for %%X in (!THEOREM_AXIOMS!) do (
    if /I not "%%X"=="propext" if /I not "%%X"=="Classical.choice" if /I not "%%X"=="Quot.sound" set "AUDIT_UNAPPROVED=%%X"
  )
)
if not "!AUDIT_COUNT!"=="31" (
  echo AXIOM_AUDIT=FAIL: EXPECTED_31_GOT_!AUDIT_COUNT!
  goto :failure
)
if defined AUDIT_UNAPPROVED (
  echo AXIOM_AUDIT=FAIL: UNAPPROVED_!AUDIT_UNAPPROVED!
  goto :failure
)
echo AXIOM_AUDIT=31_DECLARATIONS_STANDARD_ONLY
echo AUDIT_LOG=!AUDIT_OUT!
echo UNCONDITIONAL_NSE_NOH=OPEN
echo RUN=PASS_CONDITIONAL
exit /b 0

:BuildModule
setlocal EnableDelayedExpansion
set "MOD=%~1"
set "SOURCE=!SOURCE_DIR!\!MOD!.lean"
if /I "!MOD!"=="NSE_NOH_N02" set "SOURCE=!PACKAGE_DIR!NSE_NOH_N02.lean"
if /I "!MOD!"=="NSE_NOH_N02_Split" set "SOURCE=!PACKAGE_DIR!NSE_NOH_N02_Split.lean"
set "OLEAN=!BUILD_DIR!\!MOD!.olean"
if exist "!BUILD_DIR!\!MOD!.done" ( endlocal & exit /b 0 )
if exist "!BUILD_DIR!\!MOD!.building" (
  echo RUN=FAIL: CYCLIC_LOCAL_IMPORT_!MOD!
  endlocal & exit /b 40
)
if not exist "!SOURCE!" (
  echo RUN=FAIL: LOCAL_SOURCE_MISSING_!MOD!
  endlocal & exit /b 41
)
>"!BUILD_DIR!\!MOD!.building" echo IN_PROGRESS
for /f "tokens=1,*" %%A in ('findstr /B /C:"import " "!SOURCE!"') do (
  if /I "%%A"=="import" (
    for %%I in (%%B) do (
      if exist "!SOURCE_DIR!\%%I.lean" (
        call :BuildModule "%%I"
        if errorlevel 1 ( endlocal & exit /b 1 )
      )
    )
  )
)
echo COMPILING_MODULE=!MOD!
echo EXPECTED_OLEAN=!OLEAN!
set "RUN_OUT=!BUILD_DIR!\run-!MOD!.out.log"
set "RUN_ERR=!BUILD_DIR!\run-!MOD!.err.log"
"!LEAN_EXE!" -j !THREADS! -o "!OLEAN!" "!SOURCE!" 1>"!RUN_OUT!" 2>"!RUN_ERR!"
set "RC=!errorlevel!"
if not "!RC!"=="0" (
  echo MODULE_!MOD!=FAIL: LEAN_EXIT_!RC!
  call :PrintDiagnostics "!RUN_OUT!" "!RUN_ERR!"
  endlocal & exit /b 1
)
if not exist "!OLEAN!" (
  echo MODULE_!MOD!=FAIL: OLEAN_NOT_EMITTED
  echo EXPECTED=!OLEAN!
  endlocal & exit /b 42
)
>"!BUILD_DIR!\!MOD!.done" echo PASS
del /q "!BUILD_DIR!\!MOD!.building" >nul 2>nul
echo MODULE_!MOD!=PASS
echo MODULE_OLEAN_!MOD!=!OLEAN!
endlocal & exit /b 0

:PrintDiagnostics
setlocal
set "L1=%~1"
set "L2=%~2"
echo COMPILER_ERRORS_BEGIN
if exist "%L1%" findstr /N /I /C:"error:" /C:"error(lean" /C:"unknown module" /C:"exception" "%L1%"
if exist "%L2%" findstr /N /I /C:"error:" /C:"error(lean" /C:"unknown module" /C:"exception" "%L2%"
echo COMPILER_ERRORS_END
echo COMPILER_OUT_LOG=%L1%
echo COMPILER_ERR_LOG=%L2%
endlocal & exit /b 0

:module_fail
echo MODULE_BUILD=FAIL
goto :failure

:failure
echo RUN=FAIL: DRIVER_OR_MODULE_BUILD_FAILED
echo LOG_DIR=!BUILD_DIR!
exit /b 1
