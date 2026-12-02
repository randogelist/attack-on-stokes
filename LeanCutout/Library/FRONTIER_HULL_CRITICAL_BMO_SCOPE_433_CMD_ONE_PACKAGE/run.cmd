@echo off
setlocal EnableExtensions DisableDelayedExpansion
cd /d "%~dp0"

echo CMD_LAUNCHER=START_CRITICAL_BMO_SCOPE_433
echo PACKAGE_DIR=%CD%

set "PSENGINE="
where pwsh.exe >nul 2>&1 && for /f "delims=" %%P in ('where pwsh.exe 2^>nul') do if not defined PSENGINE set "PSENGINE=%%P"
if not defined PSENGINE if exist "%ProgramFiles%\PowerShell\7\pwsh.exe" set "PSENGINE=%ProgramFiles%\PowerShell\7\pwsh.exe"
if not defined PSENGINE if exist "%SystemRoot%\System32\WindowsPowerShell\v1.0\powershell.exe" set "PSENGINE=%SystemRoot%\System32\WindowsPowerShell\v1.0\powershell.exe"

if not defined PSENGINE (
  echo RUN=FAIL
  echo REASON=No PowerShell engine found.
  exit /b 90
)

"%PSENGINE%" -NoLogo -NoProfile -NonInteractive -Command "exit 0" >nul 2>&1
if errorlevel 1 (
  echo RUN=FAIL
  echo REASON=PowerShell engine is unusable: %PSENGINE%
  exit /b 91
)

echo POWERSHELL_ENGINE=%PSENGINE%
echo LIVE_OUTPUT=ENABLED
echo INSTALL_AND_RUN=START
"%PSENGINE%" -NoLogo -NoProfile -NonInteractive -ExecutionPolicy Bypass -File "%~dp0install_and_run.ps1" %*
set "RC=%ERRORLEVEL%"
echo INSTALL_AND_RUN_EXIT=%RC%
if not "%RC%"=="0" (
  echo RUN=FAIL
  exit /b %RC%
)
echo ONE_PACKAGE_RUN=PASS
echo RUN=PASS
exit /b 0
