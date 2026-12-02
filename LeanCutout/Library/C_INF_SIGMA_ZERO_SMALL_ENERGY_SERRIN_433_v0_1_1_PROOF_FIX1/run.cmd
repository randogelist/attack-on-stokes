@echo off
setlocal EnableExtensions DisableDelayedExpansion
echo STAGE=CMD_ENTER
set "CINF_CLASS_PS=%SystemRoot%\System32\WindowsPowerShell\v1.0\powershell.exe"
if exist "%SystemRoot%\Sysnative\WindowsPowerShell\v1.0\powershell.exe" set "CINF_CLASS_PS=%SystemRoot%\Sysnative\WindowsPowerShell\v1.0\powershell.exe"
if not exist "%CINF_CLASS_PS%" (
  echo RUN=FAIL
  echo FAILURE_STAGE=POWERSHELL_RESOLVE
  echo REASON=Native Windows PowerShell executable missing.
  exit /b 10
)
if not exist "%~dp0support\run.ps1" (
  echo RUN=FAIL
  echo FAILURE_STAGE=RUNNER_RESOLVE
  echo REASON=Extract the complete ZIP before executing run.cmd.
  exit /b 11
)
echo STAGE=POWERSHELL_LAUNCH
if "%~1"=="" (
  "%CINF_CLASS_PS%" -NoLogo -NoProfile -ExecutionPolicy Bypass -File "%~dp0support\run.ps1"
) else (
  "%CINF_CLASS_PS%" -NoLogo -NoProfile -ExecutionPolicy Bypass -File "%~dp0support\run.ps1" -MathlibProject "%~1"
)
set "CINF_CLASS_EXIT=%ERRORLEVEL%"
echo POWERSHELL_EXIT=%CINF_CLASS_EXIT%
exit /b %CINF_CLASS_EXIT%
