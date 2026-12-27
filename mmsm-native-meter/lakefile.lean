import Lake

open Lake DSL

package MMSMNativeMeter where
  fixedToolchain := true

/-- Keep the inspection in the assigned controller process group. -/
private def runInspection (actionPath : System.FilePath) (extra : Array String := #[]) : IO Unit := do
  let child ← IO.Process.spawn {
    cmd := "/bin/bash"
    args := #[actionPath.toString] ++ extra
    stdin := .null
    stdout := .inherit
    stderr := .inherit
  }
  let code ← child.wait
  unless code == 0 do
    throw <| IO.userError s!"{actionPath} exited with code {code}"

/-- Only the inspection may run. Restoration is limited to the caches selected by CI. -/
target mmsmNativeDagERC pkg : Unit := do
  let job : Job Unit ← Job.async do
    let driver := pkg.dir / "measure.sh"
    if (← getNoBuild) then
      runInspection driver #["--probe"]
    buildAction (BuildTrace.nil "MMSM PW r15 dependency graph and export") (pkg.buildDir / "mmsm-native-meter.trace") do
      runInspection driver
      return ()
  return job
