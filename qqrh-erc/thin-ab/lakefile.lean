import Lake

open Lake DSL

package QQRHThinCheck where
  fixedToolchain := true

/-- Keep the native controller's process group and diagnostic stream. -/
private def runQQRHAction (actionPath : System.FilePath) (extra : Array String := #[]) : IO Unit := do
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

/-- Restore only on probes. Run the offline proof action on the build lease. -/
target qqrhThinAB pkg : Unit := do
  let job : Job Unit ← Job.async do
    -- Let CI choose the cache. Only restore compiled imports on probes.
    -- The fresh action below still requires an actual build-phase lease.
    if (← getNoBuild) then
      runQQRHAction (pkg.dir / "check.sh") #["--probe-imports"]
    buildAction (BuildTrace.nil "QQRH Thin AB") (pkg.buildDir / "thin-ab.trace") do
      runQQRHAction (pkg.dir / "check.sh")
      return ()
  return job
