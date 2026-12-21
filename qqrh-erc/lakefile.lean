import Lake

open Lake DSL

package QQRHExport where
  fixedToolchain := true

/-- Show the cache receipt before the compact proof starts, even if a
    later step is cancelled. Preserve the supervised process group. -/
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

/-- A fresh export action. Lake's cache probes must never run the meter or
    reuse a previous result. This package imports no mathematical modules. -/
target qqrhERC pkg : Unit := do
  let job : Job Unit ← Job.async do
    -- Let CI choose the cache. Only restore compiled imports on probes.
    -- The fresh action below still requires an actual build-phase lease.
    if (← getNoBuild) then
      runQQRHAction (pkg.dir / "measure.sh") #["--probe-imports"]
    buildAction (BuildTrace.nil "QQRH ERC") (pkg.buildDir / "qqrh-erc.trace") do
      runQQRHAction (pkg.dir / "measure.sh")
      return ()
  return job

/-- Check only the reduced proof against existing compiled imports. -/
target qqrhReduce pkg : Unit := do
  let job : Job Unit ← Job.async do
    buildAction (BuildTrace.nil "QQRH reductions") (pkg.buildDir / "qqrh-reduce.trace") do
      runQQRHAction (pkg.dir / "check-reduction.sh")
      return ()
  return job

/-- Inspect the RH endpoint independently on worker 03 against warm Mathlib. -/
target qqrhInspectRH pkg : Unit := do
  let job : Job Unit ← Job.async do
    if (← getNoBuild) then
      runQQRHAction (pkg.dir / "inspect-rh.sh") #["--probe-imports"]
    buildAction (BuildTrace.nil "QQRH RH inspection") (pkg.buildDir / "qqrh-inspect-rh.trace") do
      runQQRHAction (pkg.dir / "inspect-rh.sh")
      return ()
  return job

/-- Inspect the original Part A/B proof. A miss may produce a source
    inventory only. No mathematical target can be rebuilt here. -/
target qqrhDag04 pkg : Unit := do
  let job : Job Unit ← Job.async do
    let driver := pkg.dir / "dag" / "inspect.sh"
    if (← getNoBuild) then
      runQQRHAction driver #["--probe"]
    buildAction (BuildTrace.nil "QQRH dependency report") (pkg.buildDir / "qqrh-dag04.trace") do
      runQQRHAction driver
      return ()
  return job

/-- Read the original viaPaired proof only from a restored Leaner 2 cache. -/
target viaPairedDag pkg : Unit := do
  let job : Job Unit ← Job.async do
    let driver := pkg.dir / "dag" / "via-paired.sh"
    if (← getNoBuild) then
      runQQRHAction driver #["--probe"]
    buildAction (BuildTrace.nil "viaPaired dependencies") (pkg.buildDir / "via-paired.trace") do
      runQQRHAction driver
      return ()
  return job
