import Lake

open Lake DSL

package OddZetaInspection where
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
target oddZetaDag pkg : Unit := do
  let job : Job Unit ← Job.async do
    let driver := pkg.dir / "inspect.sh"
    if (← getNoBuild) then
      runInspection driver #["--probe"]
    buildAction (BuildTrace.nil "Joint hypertranscendence DAGs") (pkg.buildDir / "odd-zeta-dag.trace") do
      runInspection driver
      return ()
  return job

/-- Count a single cached theorem in memory. Only the measuring tools may build. -/
target t05FastERC pkg : Unit := do
  let job : Job Unit ← Job.async do
    let driver := pkg.dir / "t05-erc.sh"
    if (← getNoBuild) then
      runInspection driver #["--probe"]
    buildAction (BuildTrace.nil "T05 fast ERC") (pkg.buildDir / "t05-erc.trace") do
      runInspection driver
      return ()
  return job

/-- Count the Zenodo endpoints and supporting theorems independently in memory. Only the measuring tools may build. -/
target zenodoFastERC pkg : Unit := do
  let job : Job Unit ← Job.async do
    let driver := pkg.dir / "zenodo-erc.sh"
    if (← getNoBuild) then
      runInspection driver #["--probe"]
    buildAction (BuildTrace.nil "Zenodo 25423936 fast ERC") (pkg.buildDir / "zenodo-erc.trace") do
      runInspection driver
      return ()
  return job
