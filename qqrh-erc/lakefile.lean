import Lake

open Lake DSL

package QQRHExport where
  fixedToolchain := true

/-- A fresh export action. Lake's cache probes must never run the meter or
    reuse a previous result. This package imports no mathematical modules. -/
target qqrhERC pkg : Unit := do
  let job : Job Unit ← Job.async do
    buildAction (BuildTrace.nil "QQRH ERC") (pkg.buildDir / "qqrh-erc.trace") do
      proc { cmd := "/bin/bash", args := #[(pkg.dir / "measure.sh").toString] }
      return ()
  return job

/-- Check only the reduced proof against existing compiled imports. -/
target qqrhReduce pkg : Unit := do
  let job : Job Unit ← Job.async do
    buildAction (BuildTrace.nil "QQRH reductions") (pkg.buildDir / "qqrh-reduce.trace") do
      proc { cmd := "/bin/bash", args := #[(pkg.dir / "check-reduction.sh").toString] }
      return ()
  return job
