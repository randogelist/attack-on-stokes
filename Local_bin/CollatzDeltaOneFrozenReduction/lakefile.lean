import Lake
import Lean

open Lake DSL System

package FrozenReductionPrep where
  version := v!"1.0.0"
  fixedToolchain := true
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩,
                   ⟨`maxSynthPendingDepth, .ofNat 3⟩]

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "065356127b1dc0016f66b7283ce0ce2c4055aa55"
require FrozenImports from "FrozenImports"

/- Native import view for the five Git locks staged by the E controller.
   Lean's module lookup picks the first directory for a top-level name.
   Level.Five is split between packages, so the view must merge directories.
   Only symbolic links under this request's private build directory are written.
   Repeated cache probes accept identical links but never replace a file. -/
private def linkBatch (dst : FilePath) (files : Array String) : IO Unit := do
  unless files.isEmpty do
    discard <| IO.Process.run {
      cmd := "/usr/bin/ln"
      args := #["-s", "-t", dst.toString, "--"] ++ files
    }

private partial def importTree (src dst : FilePath) : IO Unit := do
  IO.FS.createDirAll dst
  let mut files : Array String := #[]
  for entry in ← src.readDir do
    let name := entry.fileName
    let out := dst / name
    if (← entry.path.symlinkMetadata).type == .dir then
      importTree entry.path out
    else if #[".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig"].any
        (fun suffix => name.endsWith suffix) then
      if ← out.pathExists then
        unless (← IO.FS.realPath out) == (← IO.FS.realPath entry.path) do
          throw <| IO.userError s!"Conflicting native proof imports at {out}"
      else
        files := files.push entry.path.toString
        if files.size == 128 then
          linkBatch dst files
          files := #[]
  linkBatch dst files

private def prepareImports (root : FilePath) : IO Unit := do
  let pkgs := root / ".lake" / "packages"
  let dst := root / "FrozenImports" / ".lake" / "build" / "lib" / "lean"
  let names := #["CollatzInterval", "CollatzFoundation", "CollatzPairs",
                 "CollatzSources", "CollatzVisits"]
  let lib := fun (name : String) => pkgs / name / ".lake" / "build" / "lib" / "lean"
  let mut missing : Array String := #[]
  for name in names do
    unless ← (lib name).isDir do
      missing := missing.push name
  unless ← (lib "CollatzInterval" / "IntervalSolution.olean").pathExists do
    missing := missing.push "CollatzInterval/IntervalSolution.olean"
  unless missing.isEmpty do
    throw <| IO.userError s!"FrozenReduction r1 requires prebuilt E imports at the manifest pins. Missing {missing}"
  for name in names do
    importTree (← IO.FS.realPath (lib name)) dst

-- Check the proof imports before any attempt to build local theorem files.
run_cmd do
  prepareImports (← IO.currentDir)

input_file proofPins where
  path := "lake-manifest.json"
  text := true

lean_lib FrozenDescent where
  srcDir := "vendor"
  globs := #[`FrozenDescent.+]
  needs := #[proofPins]

@[default_target]
lean_lib CollatzDeltaOne where
  globs := #[`CollatzDeltaOne.FrozenReduction.+]
  needs := #[proofPins]
