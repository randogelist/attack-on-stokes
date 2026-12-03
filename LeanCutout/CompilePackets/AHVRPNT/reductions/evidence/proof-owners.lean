import AHVRPNTChecks
import AHVRPNTChecks.PriorityBase
import Lean

open Lean System

private def proofOwnerModuleNames (env : Environment) : IO (Std.HashSet Name) := do
  let manifest ← IO.ofExcept (Json.parse (← IO.FS.readFile "lake-manifest.json"))
  let deps ← IO.ofExcept (manifest.getObjValAs? (Array Json) "packages")
  let mut dirs : Array FilePath := #[".lake/build/lib/lean"]
  for dep in deps do
    if (← IO.ofExcept (dep.getObjValAs? String "type")) == "path" then
      let dir ← IO.ofExcept (dep.getObjValAs? String "dir")
      dirs := dirs.push (FilePath.mk dir / ".lake/build/lib/lean")
  let mut localMods : Std.HashSet Name := {}
  for modName in env.header.moduleNames do
    let file := (modName.toString.replace "." "/") ++ ".olean"
    if ← dirs.anyM (fun dir => (dir / file).pathExists) then
      localMods := localMods.insert modName
  return localMods

private def proofOwners (env : Environment) (localMods : Std.HashSet Name)
    (root : Name) : IO (Array String) := do
  let mut todo := #[root]
  let mut seen : Std.HashSet Name := {}
  let mut owners : Std.HashSet Name := {}
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some i := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[i]!
    if !localMods.contains modName then continue
    let some info := env.find? n | throw (IO.userError s!"Missing declaration {n}")
    owners := owners.insert modName
    for used in info.getUsedConstantsAsSet do
      todo := todo.push used
  if owners.isEmpty then throw (IO.userError s!"No local owners for {root}")
  return (owners.toArray.map Name.toString).qsort (fun a b => a < b)

run_cmd do
  let env ← getEnv
  let localMods ← proofOwnerModuleNames env
  let register ← IO.ofExcept (Json.parse (← IO.FS.readFile "endpoints.json"))
  let entries ← IO.ofExcept (register.getObjValAs? (Array Json) "endpoints")
  let mut roots := #[]
  for entry in entries do
    let selector ← IO.ofExcept (entry.getObjValAs? String "id")
    let decl ← IO.ofExcept (entry.getObjValAs? String "declaration")
    roots := roots.push (selector, decl.toName)
  roots := roots.push ("PriorityBase", ``PriorityBase.AHVRPNT.principal_reconstruction)
  IO.println "selector\towner_referenced_by_compiled_declaration"
  for (selector, root) in roots do
    for owner in (← proofOwners env localMods root) do
      IO.println (selector ++ "\t" ++ owner)
