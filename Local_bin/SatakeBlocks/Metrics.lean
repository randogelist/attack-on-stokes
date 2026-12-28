/- Append this file to a self-contained Lean source that imports Mathlib.
   It leaves every source theorem unchanged and reports elaborated proof sizes.
   The final command measures public theorems only. Reachability includes private helpers. -/
namespace LanglandsMetrics
open Lean

/-- Cache the unfolded tree size of each structurally distinct expression. -/
partial def visit (e : Expr) : StateM (ExprStructMap Nat) Nat := do
  if let some n := (← get)[ExprStructEq.mk e]? then return n
  let size ← e.foldlM (fun acc child => do return acc + (← visit child)) (1 : Nat)
  modify fun m => m.insert ⟨e⟩ size
  return size

/-- Stop at every import. Within this source, follow type and value dependencies. -/
partial def collect (env : Environment) (n : Name) : StateM NameSet Unit := do
  if env.isImportedConst n || (← get).contains n then return
  let some info := env.find? n | return
  modify (·.insert n)
  for dep in info.getUsedConstantsAsSet do
    collect env dep

def measure (env : Environment) (info : ConstantInfo) : IO Unit := do
  let root := info.name
  let body := info.value! (allowOpaque := true)
  let consts := body.getUsedConstantsAsSet
  let (tree, dag) := (visit body).run {}
  let deps := ((collect env root).run {}).2
  let mut names := #[]
  let mut trees := 0
  let mut nodes : ExprStructMap Nat := {}
  let mut union : NameSet := {}
  for n in deps do
    let some (.thmInfo th) := env.find? n | continue
    let (size, cache) := (visit th.value).run nodes
    names := names.push n.toString
    trees := trees + size
    nodes := cache
    union := union ++ th.value.getUsedConstantsAsSet
  let columns := [root.toString, toString consts.toList.length, toString dag.size,
    toString tree, toString deps.toList.length, toString names.size, toString union.toList.length,
    toString nodes.size, toString trees, String.intercalate ", " (names.qsort (· < ·)).toList]
  IO.println ("PROOF_METRIC\t" ++ String.intercalate "\t" columns)

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for (n, ci) in env.constants.map₂.toList do
    if ci.isTheorem && !n.isInternalDetail then
      measure env ci

end LanglandsMetrics
