import Lean

/-! Inspect a named imported theorem. Explicit theorem arguments remain visible
in the adjacent #check output and are separate from axiom dependencies. -/

namespace LeanerEndpointMap
open Lean Elab Command

def auditEndpoint (label : String) (decl : Name) : CommandElabM Unit := do
  let env ← getEnv
  match env.find? decl with
  | some (.thmInfo _) => pure ()
  | _ => throwError "{label} expected an imported theorem named {decl}"
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let deps ← Lean.collectAxioms decl
  logInfo m!"ENDPOINT {label} {decl} AXIOMS {toString deps.toList}"
  for ax in deps do
    unless allowed.contains ax do
      throwError "{label} unexpected axiom {ax} in {decl}"

end LeanerEndpointMap
