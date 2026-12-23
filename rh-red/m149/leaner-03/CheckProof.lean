import Conclusion
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Inspect the constants actually reachable in each proof, including their types.
The check uses the native environment and is separate from the theorems. -/
open Lean
namespace M149Check

private partial def visit (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  match env.checked.get.find? n with
  | none => pure ()
  | some info =>
    for dep in info.getUsedConstantsAsSet do
      visit env dep

def closure (env : Environment) (n : Name) : NameSet :=
  ((visit env n).run {}).2

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let targets := #[``M149.Anchored.grid_of_grh, ``M149.dirichlet_of_nonhalting,
    ``M149.blank_iff_grh, ``M149.blank_never_halts]
  let watch := #[``New.grh, ``LFunction_eq_zero_re, ``LFunction_eq_zero_re_of_isPrimitive,
    ``M149.HadamardIdentity, ``M149.PerronEstimates, ``M149.Bounded.cert,
    ``M149.Anchored.grid_of_grh, ``M149.dirichlet_of_nonhalting, ``M149.δ,
    ``M149.blank_iff_comparisons, ``M149.nonhalting_of_dirichlet,
    ``M149Samples.samples_of_grh, ``UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT]
  for target in targets do
    let used := closure env target
    let hits := watch.filter fun n => used.contains n
    logInfo m!"{target} references {hits}"
    let axs ← Lean.collectAxioms target
    logInfo m!"{target} axioms {axs}"
    if axs.contains ``sorryAx then throwError "Incomplete proof {target}"

end M149Check
#print M149.blank_iff_grh
#print M149.nonhalting_of_dirichlet
#print M149.nonhalting
#print M149.blank_never_halts
#print DirichletLZerosOnLine
#print M149.Halts
#print M149.blank
