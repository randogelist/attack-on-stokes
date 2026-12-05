import FrontierSuper.InputOnly
import Lean.Util.CollectAxioms

/-!
Native work-check for the exact conditional root. All nine research inputs
remain explicit. This check is not a proof of any of the inputs or a final
certification / database admission receipt.
-/
set_option autoImplicit false
open Lean Elab Command
namespace FrontierSuper

/-- Independently spell out the ordinary positive-integer Collatz conclusion,
and require the compiled root to have exactly the selected premise interface
(up to definitional equality). -/
theorem AUDIT_ORDINARY_COLLATZ_SIGNATURE
    (family : CharacterFamily)
    (AX02 : AHVRPNT_CUTOFF projectPrimeStatistic)
    (AX03 : DYADIC_GRH)
    (AX04 : HADAMARD_FROM_DYADIC_GRH)
    (AX05 : HURWITZ_SCALAR_TRANSFER family)
    (AX06 : InverseBasinAmplification)
    (AX07 : BadRenewalPrefixWitness)
    (AX08 : GoodRenewalPrefixCutoff)
    (AX09 : FamilyComplete family)
    (AX10 : FRONTIER_SUPER_COFINAL (J family projectPrimeStatistic)) :
    ∀ n : ℕ, 0 < n → ∃ k : ℕ,
      iter (fun a : ℕ => if a % 2 = 0 then a / 2 else 3 * a + 1) k n = 1 :=
  COLLATZ_FROM_PROJECT_INPUTS family AX02 AX03 AX04 AX05 AX06 AX07 AX08 AX09 AX10

end FrontierSuper

#print axioms FrontierSuper.COLLATZ_FROM_PROJECT_INPUTS
#print axioms FrontierSuper.AUDIT_ORDINARY_COLLATZ_SIGNATURE

/-- Fail the module if a target is not a theorem or uses an axiom outside the
three ordinary Lean foundations. In particular sorryAx and global research
axioms are not accepted. The explicit theorem parameters are not axioms. -/
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name := [
    ``FrontierSuper.COLLATZ_FROM_PROJECT_INPUTS,
    ``FrontierSuper.AUDIT_ORDINARY_COLLATZ_SIGNATURE]
  for target in targets do
    let some (.thmInfo _) := (← getEnv).find? target
      | throwError m!"Expected a theorem: {target}"
    let axioms ← Lean.collectAxioms target
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected transitive axiom in {target}: {axiomName}"
    logInfo m!"FRONTIER_SUPER_AXIOM_ALLOWLIST_PASS {target}: {axioms.toList}"
