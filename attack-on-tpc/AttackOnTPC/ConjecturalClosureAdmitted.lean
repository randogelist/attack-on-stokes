import AttackOnTPC.ConjecturalClosureProject

set_option autoImplicit false
noncomputable section

open LanglandsAssembly.AHVRPNTSharpCutoff
open AttackOnTPC.ConjecturalClosure

namespace AttackOnTPC.ConjecturalClosure.Admitted

/-!
Conditional work check for the consecutive closure chain.
The two conjectures are independently replaceable project bridges.
The parameterized receiver keeps AHVRPNT visible; the final wrapper
also uses the existing standing AHVRPNT admission.
No unconditional TPC or native certification is asserted by this file.
-/

axiom CONJECTURE_AHVRPNT_TPC_RECONSTRUCTION : PrincipalReconstructionConjecture

axiom CONJECTURE_AHVRPNT_TPC_ORDERED_PROJECT : PrincipalProjectClosureConjecture

theorem AHVRPNT_TO_TPC_THROUGH_CONJECTURED_CHAIN
    (hAHVR : AHVRPNT_UNCONDITIONAL) : TwinPrimeConjecture :=
  TPC_OF_PROJECT_CONJECTURES hAHVR
    CONJECTURE_AHVRPNT_TPC_RECONSTRUCTION
    CONJECTURE_AHVRPNT_TPC_ORDERED_PROJECT

theorem CONJECTURED_PROJECT_EQUIVALENCE_CHAIN
    (hAHVR : AHVRPNT_UNCONDITIONAL) : ProjectClosureChain principalCharacter := by
  have hSharp : SharpReconstruction principalCharacter :=
    hAHVR 1 principalCharacter DirichletCharacter.isPrimitive_one_level_one
  exact PROJECT_CLOSURE_CHAIN principalCharacter hSharp
    (CONJECTURE_AHVRPNT_TPC_RECONSTRUCTION hSharp)

theorem AXIOMATIC_PROJECT_TPC_CLOSURE : TwinPrimeConjecture :=
  AHVRPNT_TO_TPC_THROUGH_CONJECTURED_CHAIN ahvrpntUnconditional

theorem AXIOMATIC_PROJECT_GP_GGH_TPC :
    GPTailFloor ∧ GGHTailSaturation ∧ TwinPrimeConjecture := by
  have hTPC := AXIOMATIC_PROJECT_TPC_CLOSURE
  exact ⟨TPC_IFF_GP_TAIL_FLOOR.mp hTPC,
    TPC_IFF_GGH_TAIL_SATURATION.mp hTPC, hTPC⟩

#print axioms CANONICAL_CLOSURE_CHAIN
#print axioms TPC_IFF_ORDERED_PROJECT
#print axioms AHVRPNT_PROJECT_CLOSURE_CHAIN
#print axioms TPC_OF_PROJECT_CONJECTURES
#print axioms AHVRPNT_TO_TPC_THROUGH_CONJECTURED_CHAIN
#print axioms CONJECTURED_PROJECT_EQUIVALENCE_CHAIN
#print axioms AXIOMATIC_PROJECT_TPC_CLOSURE

end AttackOnTPC.ConjecturalClosure.Admitted
