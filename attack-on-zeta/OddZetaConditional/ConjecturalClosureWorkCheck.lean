import OddZetaConditional.ConjectureZetaOddProjectAttachmentsWorkCheck
import OddZetaConditional.ConjecturalClosureCore
import OddZetaConditional.ConjecturalClosureSpectral
import OddZetaConditional.ConjecturalClosureProject
import OddZetaConditional.ConjecturalClosureHVR
import OddZetaConditional.ConjecturalClosureAdmitted

/-!
# Native work check for the conjectural odd-zeta closure chain

This single target includes the repaired preceding attachment batch and
the new conditional core, spectral, project, historical-HVR, and explicitly
admitted layers. The three closed examples below have the actual all-odd
irrationality type; their research-axiom dependencies are printed separately.

The bounded reports distinguish generic theorems with explicit hypotheses
from the selected opt-in closures. A successful native work check validates
these conditional derivations; it does not prove the research axioms.

PREPARED_SOURCE: execute only on an explicitly assigned native E worker.
No local Lean/Lake/kernel execution is authorized by preparing this file.
-/

set_option autoImplicit false

namespace AttackOnZeta.ConjecturalClosureWorkCheck

open LanglandsAssembly.PoissonLelongTopLevel

/-! ## Explicit actual-goal types for the three closed project routes -/

example : ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  ConjecturalClosureAdmitted.ALL_ODD_ZETA_FROM_QQRH_PROJECT_AXIOM

example : ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  ConjecturalClosureAdmitted.ALL_ODD_ZETA_FROM_HVR_PROJECT_AXIOMS

example : ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  ConjecturalClosureAdmitted.ALL_ODD_ZETA_FROM_SHARP_AHVRPNT_PROJECT_AXIOM

/-! ## Typed goal equivalences: the canonical anchor and actual project nodes -/

example
    (hcomplete : ConjecturalClosureCore.IrrationalityToCanonicalAdmission) :
    (∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k)) ↔ CONJECTURE_ZETA_ODD :=
  ConjecturalClosureCore.ALL_ODD_ZETA_IRRATIONAL_IFF_CONJECTURE_ZETA_ODD hcomplete

example :
    CONJECTURE_ZETA_ODD ↔ (∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k)) :=
  ConjecturalClosureAdmitted.GOAL_IFF_CONJECTURE_ZETA_ODD.symm

example :
    (∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k)) ↔ _root_.RiemannHypothesis :=
  ConjecturalClosureAdmitted.GOAL_IFF_RH

example :
    (∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k)) ↔
      GlobalConservation ConjecturalClosureAdmitted.selectedMaster.plsi :=
  ConjecturalClosureAdmitted.GOAL_IFF_MASTER_PLSI

example :
    (∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k)) ↔
      LanglandsAssembly.AHVRPNTSharpCutoff.AHVRPNT_UNCONDITIONAL :=
  ConjecturalClosureAdmitted.GOAL_IFF_SHARP_AHVRPNT

/-! ## Generic receivers: research bridges remain theorem arguments -/

#print axioms AttackOnZeta.ConjecturalClosureCore.ALL_ODD_ZETA_IRRATIONAL_IFF_CONJECTURE_ZETA_ODD
#print axioms AttackOnZeta.ConjecturalClosureCore.CONJECTURAL_GOAL_CHAIN
#print axioms AttackOnZeta.ConjecturalClosureSpectral.ALL_ODD_ZETA_IRRATIONAL_IFF_BUDGETED_DONOR_DEFECT_NULL
#print axioms AttackOnZeta.ConjecturalClosureProject.GOAL_PROJECT_MASTER_CHAIN
#print axioms AttackOnZeta.ConjecturalClosureHVR.ALL_ODD_ZETA_IRRATIONAL_OF_NATIVE_ENDPOINT_BATCH

/-! ## Selected closed routes and their distinct actual dependency sets -/

#print axioms AttackOnZeta.ConjecturalClosureAdmitted.CONJECTURE_ZETA_ODD_FROM_QQRH_PROJECT_AXIOM
#print axioms AttackOnZeta.ConjecturalClosureAdmitted.ALL_ODD_ZETA_FROM_QQRH_PROJECT_AXIOM
#print axioms AttackOnZeta.ConjecturalClosureAdmitted.ALL_ODD_ZETA_FROM_HVR_PROJECT_AXIOMS
#print axioms AttackOnZeta.ConjecturalClosureAdmitted.ALL_ODD_ZETA_FROM_SHARP_AHVRPNT_PROJECT_AXIOM
#print axioms AttackOnZeta.ConjecturalClosureAdmitted.GOAL_IFF_RH
#print axioms AttackOnZeta.ConjecturalClosureAdmitted.GOAL_IFF_MASTER_PLSI
#print axioms AttackOnZeta.ConjecturalClosureAdmitted.GOAL_IFF_SHARP_AHVRPNT

/-! ## Selected thirteen-edge chain and the retained master conjunctions -/

#print axioms AttackOnZeta.ConjecturalClosureAdmitted.CONJECTURIZED_PROJECT_CHAIN
#print axioms AttackOnZeta.ConjecturalClosureAdmitted.GOAL_MASTER_L2_HARDY_GRAM_JENSEN_ATLAS
#print axioms AttackOnZeta.ConjecturalClosureAdmitted.GOAL_IFF_MASTER_GRAND_AND_RAMANUJAN
#print axioms AttackOnZeta.ConjecturalClosureAdmitted.GOAL_IFF_MASTER_GRAND_AND_UNIVERSAL

end AttackOnZeta.ConjecturalClosureWorkCheck
