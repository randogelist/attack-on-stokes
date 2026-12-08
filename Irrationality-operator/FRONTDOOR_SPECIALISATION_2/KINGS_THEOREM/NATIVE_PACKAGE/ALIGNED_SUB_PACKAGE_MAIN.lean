import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.CONDITIONAL_SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_RELATIVE_DIRICHLET_ASYMPTOTIC.CONDITIONAL_SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.CONDITIONAL_SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_COUNTABLE_POLYNOMIAL_FIBERS.CONDITIONAL_SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_UNIFORM_POLYNOMIAL_EXCLUSION.CONDITIONAL_SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_TRANSCENDENCE_DEGREE.CONDITIONAL_SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_FRONTDOOR_TRANSFER.CONDITIONAL_SUB_PACKAGE_MAIN

/-! Stable KX conditional interface. Detailed proof candidates remain separate.
Source preparation is not a native work pass. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- First aligned conditional spine. KX05 is derived, not assumed.
KX03 and KX04 are explicitly conditional bridges. -/
theorem KINGS_THEOREM_ALIGNED_CONDITIONAL_CLOSURE
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hParent : KX07Parent)
    (hAdmission : CoarseCodeAdmission)
    (hSum : FullRangeSummability)
    (hLeading : DirichletShiftLeadingCoefficient)
    (hExtract : RelativeBandExtraction)
    (hIso : KX03IsolationBridge)
    (hCount : KX04CountabilityBridge)
    (hTrdeg : TrdegTransfer K) :
    KINGS_THEOREM_TARGET K := by
  have h₁ : KX01Endpoint := kx01_endpoint_of_conditions hAdmission hSum
  have h₂ : KX02 := kx02_endpoint_of_leading hLeading hExtract
  have h₃ : KX03 := kx03_endpoint_of_bridge h₁ h₂ hIso
  have h₄ : KX04 := kx04_endpoint_of_bridge h₃ hCount
  have h₅ : KX05Endpoint K := kx05_endpoint_of_fibers K h₄
  have h₆ : KX06 K := kx06_endpoint_of_transfer K hTrdeg
  exact kx07_endpoint_of_nodes K hParent h₁ h₅ h₆

end NumberTheory.FrontdoorSpecialisation2.Kings
