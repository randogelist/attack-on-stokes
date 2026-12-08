import FRONTDOOR_SPECIALISATION_2.AX_COUNTABLE_RELATION_EXCLUSION.subspine.ConditionalEndpoint_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_COUNTABLE_RELATION_EXCLUSION.supplication_03.GoodSetIndependence_uncompiled

/-! Public AX07 endpoint. First isolate the conditional assembly, then
supply its three local sub-axioms from the proof-bearing supplications.
The original endpoint name and type are unchanged. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- Discharge the third local sub-axiom with the existing equivalence. -/
theorem ax07_subax_03_native
    (K : Type*) [Field K] [Algebra K ℂ] : AX07_SUBAX_03 K := by
  intro b σ c
  exact ax07_mem_goodSet_iff b σ K c

/-- Recover the original public AX07 endpoint from its local providers. -/
theorem AX_COUNTABLE_RELATION_EXCLUSION_of_endpoint
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K] :
    AX_COUNTABLE_RELATION_EXCLUSION K :=
  AX_COUNTABLE_RELATION_EXCLUSION_of_subaxioms K
    (ax07_subax_01_native K) (ax07_subax_02_native K)
    (ax07_subax_03_native K)

end NumberTheory.FrontdoorSpecialisation2
