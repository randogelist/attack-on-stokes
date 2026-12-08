import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.Worker02SupportWorkCheck_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.supplication_03.Worker02LateDominance_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.ConditionalMain_uncompiled

/-! Independent AX06 bridge candidate built through all three local donors.
No upstream proof-bearing candidate is imported. The frozen receiver still
takes its original AX03 output, AX04, and AX05 as ordinary arguments. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

theorem ax06_worker02_receiver (K : Type*) [Field K] [Algebra K ℂ] :
    AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS K :=
  ax06_of_subaxioms K
    (fun h04 _ => ax06_worker02_sa01_of_summable h04.summable)
    ax06_worker02_sa02_provider
    (ax06_worker02_sa03_native K)

#print axioms ax06_worker02_receiver

end NumberTheory.FrontdoorSpecialisation2
