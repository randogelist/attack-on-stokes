import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.Worker02Receiver_uncompiled

/-! Canonical AX06 native bridge candidate using the isolated donor route.
The theorem supplies all three local sub-axioms; AX03, AX04, AX05 remain
the original antecedents of the AX06 receiver. No new assumptions.
No native pass is claimed by this source. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

theorem ax06_native_from_isolated_providers
    (K : Type*) [Field K] [Algebra K ℂ] :
    AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS K :=
  ax06_worker02_receiver K

end NumberTheory.FrontdoorSpecialisation2
