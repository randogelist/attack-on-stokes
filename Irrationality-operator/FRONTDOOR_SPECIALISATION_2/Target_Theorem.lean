import FRONTDOOR_SPECIALISATION_2.AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE.SUB_PACKAGE_CLOSURE
import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.«main-endpoints».NativeProvider_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.«main-endpoints».NativeProvider_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.Worker03DirectHandoff_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.NativeMain_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.Worker02Receiver_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_COUNTABLE_RELATION_EXCLUSION.FDSP2Receiver_uncompiled

/-!
# FDSP2 — exact unconditional endpoint chain

All seven local AX propositions have recorded source-bound native work passes.
Use the isolated AX04 worker-03 donor and AX06 worker-02 receiver directly,
rather than the older owner facades. AX01 imports the actual AX02 proof.
The frozen target and the historical conditional capstone are unchanged.

This is prepared source for an exact integrated native work check, not a
claim that the combined import closure has already passed.
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- The frozen FDSP2 target, with no external research-AX hypotheses. -/
theorem FRONTDOOR_DIRICHLET_L_LINEAR_INDEPENDENCE_native
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K] :
    FRONTDOOR_DIRICHLET_L_LINEAR_INDEPENDENCE_TARGET K := by
  have hLeading : DirichletShiftLeadingCoefficient :=
    AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT_native
      AX01_CLOSURE ax02_native.zero
  exact
    FRONTDOOR_SPECIALISATION_2_of_summable_and_finite_fibers
      K ax04_worker03_native.summable
      (ax06_worker02_receiver K hLeading ax04_worker03_native ax05_native)

end NumberTheory.FrontdoorSpecialisation2
