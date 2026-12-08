import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.Receiver_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.supplication_05.OptionScalarTransfer_uncompiled

/-!
# AX06: preserved initial analytic proof route

The original five-supplication construction is retained separately.
The public ax06_native declaration now selects the isolated donor route.
This historical alternative remains a proof candidate, not native evidence.
-/

noncomputable section
open scoped BigOperators
namespace NumberTheory.FrontdoorSpecialisation2

/-- Preserved initial theorem-backed implementation of AX06. -/
theorem ax06_native_initial_candidate (K : Type*) [Field K] [Algebra K ℂ] :
    AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS K := by
  intro h03 h04 h05 b σ hb hs ht
  exact ax06_option_finite_fibers K
    (ax06_affine_finite_fibers hb hs ht h03 h04 h05)

end NumberTheory.FrontdoorSpecialisation2
