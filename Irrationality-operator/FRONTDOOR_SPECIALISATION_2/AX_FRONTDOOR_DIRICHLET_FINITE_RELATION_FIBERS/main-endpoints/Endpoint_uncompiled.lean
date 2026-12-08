import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.Receiver_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.supplication_05.OptionScalarTransfer_uncompiled

/-!
# AX06: FRONTDOOR finite relation fibers

The original receiver and its three dependency inputs are preserved.
The local proof candidate now derives the receiver through the five
supplications. This is initial source construction, not a native work pass.
-/

noncomputable section
open scoped BigOperators
namespace NumberTheory.FrontdoorSpecialisation2

/-- Initial theorem-backed implementation of AX06. No AX06 premise is used. -/
theorem ax06_native (K : Type*) [Field K] [Algebra K ℂ] :
    AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS K := by
  intro h03 h04 h05 b σ hb hs ht
  exact ax06_option_finite_fibers K
    (ax06_affine_finite_fibers hb hs ht h03 h04 h05)

end NumberTheory.FrontdoorSpecialisation2
