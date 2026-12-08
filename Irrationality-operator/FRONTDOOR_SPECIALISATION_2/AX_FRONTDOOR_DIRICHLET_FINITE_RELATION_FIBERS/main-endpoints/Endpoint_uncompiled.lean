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

/-- AX06: the exact finite-fiber bridge, with unchanged public type. -/
def AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS
    (K : Type*) [Field K] [Algebra K ℂ] : Prop :=
  DirichletShiftLeadingCoefficient →
    AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY →
    AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE →
    ∀ b σ, 2 ≤ b → 0 < σ → σ < 1 →
      DirichletFiniteRelationFibers b σ K

/-- Initial theorem-backed implementation of AX06. No AX06 premise is used. -/
theorem ax06_native (K : Type*) [Field K] [Algebra K ℂ] :
    AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS K := by
  intro h03 h04 h05 b σ hb hs ht
  exact ax06_option_finite_fibers K
    (ax06_affine_finite_fibers hb hs ht h03 h04 h05)

end NumberTheory.FrontdoorSpecialisation2
