import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.Subspine_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.supplication_03.DirichletShiftExpansion_uncompiled
import Mathlib.Analysis.Complex.Norm

/-! Independent worker-02 AX04 donor, reusing the existing AX03 analytic
supplications. The exact AX04 contract and three local sub-axioms are
unchanged. No import of the AX04 owner's proof-bearing candidates, the
AX03 capstone, or any other unresolved research provider. -/

noncomputable section

open scoped BigOperators LSeries.notation
namespace NumberTheory.FrontdoorSpecialisation2

/-- AX04.01 is the same zero-padded cubic sum already proved in AX03. -/
theorem ax04_worker02_cubic_native : AX04_CubicMajorant := by
  simpa only [AX04_CubicMajorant, ax03Cubic] using ax03_cubic_hasSum

/-- AX04.02 is the actual LSeries term bound, obtained from AX03's exact
term identity and norm comparison. The zero index is already included. -/
theorem ax04_worker02_inner_native : AX04_InnerComparison := by
  intro i r n
  rw [ax03_shift_term]
  exact ax03_shift_term_norm_le i r n

/-- AX04.03 is the literal complex-to-real norm of the digit multiplier. -/
theorem ax04_worker02_digit_native : AX04_DigitNorm := by
  intro b σ c i j
  simp only [dirichletLTerm, norm_mul, norm_div, Complex.norm_natCast,
    NumberTheory.Frontdoor.variableTerm]

/-- Supply the exact AX04 receiver through its existing conditional subspine.
No research or mathematical premise remains. -/
theorem ax04_worker02_native : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY :=
  ax04_of_subaxioms ax04_worker02_cubic_native ax04_worker02_inner_native
    ax04_worker02_digit_native

#print axioms ax04_worker02_cubic_native
#print axioms ax04_worker02_inner_native
#print axioms ax04_worker02_digit_native
#print axioms ax04_worker02_native

end NumberTheory.FrontdoorSpecialisation2
