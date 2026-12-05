import LanglandsAssembly.AHVRPNTFixedTailPolynomialBanachAbel

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTFixedTailPolynomialBanachAbelAudit

open AHVRPNTFixedTailBanachAbel
open AHVRPNTFixedTailBoundaryAbelIdentity
open AHVRPNTFixedTailPolynomialBanachAbel

/-!
# Polynomial-growth Banach Abel audit

This audit exposes the exact generic growth estimate only. No arithmetic
boundary hypothesis or fixed-tail target is asserted.
-/

example
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → E) (C a b : ℝ)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 < b) (hab : a < b)
    (hA : ∀ n : ℕ,
      ‖A n‖ ≤ C * Real.rpow ((n + 2 : ℕ) : ℝ) a)
    (m N : ℕ) :
    ‖weightedIncrementBlock A (boundaryWeight b) m N‖ ≤
      C * polynomialAbelCoefficient a b *
        Real.rpow ((m + 2 : ℕ) : ℝ) (a - b) :=
  norm_boundary_weighted_increment_block_poly_le
    A C a b hC ha hb hab hA m N

#print axioms LanglandsAssembly.AHVRPNTFixedTailPolynomialBanachAbel.polynomialAbelCoefficient_nonneg
#print axioms LanglandsAssembly.AHVRPNTFixedTailPolynomialBanachAbel.norm_boundary_weighted_increment_block_poly_le

end AHVRPNTFixedTailPolynomialBanachAbelAudit
end LanglandsAssembly
