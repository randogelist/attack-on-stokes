import EmporerAllDimensions.DimensionFractal.Spine.Counts
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-!
# Complex scale variable of the ternary counting series

The variable s records resolution. The complex residual dimension of
the original Laguerre basis is a separate parameter. No claim about
a distance zeta function is used.
-/

set_option autoImplicit false
noncomputable section

namespace EmporerAllDimensions.DimensionFractal

open Finset

def scaleFactor (s : ℂ) : ℂ := Complex.exp (-(s * (Real.log 3 : ℂ)))

def denominator (s : ℂ) : ℂ := 1 - 5 * scaleFactor s

theorem grid_series (s : ℂ) (hs : ‖5 * scaleFactor s‖ < 1) :
    HasSum (fun r : ℕ => (cells J r : ℂ) * scaleFactor s ^ r) (denominator s)⁻¹ := by
  simpa only [J_cells, Nat.cast_pow, Nat.cast_ofNat, denominator, mul_pow]
    using (hasSum_geometric_of_norm_lt_one hs)

def momentRate (u v : ℕ) : ℕ := 3^u + 2^u + 3^(u+v)

theorem moment_series (u v : ℕ) (s : ℂ)
    (hs : ‖(momentRate u v : ℂ) * scaleFactor s‖ < 1) :
    HasSum (fun r : ℕ =>
      ((∑ m ∈ range (3^r), (fiber D r m)^u * (fiber J r m)^v : ℕ) : ℂ) *
        scaleFactor s ^ r) (1 - (momentRate u v : ℂ) * scaleFactor s)⁻¹ := by
  simpa only [mixed_moments, momentRate, Nat.cast_pow, mul_pow]
    using (hasSum_geometric_of_norm_lt_one hs)

/-- All zeros of the continued denominator, with no choice of complex log. -/
theorem denominator_zero (s : ℂ) :
    denominator s = 0 ↔
      ∃ k : ℤ, s * (Real.log 3 : ℂ) = (Real.log 5 : ℂ) +
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
  have he : Complex.exp (Real.log 5 : ℂ) = 5 := by
    rw [← Complex.ofReal_exp, Real.exp_log (show (0:ℝ) < 5 by norm_num)] <;> norm_num
  rw [denominator, sub_eq_zero, scaleFactor, Complex.exp_neg, ← div_eq_mul_inv,
    eq_div_iff (Complex.exp_ne_zero _), one_mul, ← Complex.exp_eq_exp_iff_exists_int, he]

/-- At every such zero, the derivative is the same nonzero constant. -/
theorem denominator_deriv (s : ℂ) (hs : denominator s = 0) :
    HasDerivAt denominator (Real.log 3 : ℂ) s := by
  have hlin : HasDerivAt (fun z : ℂ => -(z * (Real.log 3 : ℂ)))
      (-(Real.log 3 : ℂ)) s := by
    have h := ((hasDerivAt_id' s).mul_const (Real.log 3 : ℂ)).neg
    rw [one_mul] at h
    exact h
  have hd : HasDerivAt denominator
      (-(5 * (scaleFactor s * (-(Real.log 3 : ℂ))))) s :=
    (hlin.cexp.const_mul 5).const_sub 1
  have h₁ : 5 * scaleFactor s = 1 := (sub_eq_zero.mp hs).symm
  rw [← mul_assoc, h₁, one_mul, neg_neg] at hd
  exact hd

end EmporerAllDimensions.DimensionFractal

end
