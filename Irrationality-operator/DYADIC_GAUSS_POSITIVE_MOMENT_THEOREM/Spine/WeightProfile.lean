import Mathlib.Analysis.PSeries

/-!
# DYADIC_GAUSS_POSITIVE_MOMENT_THEOREM: weight-profile interface

The undeformed zeta boundary is represented by the constant weight profile.
It is not represented by an FDSP_2 code with all digits zero: the existing
Frontdoor.Admissible predicate requires every digit to be positive.
-/

namespace NumberTheory.DyadicGaussPositiveMoment

/-- A nonnegative arithmetic weight with finite cubic mass. The source index
is shifted by one, so every denominator is strictly positive. -/
structure WeightProfile where
  weight : ℕ → ℝ
  nonneg : ∀ n : ℕ, 0 ≤ weight (n + 1)
  cubicSummable : Summable (fun n : ℕ =>
    weight (n + 1) * ((n + 1 : ℝ) ^ 3)⁻¹)

/-- The shifted cubic p-series is summable. -/
theorem shiftedCubeSummable :
    Summable (fun n : ℕ => ((n + 1 : ℝ) ^ 3)⁻¹) := by
  have h₀ : Summable (fun n : ℕ => ((n : ℝ) ^ 3)⁻¹) := by
    simpa only [one_div] using
      (Real.summable_one_div_nat_pow (p := 3)).2 (by norm_num)
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).2 h₀

/-- Any pointwise nonnegative profile bounded above by two is a valid
cubic-summable weight profile. -/
def ofBounds (W : ℕ → ℝ)
    (hW₀ : ∀ n : ℕ, 0 ≤ W (n + 1))
    (hW₂ : ∀ n : ℕ, W (n + 1) ≤ 2) : WeightProfile where
  weight := W
  nonneg := hW₀
  cubicSummable := by
    refine (shiftedCubeSummable.mul_left 2).of_norm_bounded ?_
    intro n
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (hW₀ n) (inv_nonneg.mpr (by positivity)))]
    exact mul_le_mul_of_nonneg_right (hW₂ n)
      (inv_nonneg.mpr (by positivity))

/-- The undeformed baseline profile. This is independent of the
FrontdoorCode type and is not an inadmissible zero-digit code. -/
def baselineWeightProfile : WeightProfile :=
  ofBounds (fun _ => 1)
    (by intro n; norm_num)
    (by intro n; norm_num)

@[simp]
theorem baselineWeightProfile_weight (n : ℕ) :
    baselineWeightProfile.weight (n + 1) = 1 := rfl

end NumberTheory.DyadicGaussPositiveMoment
