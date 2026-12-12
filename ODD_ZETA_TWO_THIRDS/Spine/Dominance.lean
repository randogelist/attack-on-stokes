import Spine.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

/-!
# BX08. From the summed tail estimate to dominance

Here m is the outer power M in [A]. The common positive scale can be
the kernel value at the first point, or that value multiplied by d^s.
-/

namespace OddZetaTwoThirds

/-- The prefactor costs at most one E in the exponent. Each power of
one quarter saves at least one unit in the exponent. -/
theorem bx08_tail_exp {E : ℝ} {r m : ℕ}
    (hr : 32 * (r : ℝ)^2 ≤ Real.exp E) (hm : 200000 * E ≤ (m : ℝ)) :
    32 * (r : ℝ)^2 * Real.exp (43013 * E) * ((4 : ℝ)⁻¹)^m ≤
      Real.exp (-(156986 * E)) := by
  have hfour : Real.exp 1 ≤ 4 := Real.exp_one_lt_three.le.trans (by norm_num)
  have hinv : (4 : ℝ)⁻¹ ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (Real.exp_pos 1) hfour
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹) hinv m
  rw [← Real.exp_nat_mul, mul_neg_one] at hpow
  calc
    _ ≤ Real.exp E * Real.exp (43013 * E) * Real.exp (-(m : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le) hpow
        (by positivity) (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith only [hm]

private theorem twice_tail_lt_first {E : ℝ} (hE : 1 ≤ E) :
    Real.exp (-(156986 * E)) * 2 < Real.exp (-(8000 * E)) := by
  calc
    _ < Real.exp (-(156986 * E)) * Real.exp 1 :=
      mul_lt_mul_of_pos_left Real.exp_one_gt_two (Real.exp_pos _)
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [hE]

/-- The sum R of all later terms has magnitude strictly less than half
the magnitude of the first term M. -/
theorem dominance_strict {E scale M R : ℝ} {r m : ℕ}
    (hE : 1 ≤ E) (hscale : 0 < scale)
    (hr : 32 * (r : ℝ)^2 ≤ Real.exp E) (hm : 200000 * E ≤ (m : ℝ))
    (hfirst : scale * Real.exp (-(8000 * E)) ≤ |M|)
    (hR : |R| ≤ scale * (32 * (r : ℝ)^2 * Real.exp (43013 * E) * ((4 : ℝ)⁻¹)^m)) :
    M ≠ 0 ∧ |R| < |M| / 2 := by
  have hM : 0 < |M| := (mul_pos hscale (Real.exp_pos _)).trans_le hfirst
  have ht := hR.trans (mul_le_mul_of_nonneg_left (bx08_tail_exp hr hm) hscale.le)
  refine ⟨abs_pos.mp hM, (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr ?_⟩
  calc
    |R| * 2 ≤ scale * Real.exp (-(156986 * E)) * 2 :=
      mul_le_mul_of_nonneg_right ht (by norm_num)
    _ = scale * (Real.exp (-(156986 * E)) * 2) := mul_assoc _ _ _
    _ < scale * Real.exp (-(8000 * E)) :=
      mul_lt_mul_of_pos_left (twice_tail_lt_first hE) hscale
    _ ≤ _ := hfirst

/-- The two inputs to the weighted lower bound in BX09. -/
theorem dominance {E scale M R : ℝ} {r m : ℕ}
    (hE : 1 ≤ E) (hscale : 0 < scale)
    (hr : 32 * (r : ℝ)^2 ≤ Real.exp E) (hm : 200000 * E ≤ (m : ℝ))
    (hfirst : scale * Real.exp (-(8000 * E)) ≤ |M|)
    (hR : |R| ≤ scale * (32 * (r : ℝ)^2 * Real.exp (43013 * E) * ((4 : ℝ)⁻¹)^m)) :
    M ≠ 0 ∧ |R| ≤ |M| / 2 := by
  obtain ⟨hM, ht⟩ := dominance_strict hE hscale hr hm hfirst hR
  exact ⟨hM, ht.le⟩

end OddZetaTwoThirds
