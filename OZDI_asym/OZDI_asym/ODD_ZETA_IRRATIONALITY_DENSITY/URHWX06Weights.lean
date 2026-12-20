import LanglandsAssembly.AHVRPNTSharpCutoffAbelKernel
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# WX-06. Even and odd probe weights

Both numerators have uniform bounds on the positive tail. The odd
weight is the negative derivative of the even weight away from zero.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

def probeEven (y : ℝ) : ℝ :=
  16 * (y - Real.sin y) ^ 2 / y ^ 6

def probeOdd (y : ℝ) : ℝ :=
  32 * (y - Real.sin y) * ((2 + Real.cos y) * y - 3 * Real.sin y) / y ^ 7

private theorem first_factor_bounds {y : ℝ} (h : 6 ≤ y) :
    5 * y / 6 ≤ y - Real.sin y ∧ y - Real.sin y ≤ 7 * y / 6 := by
  obtain ⟨hl, hu⟩ := abs_le.mp (Real.abs_sin_le_one y)
  constructor <;> linarith

private theorem second_factor_bounds {y : ℝ} (h : 6 ≤ y) :
    y / 2 ≤ (2 + Real.cos y) * y - 3 * Real.sin y ∧
      (2 + Real.cos y) * y - 3 * Real.sin y ≤ 7 * y / 2 := by
  have hy : 0 ≤ y := by linarith
  obtain ⟨sl, su⟩ := abs_le.mp (Real.abs_sin_le_one y)
  obtain ⟨cl, cu⟩ := abs_le.mp (Real.abs_cos_le_one y)
  constructor
  · linarith only [h, su, mul_le_mul_of_nonneg_right cl hy]
  · linarith only [h, sl, mul_le_mul_of_nonneg_right cu hy]

theorem probeEven_bounds {y : ℝ} (h : 6 ≤ y) :
    (100 / 9) / y ^ 4 ≤ probeEven y ∧ probeEven y ≤ (196 / 9) / y ^ 4 := by
  have hy : 0 < y := by linarith
  obtain ⟨hl, hu⟩ := first_factor_bounds h
  have hs : 0 ≤ y - Real.sin y := le_trans (by positivity) hl
  unfold probeEven
  constructor
  · calc
      _ = 16 * (5 * y / 6) ^ 2 / y ^ 6 := by field_simp <;> ring
      _ ≤ _ := by gcongr <;> assumption
  · calc
      _ ≤ 16 * (7 * y / 6) ^ 2 / y ^ 6 := by gcongr <;> assumption
      _ = _ := by field_simp <;> ring

theorem probeOdd_bounds {y : ℝ} (h : 6 ≤ y) :
    (40 / 3) / y ^ 5 ≤ probeOdd y ∧ probeOdd y ≤ (392 / 3) / y ^ 5 := by
  have hy : 0 < y := by linarith
  obtain ⟨hl, hu⟩ := first_factor_bounds h
  obtain ⟨kl, ku⟩ := second_factor_bounds h
  have hs : 0 ≤ y - Real.sin y := le_trans (by positivity) hl
  have ht : 0 ≤ (2 + Real.cos y) * y - 3 * Real.sin y := le_trans (by positivity) kl
  unfold probeOdd
  constructor
  · calc
      _ = 32 * (5 * y / 6) * (y / 2) / y ^ 7 := by field_simp <;> ring
      _ ≤ _ := by gcongr <;> assumption
  · calc
      _ ≤ 32 * (7 * y / 6) * (7 * y / 2) / y ^ 7 := by gcongr <;> assumption
      _ = _ := by field_simp <;> ring

theorem probeEven_pos {y : ℝ} (h : 6 ≤ y) : 0 < probeEven y := by
  have hy : 0 < y := by linarith
  exact lt_of_lt_of_le (by positivity) (probeEven_bounds h).1

theorem probeOdd_pos {y : ℝ} (h : 6 ≤ y) : 0 < probeOdd y := by
  have hy : 0 < y := by linarith
  exact lt_of_lt_of_le (by positivity) (probeOdd_bounds h).1

theorem hasDerivAt_probeEven {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt probeEven (-probeOdd y) y := by
  have hd := (((hasDerivAt_id' y).sub (Real.hasDerivAt_sin y)).pow 2).const_mul (16 : ℝ)
  have hq := hd.div ((hasDerivAt_id' y).pow 6) (pow_ne_zero 6 hy)
  unfold probeEven probeOdd
  convert hq using 1 <;> norm_num <;> field_simp <;> ring

theorem probeOdd_eq_neg_deriv {y : ℝ} (hy : y ≠ 0) :
    probeOdd y = -deriv probeEven y := by
  rw [(hasDerivAt_probeEven hy).deriv, neg_neg]

#print axioms probeEven_bounds
#print axioms probeOdd_bounds
#print axioms probeEven_pos
#print axioms probeOdd_pos
#print axioms hasDerivAt_probeEven
#print axioms probeOdd_eq_neg_deriv

end Secondgen.Admission.OddURH.WX06

end
