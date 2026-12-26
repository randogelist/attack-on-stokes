import Spine.ModeDefs
import Mathlib.Tactic.FieldSimp
import Spine.WeightedProducts

/-! Literal evaluation of the two shifted frequency lists. -/

namespace SteklovOdd

open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

theorem eval_baseMode (r : ℕ) (a : ℕ →₀ ℝ) (x : ℝ) :
    trigEval (baseMode r a) x =
      ∑ l ∈ a.support, a l * Real.cos ((modeFreq r l : ℝ) * x) := by
  simp only [trigEval, baseMode, Finsupp.sum_zero_index, add_zero]
  exact modeCoeffs_sum a (modeFreq r) id (fun n => Real.cos ((n : ℝ) * x))

theorem eval_baseMode_dilate (r : ℕ) (a : ℕ →₀ ℝ) (x : ℝ) :
    trigEval (baseMode r a) x = trigEval (baseMode 1 a) (r * x) := by
  simp only [eval_baseMode, modeFreq, Nat.mul_one, Nat.cast_mul, mul_assoc]

theorem eval_baseMode_anti {r : ℕ} (hr : 0 < r) (a : ℕ →₀ ℝ) (x : ℝ) :
    trigEval (baseMode r a) (x + 2 * Real.pi / ((2 * r : ℕ) : ℝ)) =
      -trigEval (baseMode r a) x := by
  rw [eval_baseMode, eval_baseMode, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro l _
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have he : (modeFreq r l : ℝ) * (x + 2 * Real.pi / ((2 * r : ℕ) : ℝ)) =
      (modeFreq r l : ℝ) * x + Real.pi + l * (2 * Real.pi) := by
    simp only [modeFreq, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    field_simp
    <;> ring
  rw [he, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi, mul_neg]

private theorem weighted_add (f g : ℕ →₀ ℝ) (w : ℕ → ℝ) :
    (f + g).sum (fun n a => a * w n) =
      f.sum (fun n a => a * w n) + g.sum (fun n a => a * w n) :=
  Finsupp.sum_add_index' (h := fun n a => a * w n)
    (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem eval_cosMode {r j : ℕ} (hj : j < r) (a : ℕ →₀ ℝ) (x : ℝ) :
    trigEval (cosMode r a j) x = trigEval (baseMode r a) x * Real.cos (j * x) := by
  rw [eval_baseMode]
  simp only [trigEval, cosMode, Finsupp.sum_zero_index, add_zero]
  let w : ℕ → ℝ := fun n => Real.cos ((n : ℝ) * x)
  rw [weighted_add _ _ w, modeCoeffs_sum, modeCoeffs_sum, ← Finset.sum_add_distrib,
    Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro l _
  unfold w
  rw [Nat.cast_add, Nat.cast_sub (hj.le.trans (le_modeFreq r l)), add_mul, sub_mul,
    Real.cos_add, Real.cos_sub]
  ring

theorem eval_sinMode {r j : ℕ} (hj : j < r) (a : ℕ →₀ ℝ) (x : ℝ) :
    trigEval (sinMode r a j) x = trigEval (baseMode r a) x * Real.sin (j * x) := by
  rw [eval_baseMode]
  simp only [trigEval, sinMode, Finsupp.sum_zero_index, zero_add]
  let w : ℕ → ℝ := fun n => Real.sin (((n + 1 : ℕ) : ℝ) * x)
  rw [weighted_add _ _ w, modeCoeffs_sum, modeCoeffs_sum, ← Finset.sum_add_distrib,
    Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro l _
  have h := hj.trans_le (le_modeFreq r l)
  have he₁ : 1 ≤ modeFreq r l + j := by omega
  have he₂ : 1 ≤ modeFreq r l - j := by omega
  unfold w
  rw [Nat.sub_add_cancel he₁, Nat.sub_add_cancel he₂, Nat.cast_add, Nat.cast_sub h.le,
    add_mul, sub_mul, Real.sin_add, Real.sin_sub]
  ring

end SteklovOdd
