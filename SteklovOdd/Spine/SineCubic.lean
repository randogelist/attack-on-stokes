import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

/-! Uniform polynomial estimates for the sine deficit on a nonnegative ray. -/

namespace SteklovOdd

private theorem from_zero_of_deriv_nonneg {f d : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt f (d t) t) (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ d t)
    {r : ℝ} (hr : 0 ≤ r) : f 0 ≤ f r := by
  rcases hr.eq_or_lt with h | h
  · rw [h]
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨t, ht, he⟩ :=
    exists_hasDerivAt_eq_slope f d h hc.continuousOn (fun t _ => hd t)
  have hp := hn t ht.1.le
  rw [he, le_div_iff₀ (sub_pos.mpr h), zero_mul] at hp
  exact sub_nonneg.mp hp

theorem cosine_quartic_upper {r : ℝ} (hr : 0 ≤ r) :
    Real.cos r ≤ 1 - r ^ 2 / 2 + r ^ 4 / 24 := by
  let f (t : ℝ) := t ^ 4 / 24 - t ^ 2 / 2 - Real.cos t
  let d (t : ℝ) := ((4 : ℕ) : ℝ) * t ^ 3 / 24 - ((2 : ℕ) : ℝ) * t ^ 1 / 2 - (-Real.sin t)
  have hd (t : ℝ) : HasDerivAt f (d t) t := by
    exact (((hasDerivAt_pow 4 t).div_const 24).sub
      ((hasDerivAt_pow 2 t).div_const 2)).sub (Real.hasDerivAt_cos t)
  have hn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ d t := by
    simp only [d, Nat.cast_ofNat, pow_one]
    linarith only [Real.sin_ge_sub_cube ht]
  have he := from_zero_of_deriv_nonneg hd hn hr
  unfold f at he
  simp only [Real.cos_zero, zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 2 ≠ 0)] at he
  linarith only [he]

theorem sine_defect_cubic {r : ℝ} (hr : 0 ≤ r) :
    r ^ 3 / 6 - r ^ 5 / 120 ≤ r - Real.sin r ∧ r - Real.sin r ≤ r ^ 3 / 6 := by
  let f (t : ℝ) := t - Real.sin t - (t ^ 3 / 6 - t ^ 5 / 120)
  let d (t : ℝ) := 1 - Real.cos t - (((3 : ℕ) : ℝ) * t ^ 2 / 6 - ((5 : ℕ) : ℝ) * t ^ 4 / 120)
  have hd (t : ℝ) : HasDerivAt f (d t) t := by
    exact ((hasDerivAt_id' t).sub (Real.hasDerivAt_sin t)).sub
      (((hasDerivAt_pow 3 t).div_const 6).sub ((hasDerivAt_pow 5 t).div_const 120))
  have hn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ d t := by
    simp only [d, Nat.cast_ofNat]
    linarith only [cosine_quartic_upper ht]
  have he := from_zero_of_deriv_nonneg hd hn hr
  unfold f at he
  simp only [Real.sin_zero, zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 5 ≠ 0)] at he
  constructor
  · linarith only [he]
  · linarith only [Real.sin_ge_sub_cube hr]

end SteklovOdd
