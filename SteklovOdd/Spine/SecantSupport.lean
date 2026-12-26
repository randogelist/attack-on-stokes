import Mathlib.Analysis.Convex.Slope
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-! A supporting line from secants alone, without differentiability. -/

namespace SteklovOdd

open Set

/-- At every interior point of a strictly concave function vanishing at
zero, the supremum of right secant slopes gives a positive intercept.
Comparison with the value at one ensures a nonnegative slope. -/
theorem affine_support_of_strictConcave {F : ℝ → ℝ} {a : ℝ}
    (hc : StrictConcaveOn ℝ (Icc 0 1) F) (h0 : F 0 = 0)
    (ha : a ∈ Ioo (0 : ℝ) 1) (h1 : F a ≤ F 1) :
    ∃ d s : ℝ, 0 < d ∧ 0 ≤ s ∧ d + s * a = F a ∧
      ∀ t ∈ Icc (0 : ℝ) 1, F t ≤ d + s * t := by
  let S : Set ℝ := {m | ∃ t ∈ Icc (0 : ℝ) 1, a < t ∧ m = (F t - F a) / (t - a)}
  have hone : (F 1 - F a) / (1 - a) ∈ S := ⟨1, ⟨zero_le_one, le_rfl⟩, ha.2, rfl⟩
  have bound (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hxa : x < a) :
      ∀ m ∈ S, m ≤ (F a - F x) / (a - x) := by
    rintro m ⟨t, ht, hat, rfl⟩
    exact (hc.slope_anti_adjacent hx ht hxa hat).le
  have hbd : BddAbove S := ⟨_, bound 0 ⟨le_rfl, zero_le_one⟩ ha.1⟩
  let s := sSup S
  have hs : 0 ≤ s := (div_nonneg (sub_nonneg.mpr h1)
    (sub_nonneg.mpr ha.2.le)).trans (le_csSup hbd hone)
  have hl (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hxa : x < a) :
      s * (a - x) ≤ F a - F x :=
    (le_div_iff₀ (sub_pos.mpr hxa)).mp (csSup_le ⟨_, hone⟩ (bound x hx hxa))
  obtain ⟨b, hb, hba⟩ := exists_between ha.1
  have hmid : b ∈ Icc (0 : ℝ) 1 := ⟨hb.le, (hba.trans ha.2).le⟩
  have hlt : s < (F b - F 0) / (b - 0) :=
    lt_of_le_of_lt (csSup_le ⟨_, hone⟩ (bound b hmid hba))
      (hc.slope_anti_adjacent ⟨le_rfl, zero_le_one⟩ ⟨ha.1.le, ha.2.le⟩ hb hba)
  have hleft := (lt_div_iff₀ (sub_pos.mpr hb)).mp hlt
  rw [h0, sub_zero, sub_zero] at hleft
  refine ⟨F a - s * a, s, ?_, hs, sub_add_cancel _ _, ?_⟩
  · have hb' := hl b hmid hba
    rw [mul_sub] at hb'
    linarith only [hleft, hb']
  · intro t ht
    rcases lt_trichotomy t a with h | h | h
    · have h' := hl t ht h
      rw [mul_sub] at h'
      linarith only [h']
    · rw [h, sub_add_cancel]
    · have h' : (F t - F a) / (t - a) ≤ s :=
        le_csSup hbd (show _ ∈ S from ⟨t, ht, h, rfl⟩)
      have hr := (div_le_iff₀ (sub_pos.mpr h)).mp h'
      rw [mul_sub] at hr
      linarith only [hr]

end SteklovOdd
