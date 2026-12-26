import Mathlib.Analysis.Convex.Slope
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-! A supporting line from secants alone, without differentiability. -/

namespace SteklovOdd

open Set

/-- Non-strict concavity allows the supporting intercept to vanish.
The slope is nonnegative because the endpoint dominates the chosen value. -/
theorem affine_support_of_concave {F : ℝ → ℝ} {a : ℝ}
    (hc : ConcaveOn ℝ (Icc 0 1) F) (h0 : F 0 = 0)
    (ha : a ∈ Ioo (0 : ℝ) 1) (h1 : F a ≤ F 1) :
    ∃ d s : ℝ, 0 ≤ d ∧ 0 ≤ s ∧ d + s * a = F a ∧
      ∀ t ∈ Icc (0 : ℝ) 1, F t ≤ d + s * t := by
  let S : Set ℝ := {m | ∃ t ∈ Icc (0 : ℝ) 1, a < t ∧ m = (F t - F a) / (t - a)}
  have hone : (F 1 - F a) / (1 - a) ∈ S := ⟨1, ⟨zero_le_one, le_rfl⟩, ha.2, rfl⟩
  have bound (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hxa : x < a) :
      ∀ m ∈ S, m ≤ (F a - F x) / (a - x) := by
    rintro m ⟨t, ht, hat, rfl⟩
    exact hc.slope_anti_adjacent hx ht hxa hat
  have hbd : BddAbove S := ⟨_, bound 0 ⟨le_rfl, zero_le_one⟩ ha.1⟩
  let s := sSup S
  have hs : 0 ≤ s := (div_nonneg (sub_nonneg.mpr h1)
    (sub_nonneg.mpr ha.2.le)).trans (le_csSup hbd hone)
  have hl (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hxa : x < a) :
      s * (a - x) ≤ F a - F x :=
    (le_div_iff₀ (sub_pos.mpr hxa)).mp (csSup_le ⟨_, hone⟩ (bound x hx hxa))
  refine ⟨F a - s * a, s, ?_, hs, sub_add_cancel _ _, ?_⟩
  · have h := hl 0 ⟨le_rfl, zero_le_one⟩ ha.1
    rw [h0, sub_zero, sub_zero] at h
    exact sub_nonneg.mpr h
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

/-- Removing the positive offset needs no continuity of an eigenvalue or
choice of a converging sequence of trial spaces. -/
theorem div_le_of_larger_denominators {A q B : ℝ} (ha : 0 < A) (hq : 0 < q)
    (h : ∀ y : ℝ, q < y → A / y ≤ B) : A / q ≤ B := by
  have hb : 0 < B := (div_pos ha (add_pos hq one_pos)).trans_le
    (h (q + 1) (lt_add_of_pos_right _ one_pos))
  apply le_of_not_gt
  intro hlt
  have hq' : q < A / B := (lt_div_iff₀ hb).mpr (by
    rw [mul_comm]
    exact (lt_div_iff₀ hq).mp hlt)
  obtain ⟨y, hy, hy'⟩ := exists_between hq'
  have hyB := (lt_div_iff₀ hb).mp hy'
  rw [mul_comm] at hyB
  exact (not_lt_of_ge ((div_le_iff₀ (hq.trans hy)).mp (h y hy))) hyB

end SteklovOdd
