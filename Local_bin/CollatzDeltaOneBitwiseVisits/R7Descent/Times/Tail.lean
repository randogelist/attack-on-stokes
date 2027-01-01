-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Times.First

/-! Bounding the remaining time pointwise on the finite set of landing places. -/

@[expose] public section
namespace CollatzLocal.Pace
open Finset CollatzLocal.Descent CollatzLocal.Power CollatzLocal.Rival CollatzLocal.Slide

open CollatzPosDens.Level.FixedTime

variable {x y t u B : ℕ} {R : ℝ}

theorem First.unique {g : ℕ → ℕ} (h : First g x t) (h' : First g x u) : t = u := by
  rcases lt_trichotomy t u with l|e|l
  · exact (h'.2 _ l h.1).elim
  · exact e
  · exact (h.2 _ l h'.1).elim

theorem finite_tail (B : ℕ) : ∃ M : ℕ, ∀ y < B, ∀ u, First tmap y u → u ≤ M := by
  induction B with
  | zero => exact ⟨0, fun _ hy => (Nat.not_lt_zero _ hy).elim⟩
  | succ b ih =>
    obtain ⟨M, hm⟩ := ih
    by_cases hh : ∃ t, First tmap b t
    · obtain ⟨t, ht⟩ := hh
      refine ⟨M + t, fun y hy u hu => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hy) with l|rfl
      · exact (hm y l u hu).trans (Nat.le_add_right _ _)
      · rw [hu.unique ht]
        omega
    · refine ⟨M, fun y hy u hu => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hy) with l|rfl
      · exact hm y l u hu
      · exact (hh ⟨u, hu⟩).elim

theorem First.after (h : First tmap x t) (hu : u ≤ t) :
    First tmap (advance x u) (t - u) := by
  change advance x t = 1 ∧ (∀ i < t, advance x i ≠ 1) at h
  change advance (advance x u) (t - u) = 1 ∧ (∀ i < t - u, advance (advance x u) i ≠ 1)
  rw [← Slide.add, Nat.add_sub_of_le hu]
  exact ⟨h.1, fun i hi => by rw [← Slide.add]; exact h.2 _ (by omega)⟩

theorem to_first {M : ℕ} (hm : ∀ y < B, ∀ u, First tmap y u → u ≤ M)
    (hx : 0 < x) (h : First tmap x t) (hp : Passage B x R) :
    ∀ i ≤ t, Accurate x i (R + 2 * M) := by
  obtain ⟨s, hs, hw⟩ := hp
  intro i hi
  by_cases hl : i ≤ s
  · exact (hw i hl).loosen (by simp)
  have hu := hm _ hs _ (h.after (show s ≤ t by omega))
  have he := (hw s le_rfl).concat (short_accuracy (positive hx s) (i - s))
  rw [Nat.add_sub_of_le (by omega : s ≤ i)] at he
  exact he.loosen (add_le_add_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (show i - s ≤ M by omega)) (by norm_num)) _)

def Arrives (x : ℕ) (R : ℝ) : Prop :=
  ∃ t q, First collatz x t ∧ First collatzAccel (oddPart x) q ∧
    |speed * t - Real.log x| ≤ R ∧ |3 * speed * q - Real.log x| ≤ R

theorem by_both (hx : 0 < x) (h : First tmap x t) (hw : Accurate x t R) :
    Arrives x (2 * R) := by
  obtain ⟨h1, h2⟩ := clocks hx h
  have hh : advance x t = 1 := h.1
  have ho := clock_error hw
  obtain ⟨ha, hb⟩ := hw
  rw [hh, Nat.cast_one, Real.log_one, zero_add] at ha ho
  refine ⟨_, _, h1, h2, ho, ?_⟩
  have hd : |drop| ≤ 1 := abs_le.mpr
    ⟨by linarith only [drop_range.1], by linarith only [drop_range.2]⟩
  have he := mul_le_mul hd hb (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  rw [← abs_mul, abs_le] at he
  rw [speed_eq, abs_le]
  rw [abs_le] at ha
  constructor <;> linarith only [ha, he]

end CollatzLocal.Pace
end
