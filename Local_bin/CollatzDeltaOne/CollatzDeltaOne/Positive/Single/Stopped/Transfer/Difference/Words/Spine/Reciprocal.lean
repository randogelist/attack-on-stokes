import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Spine.Variance

/-!
Compare the reciprocal weights with adjacent arctangent increments.
To the left of the centre take the interval to the right, and vice
versa. The centre contributes exactly one.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Steering

open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

private def gridPoint (s i : ℕ) : ℝ := ((i : ℝ) - s) / Real.sqrt s

private def arcValue (s i : ℕ) : ℝ := Real.sqrt s * Real.arctan (gridPoint s i)

private def arcBound (s i : ℕ) : ℝ :=
  if i ≤ s then arcValue s i else 1 + arcValue s (i-1)

private theorem compare_cell {s : ℕ} (hs : 0 < s) (i j : ℕ)
    (hj : ∀ c : ℝ, gridPoint s i < c → c < gridPoint s (i+1) →
      c^2 ≤ (gridPoint s j)^2) :
    1 / countWeight s j ≤ arcValue s (i+1) - arcValue s i := by
  have hr : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.mpr hs)
  have hd : gridPoint s (i+1) - gridPoint s i = 1 / Real.sqrt s := by
    unfold gridPoint
    rw [Nat.cast_succ, ← sub_div, show (i:ℝ)+1-s-((i:ℝ)-s) = 1 by ring]
  have hlt : gridPoint s i < gridPoint s (i+1) := by
    rw [← sub_pos, hd]
    exact one_div_pos.mpr hr
  obtain ⟨c, hc, he⟩ :=
    exists_hasDerivAt_eq_slope Real.arctan (fun x : ℝ => 1 / (1 + x^2)) hlt
      Real.continuous_arctan.continuousOn (fun x _ => Real.hasDerivAt_arctan x)
  have hw : countWeight s j = 1 + (gridPoint s j)^2 := by
    unfold countWeight gridPoint
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ ≤ 1 / (1+c^2) := by
      rw [hw]
      exact one_div_le_one_div_of_le (by positivity) (add_le_add le_rfl (hj c hc.1 hc.2))
    _ = (Real.arctan (gridPoint s (i+1)) - Real.arctan (gridPoint s i)) /
        (gridPoint s (i+1) - gridPoint s i) := he
    _ = _ := by
      unfold arcValue
      rw [hd, div_div_eq_mul_div, div_one]
      ring

private theorem arc_step {s : ℕ} (hs : 0 < s) (i : ℕ) :
    1 / countWeight s i ≤ arcBound s (i+1) - arcBound s i := by
  rcases lt_trichotomy i s with hi | hi | hi
  · unfold arcBound
    rw [if_pos (show i+1 ≤ s from hi), if_pos hi.le]
    apply compare_cell hs i i
    intro c hx hy
    have hu : gridPoint s (i+1) ≤ 0 := by
      unfold gridPoint
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (Nat.cast_le.mpr (show i+1 ≤ s from hi))) (Real.sqrt_nonneg _)
    have h := pow_le_pow_left₀ (neg_nonneg.mpr (hy.le.trans hu)) (neg_le_neg hx.le) 2
    simpa only [neg_sq] using h
  · subst i
    have h : 1 / countWeight s s = 1 := by simp [countWeight]
    unfold arcBound
    rw [if_neg (by omega : ¬ s+1 ≤ s), if_pos (le_refl s), Nat.add_sub_cancel, h]
    linarith
  · have hm : s ≤ i-1 := by omega
    have hp : i-1+1 = i := by omega
    unfold arcBound
    rw [if_neg (by omega : ¬ i+1 ≤ s), if_neg (not_le_of_gt hi),
      Nat.add_sub_cancel, add_sub_add_left_eq_sub]
    have h := compare_cell hs (i-1) i (by
      intro c hx hy
      have hl : 0 ≤ gridPoint s (i-1) := by
        unfold gridPoint
        exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hm)) (Real.sqrt_nonneg _)
      rw [hp] at hy
      exact pow_le_pow_left₀ (hl.trans hx.le) hy.le 2)
    rwa [hp] at h

theorem reciprocal {s : ℕ} (hs : 0 < s) (k : ℕ) :
    (∑ i : Fin k, 1 / countWeight s i.val) ≤ 1 + Real.pi * Real.sqrt s := by
  have hsum (n : ℕ) : (∑ i ∈ range n, 1 / countWeight s i) ≤
      arcBound s n - arcBound s 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      linarith only [ih, arc_step hs n]
  have h₀ : -(Real.sqrt s * (Real.pi / 2)) ≤ arcBound s 0 := by
    unfold arcBound arcValue
    rw [if_pos (Nat.zero_le s), ← mul_neg]
    exact mul_le_mul_of_nonneg_left (Real.neg_pi_div_two_lt_arctan _).le (Real.sqrt_nonneg _)
  have hu (i : ℕ) : arcValue s i ≤ Real.sqrt s * (Real.pi / 2) :=
    mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two _).le (Real.sqrt_nonneg _)
  have hk : arcBound s k ≤ 1 + Real.sqrt s * (Real.pi / 2) := by
    unfold arcBound
    split
    · linarith only [hu k]
    · linarith only [hu (k-1)]
  rw [← sum_range (n := k) (fun i => 1 / countWeight s i)]
  linarith only [hsum k, h₀, hk]

end CollatzDeltaOne.Positive.Single.Steering
end
