-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Paths.Path

/-! From the starting value to the threshold, including the opening segment. -/

@[expose] public section
namespace CollatzLocal.Power
open Finset CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide

variable {x i t j k : ℕ}

noncomputable def tolerance (k x : ℕ) : ℝ :=
  32 * (Real.log x / Nat.sqrt k) + 2 ^ 21 * (k : ℝ) ^ 2

theorem first_path (hj : 1 ≤ j) (big : 2 ^ 40 ≤ k)
    (hx : 0 < x) (hf : ¬Stranded (2 ^ (312 * j)) k x) :
    Passage (2 ^ (312 * j)) x (tolerance k x) := by
  unfold Stranded at hf
  push Not at hf
  obtain ⟨t, ht, hh⟩ := hf
  have h1 := unflagged_path hj big (positive hx t) hh
  have h2 : (t : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by
    exact_mod_cast ht.trans (Nat.mul_le_mul_left 4 (Nat.le_self_pow (by decide : 2 ≠ 0) k))
  have hv : 1 ≤ (Nat.sqrt k : ℝ) := by
    exact_mod_cast Nat.le_sqrt.mpr (show 1 * 1 ≤ k by omega)
  refine h1.link ?_ (short_accuracy hx t) ?_
  · intro i hi
    refine (short_accuracy hx i).loosen ?_
    unfold tolerance
    have hn := div_nonneg (Real.log_natCast_nonneg x) (Nat.cast_nonneg (Nat.sqrt k))
    have h3 : (i : ℝ) ≤ t := by exact_mod_cast hi
    linarith only [hn, h2, h3, sq_nonneg (k : ℝ)]
  · have hl := div_le_div_of_nonneg_right (height_band hx t).2
      (Nat.cast_nonneg (Nat.sqrt k))
    rw [add_div] at hl
    have h3 : (t : ℝ) / Nat.sqrt k ≤ t :=
      div_le_self (Nat.cast_nonneg t) hv
    unfold cost tolerance
    linarith only [hl, h2, h3, sq_nonneg (k : ℝ)]

def clock (x t : ℕ) : ℕ := t + oddCount x t

theorem clock_step (x t : ℕ) :
    clock x (t + 1) = clock x t + (1 + advance x t % 2) := by
  unfold clock
  rw [oddCount]
  change t + 1 + (oddCount x t + advance x t % 2) = _
  omega

theorem ordinary (x t : ℕ) : collatz^[clock x t] x = advance x t := by
  induction t with
  | zero => simp [clock, oddCount, advance]
  | succ t ih =>
    rw [clock_step, Nat.add_comm, Function.iterate_add_apply, ih, Slide.add]
    generalize advance x t = y
    change collatz^[1 + y % 2] y = CollatzPosDens.Level.FixedTime.tmap y
    rcases Nat.mod_two_eq_zero_or_one y with h|h
    · rw [h]
      simp [collatz, CollatzPosDens.Level.FixedTime.tmap, h]
    · rw [h]
      change collatz (collatz y) = _
      rw [show collatz y = 3 * y + 1 by rw [collatz, ite_eq_right (by omega)], collatz,
        ite_eq_left (by omega), CollatzPosDens.Level.FixedTime.tmap, ite_eq_right (by omega)]

theorem covers_time (hi : i ≤ clock x t) :
    ∃ s ≤ t, i = clock x s ∨ i = clock x s + 1 := by
  induction t with
  | zero =>
    simp [clock, oddCount] at hi ⊢
    exact Or.inl hi
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le hi with h|h
    · exact ⟨t + 1, le_rfl, .inl h⟩
    by_cases hs : i ≤ clock x t
    · obtain ⟨s, l, e⟩ := ih hs
      exact ⟨s, l.trans (Nat.le_succ _), e⟩
    rw [clock_step] at h
    exact ⟨t, Nat.le_succ _, .inr (by omega)⟩

noncomputable def speed : ℝ := Real.log (4 / 3) / 3

theorem speed_eq : speed = 2 * drop / 3 := by
  unfold speed drop
  rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ)=2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

theorem speed_bounds : 0.09589402 ≤ speed ∧ speed ≤ 0.1 := by
  rw [speed_eq]
  unfold drop
  constructor <;> linarith only [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_three_gt_d9, Real.log_three_lt_d9]

theorem clock_error {E : ℝ} (h : Accurate x t E) :
    |Real.log (advance x t) + speed * clock x t - Real.log x| ≤ 2 * E := by
  have he := (abs_nonneg _).trans h.1
  have hv : |speed| ≤ 1 := abs_le.mpr
    ⟨by linarith only [speed_bounds.1], by linarith only [speed_bounds.2]⟩
  have ht := mul_le_mul hv h.2 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  rw [← abs_mul, abs_le] at ht
  have ha := abs_le.mp h.1
  rw [clock, Nat.cast_add, abs_le]
  rw [speed_eq] at ht ⊢
  constructor <;> linarith only [ht, ha, he]

end CollatzLocal.Power
end
