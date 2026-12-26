import TheEndOfRH.GrandRHGL12.Spine.Arithmetic

/-! Local positivity for the existing GL₂ ratio recurrence. -/

set_option autoImplicit false
noncomputable section

namespace GL2Mismatch

open GrandRHGL12.Arithmetic

private theorem ratio_step (b : ℝ) (r : ℕ) :
    ratioTrace b (r + 2) = b * ratioTrace b (r + 1) - ratioTrace b r := by
  rw [ratioTrace]

private theorem conserved (b : ℝ) (r : ℕ) :
    (2 * ratioTrace b (r + 1) - b * ratioTrace b r) ^ 2 +
      (4 - b ^ 2) * ratioTrace b r ^ 2 = 4 * (4 - b ^ 2) := by
  induction r with
  | zero =>
    simp only [Nat.zero_add, ratioTrace]
    ring
  | succ r ih =>
    change (2 * ratioTrace b (r + 2) - b * ratioTrace b (r + 1)) ^ 2 +
      (4 - b ^ 2) * ratioTrace b (r + 1) ^ 2 = 4 * (4 - b ^ 2)
    rw [ratio_step b r]
    linear_combination ih

private theorem ratio_lower (b : ℝ) (hb : -2 ≤ b) (r : ℕ) :
    -2 ≤ ratioTrace b r := by
  by_cases h : 2 ≤ b
  · have aux (n : ℕ) :
        2 ≤ ratioTrace b n ∧ ratioTrace b n ≤ ratioTrace b (n + 1) := by
      induction n with
      | zero => simpa only [Nat.zero_add, ratioTrace] using And.intro (le_refl (2 : ℝ)) h
      | succ n ih =>
        refine ⟨ih.1.trans ih.2, ?_⟩
        change ratioTrace b (n + 1) ≤ ratioTrace b (n + 2)
        rw [ratio_step b n]
        have hn : 0 ≤ ratioTrace b (n + 1) := by linarith [ih.1, ih.2]
        linarith only [ih.2, mul_le_mul_of_nonneg_right h hn]
    exact le_trans (by norm_num : (-2 : ℝ) ≤ 2) (aux r).1
  rcases hb.eq_or_lt with he | hb'
  · subst b
    have aux (n : ℕ) :
        -2 ≤ ratioTrace (-2) n ∧ ratioTrace (-2) n ≤ 2 ∧
        ratioTrace (-2) (n + 1) = -ratioTrace (-2) n := by
      induction n with
      | zero => norm_num [ratioTrace]
      | succ n ih =>
        change -2 ≤ ratioTrace (-2) (n + 1) ∧ ratioTrace (-2) (n + 1) ≤ 2 ∧
          ratioTrace (-2) (n + 2) = -ratioTrace (-2) (n + 1)
        rw [ratio_step (-2) n, ih.2.2]
        exact ⟨by linarith [ih.2.1], by linarith [ih.1], by ring⟩
    exact (aux r).1
  have hp : 0 < 4 - b ^ 2 := by
    have ht : b < 2 := lt_of_not_ge h
    linarith only [mul_pos (sub_pos.mpr ht) (show 0 < 2 + b by linarith)]
  have he := conserved b r
  have hs := sq_nonneg (2 * ratioTrace b (r + 1) - b * ratioTrace b r)
  have hu : 0 ≤ 4 - ratioTrace b r ^ 2 := by
    by_contra! hu
    linarith only [he, hs, mul_neg_of_pos_of_neg hp hu]
  nlinarith only [hu, sq_nonneg (ratioTrace b r + 2)]

/-- This needs no local Ramanujan assumption and includes the repeated roots. -/
theorem tensor_nonneg (a : ℂ) (r : ℕ) : 0 ≤ tensorTrace a r := by
  unfold tensorTrace
  linarith only [ratio_lower (‖a‖ ^ 2 - 2) (by linarith [sq_nonneg ‖a‖]) r]

end GL2Mismatch
end
