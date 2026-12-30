import Mathlib

namespace CollatzDeltaOne.ShortRank

private theorem decay_step {x y b : ℝ} {e N : ℕ}
    (hb : 1 ≤ b) (hx : 0 ≤ x) (he : e + e ≤ N)
    (hs : x ^ 2 ≤ (6 : ℝ) / b ^ N + y)
    (hy : y ≤ (4 : ℝ) / b ^ (e + e)) :
    x ≤ (4 : ℝ) / b ^ e := by
  have hp : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hdiv : (6 : ℝ) / b ^ N ≤ (6 : ℝ) / b ^ (e + e) :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hp _)
      (pow_le_pow_right₀ hb he)
  have hsq : x ^ 2 ≤ ((4 : ℝ) / b ^ e) ^ 2 := by
    calc
      x ^ 2 ≤ (6 : ℝ) / b ^ (e + e) + (4 : ℝ) / b ^ (e + e) :=
        hs.trans (add_le_add hdiv hy)
      _ = ((6 : ℝ) + 4) / b ^ (e + e) := (add_div _ _ _).symm
      _ ≤ (4 : ℝ) ^ 2 / b ^ (e + e) :=
        div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hp.le _)
      _ = ((4 : ℝ) / b ^ e) ^ 2 := by
        rw [div_pow, pow_add, pow_two (b ^ e)]
  have hr : 0 ≤ (4 : ℝ) / b ^ e :=
    div_nonneg (by norm_num) (pow_nonneg hp.le e)
  exact (sq_le_sq₀ hx hr).mp hsq

/-- Keep the exponents symbolic throughout the induction. -/
theorem decay_bound (M : ℕ → ℝ) (b : ℝ) (m n : ℕ)
    (hb : 1 ≤ b) (hM : ∀ i : ℕ, 0 ≤ M i) (h0 : M 0 = 0)
    (hs : ∀ i : ℕ, i < n →
      (M (i + 1)) ^ 2 ≤ (6 : ℝ) / b ^ ((2 : ℕ) ^ m) + M i) :
    ∀ i : ℕ, i ≤ n → i ≤ m →
      M i ≤ (4 : ℝ) / b ^ ((2 : ℕ) ^ (m - i)) := by
  intro i
  induction i with
  | zero =>
      intro _ _
      rw [h0]
      exact div_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans hb) _)
  | succ i ih =>
      intro hi him
      let e : ℕ := (2 : ℕ) ^ (m - (i + 1))
      have hsplit : e + e = (2 : ℕ) ^ (m - i) := by
        have hsub : m - i = m - (i + 1) + 1 := by omega
        rw [hsub, pow_succ, mul_two]
      have he : e + e ≤ (2 : ℕ) ^ m := by
        rw [hsplit]
        exact Nat.pow_le_pow_right (by decide) (Nat.sub_le m i)
      refine decay_step hb (hM (i + 1)) he (hs i hi) ?_
      rw [hsplit]
      exact ih (by omega) (by omega)

private theorem absorb_four {b : ℝ} {e n : ℕ}
    (hb : 1 ≤ b) (hb4 : (4 : ℝ) ≤ b ^ 2) (he : n + 2 ≤ e) :
    (4 : ℝ) / b ^ e ≤ (1 : ℝ) / b ^ n := by
  have hp : 0 < b := lt_of_lt_of_le zero_lt_one hb
  apply (div_le_div_iff₀ (pow_pos hp e) (pow_pos hp n)).mpr
  rw [one_mul, mul_comm (4 : ℝ)]
  calc
    b ^ n * 4 ≤ b ^ n * b ^ 2 := mul_le_mul_of_nonneg_left hb4 (pow_nonneg hp.le _)
    _ = b ^ (n + 2) := (pow_add _ _ _).symm
    _ ≤ b ^ e := pow_le_pow_right₀ hb he

theorem decay_twenty (M : ℕ → ℝ)
    (hM : ∀ i : ℕ, 0 ≤ M i) (h0 : M 0 = 0)
    (hs : ∀ i : ℕ, i < 20 →
      (M (i + 1)) ^ 2 ≤ (6 : ℝ) / (3 : ℝ) ^ ((2 : ℕ) ^ 28) + M i) :
    M 20 ≤ (1 : ℝ) / (3 : ℝ) ^ (162 : ℕ) := by
  have hb : (1 : ℝ) ≤ (3 : ℝ) := by norm_num
  exact (decay_bound M (3 : ℝ) 28 20 hb hM h0 hs 20 le_rfl (by decide)).trans
    (absorb_four (e := (2 : ℕ) ^ (28 - 20 : ℕ)) (n := 162)
      hb (by norm_num) (by decide))

theorem fourier_tail_general (b : ℝ) (m k : ℕ) (hb : 1 < b) (hk : 1 ≤ k) :
    b ^ (m * k) * ((1 : ℝ) / b ^ (m + 1)) ^ k < 1 := by
  have hp : 0 < b := lt_trans zero_lt_one hb
  have he : m * k < (m + 1) * k := by
    rw [add_mul, one_mul]
    omega
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, ← pow_mul]
  exact (div_lt_one (pow_pos hp _)).mpr (pow_lt_pow_right₀ hb he)

theorem fourier_product_tail (k : ℕ) (hk : 1 ≤ k) :
    (3 : ℝ) ^ (161 * k) * ((1 : ℝ) / (3 : ℝ) ^ (162 : ℕ)) ^ k < 1 :=
  fourier_tail_general (3 : ℝ) 161 k (by norm_num) hk

end CollatzDeltaOne.ShortRank
