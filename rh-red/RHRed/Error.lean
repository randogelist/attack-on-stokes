import RHRed.Box

namespace RHRed.Box

/-- At the fixed truncation height X^(3/4), the explicit formula error is
bounded by a constant times √X throughout the interval from T to X. -/
theorem error_budget (A S : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 4 ≤ X → ∃ T : ℝ, 2 ≤ T ∧ T ≤ X ∧
      T ^ 2 ≤ X * Real.sqrt X ∧ ∀ u : ℝ, T ≤ u → u ≤ X →
      A * (u * Real.log (u * T) ^ 2 / T + Real.log u + S) ≤ C * Real.sqrt X := by
  refine ⟨A * (258 + |S|), mul_nonneg hA (by positivity), ?_⟩
  intro X hX
  let R := Real.sqrt X
  let Q := Real.sqrt R
  let T := R * Q
  have hX0 : 0 < X := by linarith only [hX]
  have hR : 2 ≤ R := Real.le_sqrt_of_sq_le (show (2 : ℝ) ^ 2 ≤ X by linarith only [hX])
  have hR1 : 1 ≤ R := le_trans (by norm_num) hR
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hQ1 : 1 ≤ Q := Real.le_sqrt_of_sq_le (show (1 : ℝ) ^ 2 ≤ R by simpa using hR1)
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ1
  have hR2 : R ^ 2 = X := Real.sq_sqrt hX0.le
  have hQ2 : Q ^ 2 = R := Real.sq_sqrt hR0.le
  have hRR : R ≤ R ^ 2 := by
    rw [pow_two]
    exact le_mul_of_one_le_right hR0.le hR1
  have hQR : Q ≤ R := (Real.sqrt_le_left hR0.le).mpr hRR
  have hT : 2 ≤ T := hR.trans (le_mul_of_one_le_right hR0.le hQ1)
  have hTX : T ≤ X :=
    (mul_le_mul_of_nonneg_left hQR hR0.le).trans_eq ((pow_two R).symm.trans hR2)
  have hT2 : T ^ 2 = X * R := by
    change (R * Q) ^ 2 = X * R
    rw [mul_pow, hR2, hQ2]
  refine ⟨T, hT, hTX, hT2.le, ?_⟩
  intro u hu huX
  have hT1 : 1 ≤ T := le_trans (by norm_num) hT
  have hu1 : 1 ≤ u := hT1.trans hu
  have hT0 : 0 < T := zero_lt_one.trans_le hT1
  have hu0 : 0 < u := zero_lt_one.trans_le hu1
  have hlu := Real.log_le_log hu0 huX
  have hlR : Real.log R = Real.log X / 2 := Real.log_sqrt hX0.le
  have hlQ : Real.log Q = Real.log R / 2 := Real.log_sqrt hR0.le
  have hl : Real.log u ≤ 2 * R := by
    linarith only [hlu, hlR, Real.log_le_sub_one_of_pos hR0]
  -- The eighth root bound absorbs both logarithms in the numerator.
  have hlT : Real.log (u * T) ≤ 16 * Real.sqrt Q := by
    rw [Real.log_mul hu0.ne' hT0.ne']
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hQ0)
    rw [Real.log_sqrt hQ0.le] at h
    linarith only [hlu, Real.log_le_log hT0 hTX, hlR, hlQ, h]
  have hlog2 : Real.log (u * T) ^ 2 ≤ 256 * Q := calc
    _ ≤ (16 * Real.sqrt Q) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hu1 hT1)) hlT 2
    _ = 256 * Q := by
      rw [mul_pow, Real.sq_sqrt hQ0.le]
      norm_num
  have hmain : u * Real.log (u * T) ^ 2 / T ≤ 256 * R := by
    apply (div_le_iff₀ hT0).mpr
    calc
      _ ≤ X * (256 * Q) := mul_le_mul huX hlog2 (sq_nonneg _) hX0.le
      _ = R ^ 2 * (256 * Q) := congrArg (fun z : ℝ => z * (256 * Q)) hR2.symm
      _ = 256 * R * T := by
        dsimp only [T]
        ring
  have hS : S ≤ |S| * R :=
    (le_abs_self S).trans (le_mul_of_one_le_right (abs_nonneg S) hR1)
  rw [mul_assoc A (258 + |S|) (Real.sqrt X)]
  apply mul_le_mul_of_nonneg_left _ hA
  change _ ≤ (258 + |S|) * R
  exact (add_le_add (add_le_add hmain hl) hS).trans_eq (by ring)

end RHRed.Box
