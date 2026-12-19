import OZDI_asym.FixedOdd

/-! The relative error from the moment sandwich decreases fast enough
to control the absolute error of the ratio of successive derivatives. -/

noncomputable section

namespace Secondgen.Admission.FixedOdd

private def ratioError (n : ℕ) : ℝ := 16 * ((2 : ℝ) / 3) ^ (n + 1)

private theorem ratioError_succ (n : ℕ) :
    ratioError (n + 1) = (2 / 3 : ℝ) * ratioError n := by
  unfold ratioError
  rw [pow_succ ((2 : ℝ) / 3) (n + 1)]
  ring

private theorem weighted_error (n : ℕ) (hn : 20 ≤ n) :
    ((n : ℝ) + 1) * ratioError n ≤ 21 / 300 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [ratioError]
  | succ n hn ih =>
    have hn' : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hc : (((n + 1 : ℕ) : ℝ) + 1) * (2 / 3) ≤ (n : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [hn']
    have he : 0 ≤ ratioError n := by
      unfold ratioError
      positivity
    rw [ratioError_succ, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hc he).trans ih

private theorem ratio_scale_succ (n : ℕ) :
    scale (n + 1) = ((n : ℝ) + 1) / 2 * scale n := by
  have h : 2 * scale (n + 1) = ((n : ℝ) + 1) * scale n := by
    unfold scale
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      pow_succ (2 : ℝ) (n + 1)]
    field_simp
  linarith only [h]

private theorem ratio_size_error (n : ℕ) (hn : 20 ≤ n) :
    scale n - ratioError n * scale n ≤ size n ∧
      size n ≤ scale n + ratioError n * scale n := by
  have hsum := jet_hasSum n
  rw [jet_at_three n] at hsum
  have h := moment_sandwich n hn (size n) hsum
  have he : 16 * ((n.factorial : ℝ) / 3 ^ (n + 1)) = ratioError n * scale n := by
    unfold ratioError scale
    rw [div_pow]
    field_simp
  rw [he] at h
  exact h

/-- For every n ≥ 20, the consecutive derivative norm ratio at three is
within one sixteenth of the corresponding ratio of pole terms. -/
theorem sharp_ratio (n : ℕ) (hn : 20 ≤ n) :
    |size (n + 1) / size n - ((n : ℝ) + 1) / 2| < 1 / 16 := by
  have hx : 0 < size n := (ratio_bounds n hn).1
  obtain ⟨hl, hu⟩ := ratio_size_error n hn
  obtain ⟨hl', hu'⟩ := ratio_size_error (n + 1) (by omega)
  rw [ratio_scale_succ, ratioError_succ] at hl' hu'
  have hfac : (0 : ℝ) ≤ ((n : ℝ) + 1) / 2 := by positivity
  have hw := mul_le_mul_of_nonneg_right (weighted_error n hn) (scale_pos n).le
  have hstrict : 5 / 6 * (21 / 300 * scale n) < 1 / 16 * size n := by
    linarith only [(size_bounds n hn).1, scale_pos n]
  apply abs_lt.mpr
  constructor
  · rw [lt_sub_iff_add_lt]
    apply (lt_div_iff₀ hx).mpr
    have hh := mul_le_mul_of_nonneg_left hu hfac
    nlinarith only [hl', hh, hw, hstrict]
  · rw [sub_lt_iff_lt_add]
    apply (div_lt_iff₀ hx).mpr
    have hh := mul_le_mul_of_nonneg_left hl hfac
    nlinarith only [hu', hh, hw, hstrict]

end Secondgen.Admission.FixedOdd

end
