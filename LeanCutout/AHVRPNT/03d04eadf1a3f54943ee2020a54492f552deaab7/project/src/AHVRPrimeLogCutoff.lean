import AHVRPrimeCoefficients

/-! Exact removal of logarithmic smoothing at an integer cutoff. -/

noncomputable section

namespace AHVR.PrimeReconstruction

/-- The logarithmically weighted twisted prime-power sum. The weight at
the upper endpoint is zero. -/
def logWeightedPrimeSum {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (X + 1),
    twistCoeff χ n * (Real.log ((X : ℝ) / n) : ℂ)

/-- Taking the difference of two consecutive weighted sums recovers the
sharp cutoff multiplied by the spacing of their logarithms. -/
theorem logWeightedPrimeSum_succ_sub {q : ℕ} (χ : DirichletCharacter ℂ q)
    {N : ℕ} (hN : 1 ≤ N) :
    logWeightedPrimeSum χ (N+1) - logWeightedPrimeSum χ N =
      (Real.log (((N : ℝ)+1)/N) : ℂ) * psiSum χ N := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : 0 < (N : ℝ) + 1 := by linarith
  have hcut : logWeightedPrimeSum χ (N+1) =
      ∑ n ∈ Finset.range (N+1),
        twistCoeff χ n * (Real.log (((N : ℝ)+1)/n) : ℂ) := by
    rw [logWeightedPrimeSum, Finset.sum_range_succ]
    simp only [Nat.cast_add, Nat.cast_one, div_self hN1.ne', Real.log_one,
      Complex.ofReal_zero, mul_zero, add_zero]
  have hsum : psiSum χ (N : ℝ) = ∑ n ∈ Finset.range (N+1), twistCoeff χ n := by
    simp only [psiSum, Nat.floor_natCast, Nat.range_succ_eq_Icc_zero]
  rw [hcut, logWeightedPrimeSum, hsum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : n = 0
  · simp [hn, twistCoeff_zero]
  · have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hlog : Real.log (((N : ℝ)+1)/n) - Real.log ((N : ℝ)/n) =
        Real.log (((N : ℝ)+1)/N) := by
      rw [Real.log_div hN1.ne' hn0, Real.log_div hN0.ne' hn0,
        Real.log_div hN1.ne' hN0.ne']
      ring
    rw [← mul_sub, ← Complex.ofReal_sub, hlog, mul_comm]

theorem psiSum_eq_logWeightedPrimeSum_difference {q : ℕ} (χ : DirichletCharacter ℂ q)
    {N : ℕ} (hN : 1 ≤ N) :
    psiSum χ N = (logWeightedPrimeSum χ (N+1) - logWeightedPrimeSum χ N) /
      (Real.log (((N : ℝ)+1)/N) : ℂ) := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hr : 1 < ((N : ℝ)+1)/N := (one_lt_div hN0).2 (by linarith)
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (Real.log_pos hr).ne')).2
  rw [logWeightedPrimeSum_succ_sub χ hN, mul_comm]

end AHVR.PrimeReconstruction
