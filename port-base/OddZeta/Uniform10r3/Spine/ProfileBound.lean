import OddZeta.Uniform10r3.Spine.ProfileCoeff
import OddZeta.Uniform10r3.Spine.ProfileQuartic
import OddZeta.Uniform10r3.Spine.RealWeight

/-! Termwise bounds on the real logarithm. -/
noncomputable section
namespace UniformOddZeta.Sampling

theorem profile_log (r t : ℕ) (m : ℝ) (hm : (M t:ℝ) < m) :
    HasSum (profileCoeff r t m)
      (Real.log ((profile (M t) m)^r / (profile (poleEnd t) m)^(cutoff r))) := by
  have ha : (poleEnd t:ℝ) < m := lt_of_le_of_lt (by
    exact_mod_cast (show poleEnd t ≤ M t by unfold M poleEnd; omega)) hm
  have hp := profile_pos (M t) m hm
  have hq := profile_pos (poleEnd t) m ha
  have hh := ((profile_series (poleEnd t) m ha).mul_left (cutoff r:ℝ)).sub
    ((profile_series (M t) m hm).mul_left (r:ℝ))
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hc : profileCoeff r t m = fun n =>
      (cutoff r:ℝ) * (totalPow (poleEnd t) (2*n) / ((n:ℝ) * m^(2*n))) -
      (r:ℝ) * (totalPow (M t) (2*n) / ((n:ℝ) * m^(2*n))) := by
    funext n
    rw [profileCoeff, sub_div, mul_div_assoc, mul_div_assoc]
  rw [hc]
  simpa only [mul_neg, neg_sub_neg] using hh

private theorem four_of_nonpos (f : ℕ → ℝ) (a : ℝ) (h : HasSum f a)
    (ht : ∀ n ≥ 5, f n ≤ 0) : a ≤ ∑ j ∈ Finset.range 5, f j := by
  have he : HasSum (fun n => f (n+5)) (a - ∑ j ∈ Finset.range 5, f j) := by
    rw [hasSum_nat_add_iff 5, sub_add_cancel]
    exact h
  apply sub_nonpos.mp
  rw [← he.tsum_eq]
  exact tsum_nonpos fun n => ht _ (by omega)

theorem real_weight_le (r t : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (ht : 1 ≤ t)
    (m : ℝ) (hm : (M t:ℝ) < m) :
    ‖wc r t (m:ℂ)‖ * m^(4*halfDegree r t) ≤
      Real.exp (5 * (cutoff r:ℝ) + (r:ℝ)*M t *
        Fourier.quartic (ratio r) (((M t:ℝ)/m)^2)) / m^(2*width r+1) := by
  have ha : (poleEnd t:ℝ) < m := lt_of_le_of_lt (by
    exact_mod_cast (show poleEnd t ≤ M t by unfold M poleEnd; omega)) hm
  have hp := profile_pos (M t) m hm
  have hq := profile_pos (poleEnd t) m ha
  have hm0 := lt_of_le_of_lt (Nat.cast_nonneg _) hm
  rw [wc_real_weight r t hr h3 m hm]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  have hu := four_of_nonpos _ _ (profile_log r t m hm)
    (fun n hn => profileCoeff_nonpos r t m n hr h3 ht hm (by omega))
  refine hu.trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range 5, (profileMain r t m j + (cutoff r:ℝ)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j = 0
      · subst j
        simp [profileMain, profileCoeff]
      exact profileCoeff_upper r t m j hm (by omega)
    _ = _ := by
      rw [Finset.sum_add_distrib, profile_quartic r t m h3 hm, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat, add_comm]

#print axioms UniformOddZeta.Sampling.real_weight_le
end UniformOddZeta.Sampling
