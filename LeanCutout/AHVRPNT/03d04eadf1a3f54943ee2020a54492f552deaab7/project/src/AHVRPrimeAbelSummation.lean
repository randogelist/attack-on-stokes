import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Finite Dirichlet sums and their exact integral remainder. -/

noncomputable section

namespace AHVR.PrimeReconstruction

/-- Finite Abel summation before taking a boundary limit. Taking `c` to be
the twisted von Mangoldt coefficient gives the actual partial prime sum in
terms of its summatory function. All cutoffs, including zero, are allowed. -/
theorem finite_dirichlet_partial_summation (c : ℕ → ℂ) (hc : c 0 = 0)
    (X : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (∑ n ∈ Finset.range (X + 1), LSeries.term c s n) =
      (X : ℂ) ^ (-s) * (∑ n ∈ Finset.Icc 0 X, c n) -
        ∫ t in Set.Ioc (1 : ℝ) X,
          (deriv (fun u : ℝ => (u : ℂ) ^ (-s)) t) *
            ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n := by
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) X) :
      DifferentiableAt ℝ (fun u : ℝ => (u : ℂ) ^ (-s)) t :=
    differentiableAt_id.ofReal_cpow_const (zero_lt_one.trans_le ht.1).ne'
      (neg_ne_zero.mpr (Complex.ne_zero_of_re_pos hs))
  have hint : MeasureTheory.IntegrableOn (deriv (fun u : ℝ => (u : ℂ) ^ (-s)))
      (Set.Icc (1 : ℝ) X) := by
    apply ContinuousOn.integrableOn_Icc
    have hc : ContinuousOn (fun t : ℝ => -s * (t : ℂ) ^ (-s - 1)) (Set.Icc 1 (X : ℝ)) :=
      continuousOn_const.mul fun t ht =>
        (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (zero_lt_one.trans_le ht.1).ne')).continuousWithinAt
    exact hc.congr fun t ht => Complex.deriv_ofReal_cpow_const (zero_lt_one.trans_le ht.1).ne'
      (neg_ne_zero.mpr (Complex.ne_zero_of_re_pos hs))
  have hAbel := sum_mul_eq_sub_integral_mul₀' c hc X hdiff hint
  rw [Nat.range_succ_eq_Icc_zero]
  calc
    _ = ∑ n ∈ Finset.Icc 0 X, (n : ℂ) ^ (-s) * c n := by
      apply Finset.sum_congr rfl
      intro n _
      rw [LSeries.term_def₀ hc, mul_comm]
    _ = _ := by simpa only [Complex.ofReal_natCast] using hAbel

end AHVR.PrimeReconstruction
