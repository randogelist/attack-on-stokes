import Mathlib

/-! ## Prime-band decomposition of rational content -/

namespace KTheta.Ledger

open scoped BigOperators

/-- The support of the ordinary natural factorization contains precisely
the primes with a nonzero exponent (and is empty for zero and one). -/
noncomputable def natBand (k : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℝ :=
  ∑ p ∈ k.factorization.support.filter P,
    (k.factorization p : ℝ) * Real.log (p : ℝ)

/-- The signed band sum for a rational uses numerator and denominator
factorization supports separately. -/
noncomputable def band (q : ℚ) (P : ℕ → Prop) [DecidablePred P] : ℝ :=
  natBand q.num.natAbs P - natBand q.den P

noncomputable def small (n : ℕ) (q : ℚ) : ℝ :=
  band q (fun p => 108*p ≤ n)

noncomputable def mid (n : ℕ) (q : ℚ) : ℝ :=
  band q (fun p => n < 108*p ∧ p ≤ 3*n)

noncomputable def high (n : ℕ) (q : ℚ) : ℝ :=
  band q (fun p => 3*n < p)

theorem nat_partition (n k : ℕ) :
    natBand k (fun p => 108*p ≤ n) +
    natBand k (fun p => n < 108*p ∧ p ≤ 3*n) +
    natBand k (fun p => 3*n < p) = Real.log (k : ℝ) := by
  classical
  rw [Real.log_nat_eq_sum_factorization k]
  unfold natBand
  change _ = ∑ p ∈ k.factorization.support,
    (k.factorization p : ℝ) * Real.log (p : ℝ)
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hs : 108*p ≤ n
  · have hm : ¬ n < 108*p := by omega
    have hh : ¬ 3*n < p := by omega
    simp [hs, hm, hh]
  · have hm : n < 108*p := by omega
    by_cases hc : p ≤ 3*n
    · have hh : ¬ 3*n < p := by omega
      simp [hs, hm, hc, hh]
    · have hh : 3*n < p := by omega
      simp [hs, hm, hc, hh]

/-- Exact three-range decomposition of the logarithm at every positive
rational, including q=1 and an empty range. -/
theorem sum_eq (n : ℕ) (q : ℚ) (hq : 0 < q) :
    small n q + mid n q + high n q = Real.log (q : ℝ) := by
  have hden : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hdiv : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [Rat.cast_def] at hdiv
  have hnum : (0 : ℝ) < (q.num : ℝ) :=
    (div_pos_iff_of_pos_right hden).mp hdiv
  have hn : (0 : ℤ) ≤ q.num := by exact_mod_cast hnum.le
  have habs : (q.num.natAbs : ℝ) = (q.num : ℝ) := by
    rw [Nat.cast_natAbs, abs_of_nonneg hn]
  have hlog : Real.log (q.num.natAbs : ℝ) - Real.log (q.den : ℝ) =
      Real.log (q : ℝ) := by
    rw [habs, Rat.cast_def, Real.log_div hnum.ne' hden.ne']
  rw [← hlog]
  unfold small mid high band
  linarith only [nat_partition n q.num.natAbs, nat_partition n q.den]

end KTheta.Ledger
