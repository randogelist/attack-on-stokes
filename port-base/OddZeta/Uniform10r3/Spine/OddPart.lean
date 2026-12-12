import OddZeta.Uniform10r3.Spine.Pearson

/-! Pairing consecutive degrees to read the odd part in the square variable. -/
noncomputable section
namespace UniformOddZeta

/-- Pair the terms of a finite expansion before division. Valid even at zero. -/
theorem odd_part_truncation (p : Polynomial ℝ) (x : ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range (2 * m), (p.coeff i * x ^ i - p.coeff i * (-x) ^ i)) =
      (∑ i ∈ Finset.range m, (2 * p.coeff (2 * i + 1)) * (x ^ 2) ^ i) * x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * m.succ = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    rw [pow_succ x (2 * m), pow_succ (-x) (2 * m),
      pow_mul x 2 m, pow_mul (-x) 2 m, neg_sq]
    ring

/-- The odd part divided by x is evaluated by an even polynomial in x. -/
theorem odd_part_eval (p : Polynomial ℝ) (N : ℕ) (hp : p.natDegree ≤ 2 * N + 1)
    (x : ℝ) (hx : x ≠ 0) :
    (p.eval x - p.eval (-x)) / x =
      ∑ i ∈ Finset.range (N + 1), (2 * p.coeff (2 * i + 1)) * (x ^ 2) ^ i := by
  have hn : p.natDegree < 2 * (N + 1) := by omega
  apply (div_eq_iff hx).mpr
  rw [Polynomial.eval_eq_sum_range' hn x, Polynomial.eval_eq_sum_range' hn (-x),
    ← Finset.sum_sub_distrib]
  exact odd_part_truncation p x (N + 1)

end UniformOddZeta
