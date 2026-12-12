import Mathlib

open scoped BigOperators

/-! ## Integer-polynomial denominator criterion -/

open Polynomial Filter

namespace KTheta.Criterion

/-- The arithmetic and analytic estimates meet at this precise bound on integer polynomials. -/
def EstimateAt (x : ℝ) (P : ℕ → Polynomial ℤ) (c : ℝ) : Prop :=
  ∀ᶠ n in atTop, (P n).natDegree ≤ 6 * n ∧
    0 < aeval x (P n) ∧
    aeval x (P n) < Real.exp (-c * (n : ℝ) ^ 2)

abbrev MainEstimate (x : ℝ) (P : ℕ → Polynomial ℤ) : Prop := EstimateAt x P (7/10)

/-- The homogenized value at an integer pair clears the rational denominator. -/
private theorem integralScaledValue (Q : Polynomial ℤ) (a : ℤ) {b d : ℕ}
    (hb : 0 < b) (hd : Q.natDegree ≤ d) :
    ∃ m : ℤ, (m : ℝ) = (b : ℝ) ^ d * aeval ((a : ℝ) / (b : ℝ)) Q := by
  refine ⟨∑ k ∈ Finset.range (d + 1), Q.coeff k * a ^ k * (b : ℤ) ^ (d - k), ?_⟩
  have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hdeg : Q.natDegree < d + 1 := by omega
  symm
  rw [aeval_def, eval₂_eq_sum_range' (algebraMap ℤ ℝ) hdeg, Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have splitPow : (b : ℝ) ^ d = (b : ℝ) ^ (d - k) * (b : ℝ) ^ k := by
    rw [← pow_add]
    congr 1
    omega
  rw [splitPow, div_pow]
  change (b : ℝ) ^ (d - k) * (b : ℝ) ^ k *
    ((Q.coeff k : ℝ) * ((a : ℝ) ^ k / (b : ℝ) ^ k)) = _
  field_simp [hbr] <;> ring

/-- For any fixed positive denominator the scaled quadratic exponential eventually drops below one. -/
private theorem eventuallySmall (b : ℕ) (hb : 0 < b) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (b : ℝ) ^ (6 * n) *
      Real.exp (-c * (n : ℝ) ^ 2) < 1 := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  let T : ℝ := (6 * Real.log (b : ℝ) + 1) / c
  filter_upwards [eventually_ge_atTop (max 1 ⌈T⌉₊)] with n hn
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hceil : ⌈T⌉₊ ≤ n := (le_max_right _ _).trans hn
  have hT : T ≤ (n : ℝ) := (Nat.le_ceil T).trans (by exact_mod_cast hceil)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcN : 6 * Real.log (b : ℝ) + 1 ≤ (n : ℝ)*c :=
    (div_le_iff₀ hc).mp hT
  have hquad := mul_le_mul_of_nonneg_right hcN hnR.le
  have hrewrite : (b : ℝ) ^ (6 * n) * Real.exp (-c * (n : ℝ) ^ 2) =
      Real.exp (6 * (n : ℝ) * Real.log (b : ℝ) - c * (n : ℝ) ^ 2) := by
    rw [← Real.exp_log (pow_pos hbR (6 * n)), ← Real.exp_add, Real.log_pow]
    congr 1 <;> push_cast <;> ring
  rw [hrewrite, Real.exp_lt_one_iff]
  nlinarith [hquad]

theorem irrational_of_estimateAt (x : ℝ) (P : ℕ → Polynomial ℤ) {c : ℝ} (hc : 0 < c)
    (h : EstimateAt x P c) : Irrational x := by
  rintro ⟨q, hqx⟩
  have hx : x = (q.num : ℝ) / (q.den : ℝ) := by rw [← hqx, Rat.cast_def]
  unfold EstimateAt at h
  obtain ⟨n, ⟨hdeg, hpos, hup⟩, hsmall⟩ := (h.and (eventuallySmall q.den q.den_pos hc)).exists
  obtain ⟨m, hm⟩ := integralScaledValue (P n) q.num q.den_pos hdeg
  rw [← hx] at hm
  have hbR : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hposR : (0 : ℝ) < m := by
    rw [hm]
    exact mul_pos (pow_pos hbR _) hpos
  have hposZ : (0 : ℤ) < m := by exact_mod_cast hposR
  have honeZ : (1 : ℤ) ≤ m := by omega
  have hone : (1 : ℝ) ≤ m := by exact_mod_cast honeZ
  have hlt : (m : ℝ) < 1 := by
    rw [hm]
    exact (mul_le_mul_of_nonneg_left hup.le (pow_nonneg hbR.le _)).trans_lt hsmall
  exact (not_lt_of_ge hone) hlt

theorem irrational_of_mainEstimate (x : ℝ) (P : ℕ → Polynomial ℤ) (h : MainEstimate x P) :
    Irrational x := irrational_of_estimateAt x P (by norm_num : (0:ℝ)<7/10) h

theorem irrational_actual_of_mainEstimate (P : ℕ → Polynomial ℤ)
    (h : MainEstimate (riemannZeta 5).re P) : Irrational (riemannZeta 5).re :=
  irrational_of_mainEstimate (riemannZeta 5).re P h

end KTheta.Criterion
