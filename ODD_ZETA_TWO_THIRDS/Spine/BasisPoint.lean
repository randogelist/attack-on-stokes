import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace OddZetaTwoThirds

private theorem log_basis_factor : Real.log (11 * Real.exp 1) ≤ 4 := by
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 11)
    (by norm_num : (11 : ℝ) ≤ 2^4)
  rw [Real.log_pow] at h
  simp only [Nat.cast_ofNat] at h
  rw [Real.log_mul (by norm_num : (11 : ℝ) ≠ 0) (Real.exp_pos 1).ne', Real.log_exp]
  have h₂ : Real.log 2 ≤ 3 / 4 := Real.log_two_lt_d9.le.trans (by norm_num)
  linarith only [h, h₂]

/-- In [M], S is sn and Q is q+n. The estimate retains the natural
quotient in the final exponent, so it also holds for odd S. -/
theorem basis_point_coefficient {S Q : ℕ} {E : ℝ} (hE : 1 ≤ E)
    (hcost : 40001 * E ≤ (S : ℝ) / 1000) (hQ : Q ≤ S / 50) :
    2 * Real.exp (40000 * E) * (1 / (2 : ℝ)^S) * (11 * Real.exp 1)^Q ≤
      Real.exp (-((S / 2 : ℕ) : ℝ)) := by
  have hQ' : (Q : ℝ) * 50 ≤ (S : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right 50 hQ).trans (Nat.div_mul_le_self S 50)
  have hhalf : ((S / 2 : ℕ) : ℝ) * 2 ≤ (S : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self S 2
  have hlo : (2 : ℝ) / 3 ≤ Real.log 2 := le_trans (by norm_num) Real.log_two_gt_d9.le
  have hhi : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hloss := mul_le_mul_of_nonneg_left log_basis_factor (Nat.cast_nonneg Q : 0 ≤ (Q : ℝ))
  have hgain := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg S : 0 ≤ (S : ℝ))
  have ht : (0 : ℝ) < 2 := by norm_num
  have he := Real.exp_pos (40000 * E)
  have hd := pow_pos ht S
  have hi := div_pos zero_lt_one hd
  have hb := pow_pos (mul_pos (by norm_num : (0 : ℝ) < 11) (Real.exp_pos 1)) Q
  have hf := mul_pos (mul_pos ht he) hi
  apply (Real.log_le_log_iff (mul_pos hf hb) (Real.exp_pos (-((S / 2 : ℕ) : ℝ)))).mp
  rw [Real.log_mul hf.ne' hb.ne', Real.log_mul (mul_pos ht he).ne' hi.ne',
    Real.log_mul ht.ne' he.ne', Real.log_div one_ne_zero hd.ne', Real.log_one,
    Real.log_pow 2 S, Real.log_pow (11 * Real.exp 1) Q, Real.log_exp, Real.log_exp]
  linarith only [hE, hcost, hQ', hhalf, hhi, hloss, hgain]

/-- BX05 [M], with the spatial exponent already collected. -/
theorem basis_point_bound {s n q D : ℕ} {E z v : ℝ}
    (hz : 10 ≤ z) (hE : 1 ≤ E) (hcost : 40001 * E ≤ ((s * n : ℕ) : ℝ) / 1000)
    (hq : q + n ≤ s * n / 50) (hD : (D + 1) * n ≤ s * n / 1000)
    (hv : v ≤ 2 * Real.exp (40000 * E) * (1 / (2 : ℝ)^(s * n)) *
      (11 * Real.exp 1)^(q + n) * (10 / z)^(s * n - ((D + 1) * n + q + n))) :
    v ≤ Real.exp (-((s * n / 2 : ℕ) : ℝ)) * (10 / z)^(s * n / 2) := by
  have hz₀ : 0 < z := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10) hz
  have hbase : 0 ≤ 10 / z := (div_pos (by norm_num) hz₀).le
  have hone : 10 / z ≤ 1 := (div_le_one₀ hz₀).mpr hz
  have hdegree : s * n / 2 ≤ s * n - ((D + 1) * n + q + n) := by omega
  exact hv.trans (mul_le_mul (basis_point_coefficient hE hcost hq)
    (pow_le_pow_of_le_one hbase hone hdegree) (pow_nonneg hbase _) (Real.exp_pos _).le)

/-- The same estimate before cancellation of the opposing spatial powers.
Here v can be the absolute value of a scaled summand. -/
theorem basis_point_of_product {s n q D : ℕ} {E z v : ℝ}
    (hz : 10 ≤ z) (hE : 1 ≤ E) (hcost : 40001 * E ≤ ((s * n : ℕ) : ℝ) / 1000)
    (hq : q + n ≤ s * n / 50) (hD : (D + 1) * n ≤ s * n / 1000)
    (hv : v ≤ 2 * Real.exp (40000 * E) * (1 / (2 : ℝ)^(s * n)) *
      (11 * Real.exp 1)^(q + n) * (10 / z)^(s * n) * (z / 10)^((D + 1) * n + q + n)) :
    v ≤ Real.exp (-((s * n / 2 : ℕ) : ℝ)) * (10 / z)^(s * n / 2) := by
  have hz₀ : 0 < z := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10) hz
  have hbase : 0 < 10 / z := div_pos (by norm_num) hz₀
  have hinv : z / 10 = (10 / z)⁻¹ := by rw [← one_div, one_div_div]
  have hdegree : (D + 1) * n + q + n ≤ s * n := by omega
  rw [mul_assoc _ ((10 / z)^(s * n)) _, hinv, inv_pow,
    ← pow_sub₀ _ hbase.ne' hdegree] at hv
  exact basis_point_bound hz hE hcost hq hD hv

end OddZetaTwoThirds
