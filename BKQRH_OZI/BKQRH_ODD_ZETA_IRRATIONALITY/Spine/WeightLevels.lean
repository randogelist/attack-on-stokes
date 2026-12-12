import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.PrimePairs

/-!
# Truncate the whole-base weight by divisibility levels

Index `h` tests divisibility by the power `h + 1`. The finite partial sum
stops changing when the cutoff reaches the whole-base valuation. The
relative error estimate is uniform in p, including primes of zero weight.
-/

noncomputable section

open Filter
open scoped BigOperators Topology

namespace BKQ

def levelCoeff (k h : ℕ) : ℝ :=
  (1 - 1 / (oddOrder k : ℝ) ^ 5) * (1 / (oddOrder k : ℝ) ^ 5) ^ h

def levelTest (k h p : ℕ) : ℝ :=
  if oddOrder k ^ (h + 1) ∣ p - 1 then 1 else 0

private theorem level_ratio (k : ℕ) :
    0 ≤ 1 / (oddOrder k : ℝ) ^ 5 ∧ 1 / (oddOrder k : ℝ) ^ 5 < 1 := by
  have hg : (1 : ℝ) < oddOrder k := by
    exact_mod_cast (show 1 < oddOrder k by unfold oddOrder; omega)
  have hpow : (1 : ℝ) < (oddOrder k : ℝ) ^ 5 := one_lt_pow₀ hg (by norm_num)
  refine ⟨div_nonneg zero_le_one (zero_le_one.trans hpow.le), ?_⟩
  simpa only [div_one] using one_div_lt_one_div_of_lt zero_lt_one hpow

theorem levelCoeff_nonneg (k h : ℕ) : 0 ≤ levelCoeff k h :=
  mul_nonneg (sub_nonneg.mpr (level_ratio k).2.le) (pow_nonneg (level_ratio k).1 h)

theorem primeWeight_geometric (k p : ℕ) :
    primeWeight k p =
      1 - (1 / (oddOrder k : ℝ) ^ 5) ^ padicValNat (oddOrder k) (p - 1) := by
  rw [primeWeight, div_pow, one_pow, ← pow_mul]

/-- Exact formula for every finite truncation, using no primality of the base. -/
theorem level_sum (k p H : ℕ) (hp : 1 < p) :
    (∑ h ∈ Finset.range H, levelCoeff k h * levelTest k h p) =
      1 - (1 / (oddOrder k : ℝ) ^ 5) ^ min H (padicValNat (oddOrder k) (p - 1)) := by
  let v := padicValNat (oddOrder k) (p - 1)
  let q : ℝ := 1 / (oddOrder k : ℝ) ^ 5
  change (∑ h ∈ Finset.range H, levelCoeff k h * levelTest k h p) = 1 - q ^ min H v
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.sum_range_succ, ih]
    have hdiv : oddOrder k ^ (H + 1) ∣ p - 1 ↔ H + 1 ≤ v :=
      wholeBase_iff k (H + 1) (p - 1) (by omega)
    by_cases h : H + 1 ≤ v
    · have ht : levelTest k H p = 1 := if_pos (hdiv.mpr h)
      rw [ht, mul_one, min_eq_left (show H ≤ v by omega), min_eq_left h]
      change 1 - q ^ H + (1 - q) * q ^ H = 1 - q ^ (H + 1)
      rw [pow_succ q H]
      ring
    · have ht : levelTest k H p = 0 := if_neg (mt hdiv.mp h)
      rw [ht, mul_zero, add_zero, min_eq_right (show v ≤ H by omega),
        min_eq_right (show v ≤ H + 1 by omega)]

theorem level_exact (k p H : ℕ) (hp : 1 < p)
    (hv : padicValNat (oddOrder k) (p - 1) ≤ H) :
    (∑ h ∈ Finset.range H, levelCoeff k h * levelTest k h p) = primeWeight k p := by
  rw [level_sum k p H hp, min_eq_right hv, primeWeight_geometric]

/-- The truncation loses at most q^H times the full weight. -/
theorem level_error_sharp (k p H : ℕ) (hp : 1 < p) :
    |primeWeight k p - ∑ h ∈ Finset.range H, levelCoeff k h * levelTest k h p| ≤
      (1 / (oddOrder k : ℝ) ^ 5) ^ H * primeWeight k p := by
  let q : ℝ := 1 / (oddOrder k : ℝ) ^ 5
  let v := padicValNat (oddOrder k) (p - 1)
  have hq : 0 ≤ q ∧ q < 1 := level_ratio k
  rcases le_total H v with h | h
  · rw [level_sum k p H hp, primeWeight_geometric]
    change |(1 - q ^ v) - (1 - q ^ min H v)| ≤ q ^ H * (1 - q ^ v)
    rw [min_eq_left h]
    have hv : q ^ v ≤ q ^ H := pow_le_pow_of_le_one hq.1 hq.2.le h
    have hm : q ^ H * q ^ v ≤ q ^ v :=
      mul_le_of_le_one_left (pow_nonneg hq.1 v) (pow_le_one₀ hq.1 hq.2.le)
    rw [abs_of_nonneg (by linarith only [hv] : 0 ≤ (1 - q ^ v) - (1 - q ^ H))]
    linarith only [hm]
  · rw [level_exact k p H hp h, sub_self, abs_zero]
    exact mul_nonneg (pow_nonneg hq.1 H) (primeWeight_nonneg k p)

theorem level_error (k p H : ℕ) (hp : 1 < p) :
    |primeWeight k p - ∑ h ∈ Finset.range H, levelCoeff k h * levelTest k h p| ≤
      (1 / (oddOrder k : ℝ) ^ 5) ^ H * (2 * primeWeight k p) := by
  refine (level_error_sharp k p H hp).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith only [primeWeight_nonneg k p])
    (pow_nonneg (level_ratio k).1 H)

theorem level_decay (k : ℕ) :
    Tendsto (fun H : ℕ => (1 / (oddOrder k : ℝ) ^ 5) ^ H) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (level_ratio k).1 (level_ratio k).2

end BKQ

end
