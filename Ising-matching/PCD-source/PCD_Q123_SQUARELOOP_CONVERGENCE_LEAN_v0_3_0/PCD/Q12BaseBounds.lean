import PCD.Q12Defs

namespace PCD

noncomputable section

/-- Rational enclosure of log(2), certified solely by finite exponential sums. -/
theorem log_two_bounds :
    rat 6931471805599 10000000000000 < Real.log 2 ∧
    Real.log 2 < rat 6931471805600 10000000000000 := by
  constructor
  · apply (Real.lt_log_iff_exp_lt
      (x := rat 6931471805599 10000000000000) (y := (2 : ℝ)) (by norm_num)).2
    calc
      Real.exp (rat 6931471805599 10000000000000) ≤
          (∑ m ∈ Finset.range 16, (rat 6931471805599 10000000000000) ^ m / m.factorial) +
            (rat 6931471805599 10000000000000) ^ 16 * (16 + 1) /
              (Nat.factorial 16 * 16) := by
        exact Real.exp_bound' (by norm_num [rat]) (by norm_num [rat]) (by norm_num)
      _ < (2 : ℝ) := by
        norm_num [rat, Finset.sum_range_succ, Nat.factorial]
  · apply (Real.log_lt_iff_lt_exp
      (x := (2 : ℝ)) (y := rat 6931471805600 10000000000000) (by norm_num)).2
    calc
      (2 : ℝ) < ∑ m ∈ Finset.range 16,
          (rat 6931471805600 10000000000000) ^ m / m.factorial := by
        norm_num [rat, Finset.sum_range_succ, Nat.factorial]
      _ ≤ Real.exp (rat 6931471805600 10000000000000) := by
        exact Real.sum_le_exp_of_nonneg (by norm_num [rat]) 16

/-- A reusable eleven-term exponential certificate. All numerical premises
in the dimensional rows are exact rational inequalities. -/
theorem q12_exp_enclosure (x a b l u : ℝ)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hax : a < x) (hxb : x < b)
    (hl : l < ∑ m ∈ Finset.range 11, a ^ m / m.factorial)
    (hu : (∑ m ∈ Finset.range 11, b ^ m / m.factorial) +
      b ^ 11 * (11 + 1) / (Nat.factorial 11 * 11) < u) :
    l < Real.exp x ∧ Real.exp x < u := by
  constructor
  · exact (hl.trans_le (Real.sum_le_exp_of_nonneg ha0 11)).trans
      (Real.exp_strictMono hax)
  · exact (Real.exp_strictMono hxb).trans_le
      ((Real.exp_bound' hb0 hb1 (by norm_num : (0 : Nat) < 11)).trans (le_of_lt hu))

/-- The odds-to-probability map strictly preserves nonnegative intervals. -/
theorem q12_odds_lt_of_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    x / (1 + x) < y / (1 + y) := by
  apply (div_lt_div_iff₀ (by linarith : 0 < 1 + x)
    (by linarith : 0 < 1 + y)).2
  nlinarith

/-- Propagate an exponential certificate through a positive tree activity. -/
theorem q12_probability_enclosure (v x eL eU pL pU : ℝ)
    (hv : 0 < v) (heL0 : 0 ≤ eL)
    (heL : eL < Real.exp x) (heU : Real.exp x < eU)
    (hpL : pL < v * eL / (1 + v * eL))
    (hpU : v * eU / (1 + v * eU) < pU) :
    pL < v * Real.exp x / (1 + v * Real.exp x) ∧
    v * Real.exp x / (1 + v * Real.exp x) < pU := by
  constructor
  · exact hpL.trans (q12_odds_lt_of_lt (mul_nonneg hv.le heL0)
      (mul_lt_mul_of_pos_left heL hv))
  · exact (q12_odds_lt_of_lt (mul_nonneg hv.le (Real.exp_nonneg x))
      (mul_lt_mul_of_pos_left heU hv)).trans hpU

end
end PCD
