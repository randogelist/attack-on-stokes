import RHCriterion

/-! A conditional reduction to weighted finite sums at square cutoffs.
The constant and the starting index may depend on both d and k. -/

namespace RHRed

open Filter

/-- Smoothed sum of the nonnegative weights in the residue class 1 modulo 18480.
The normalization here agrees with the finite expansion of the prime error. -/
noncomputable def squareSum (d : Nat.Primes) (n : ℕ) : ℝ :=
  ∑ ν ∈ Finset.Icc 1 (n ^ 2),
    lambdaClass d.1 18480 ν * ((n : ℝ) ^ 2 / ν - 1)⁺ / (n : ℝ) ^ 2

/-- One-sided bounds only at squares, with a countable family of exponents.
Each sum is finite. The assertion concerns all sufficiently large n. -/
def SquareBound : Prop :=
  ∀ d : Nat.Primes, (d.1 : ZMod 18480) = 9239 →
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      squareSum d n - Real.log ((n : ℝ) ^ 2) / (Nat.totient 18480 : ℝ) -
        (logDerivMean d.1 18480 1).re ≤
      C * ((n : ℝ) ^ 2) ^ (1 / ((k : ℝ) + 1) - 1 / 2)

/-- Use n² as a common cutoff. Replacing x by n² increases each weight. -/
private theorem compareSum (d : Nat.Primes) {x : ℝ} {n : ℕ}
    (hx : 0 < x) (hxn : x ≤ (n : ℝ) ^ 2) :
    primeError d.1 18480 x ≤
      squareSum d n - Real.log x / (Nat.totient 18480 : ℝ) -
        (logDerivMean d.1 18480 1).re := by
  have hcut : x ≤ ((n ^ 2 : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact hxn
  rw [primeError_eq_sum (n ^ 2) hx hcut]
  simp only [squareSum, Nat.cast_pow]
  refine sub_le_sub (sub_le_sub ?_ le_rfl) le_rfl
  refine Finset.sum_le_sum fun ν _ ↦ div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (lambdaClass_nonneg_and_abs_le d.1 18480 ν).1)
    (sq_nonneg _)
  rw [posPart_def, posPart_def]
  exact sup_le_sup (sub_le_sub le_rfl ((one_le_div hx).2 hxn)) le_rfl

/-- The change in the logarithmic main term from rounding √x upward. -/
private theorem logLoss {x : ℝ} {n : ℕ} (hx : 0 < x)
    (hlo : Real.sqrt x ≤ (n : ℝ)) (hhi : (n : ℝ) ≤ Real.sqrt x + 1) :
    Real.log ((n : ℝ) ^ 2) / (Nat.totient 18480 : ℝ) -
      Real.log x / (Nat.totient 18480 : ℝ) ≤ 2 * (1 / Real.sqrt x) := by
  have hs := Real.sqrt_pos.2 hx
  have hn := hs.trans_le hlo
  have hq : (n : ℝ) / Real.sqrt x ≤ 1 + 1 / Real.sqrt x := by
    apply (div_le_iff₀ hs).2
    rw [add_mul, one_mul, div_mul_cancel₀ _ hs.ne']
    exact hhi
  have hlog := Real.log_le_sub_one_of_pos (div_pos hn hs)
  rw [Real.log_div hn.ne' hs.ne', Real.log_sqrt hx.le] at hlog
  have hφ : 1 ≤ (Nat.totient 18480 : ℝ) := by
    have hnat : 1 ≤ Nat.totient 18480 := Nat.totient_pos.mpr (by decide)
    exact_mod_cast hnat
  rw [← sub_div]
  apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hφ)).2
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hφ)
  rw [Real.log_pow, Nat.cast_ofNat]
  linarith only [hlog, hq]

/-- For each requested exponent, use a smaller one on the squares. The gap
absorbs both the multiplicative constant and the change in the main term. -/
theorem fixedBound_of_squareBound (H : SquareBound) : RHInterchange.FixedPrimeBound := by
  intro d hd ε hε
  have hε' : 0 < 4 * ε := by linarith [hε.1]
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε'
  obtain ⟨C, hC, h⟩ := H d hd k
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ((N : ℝ) ^ 2),
    (tendsto_rpow_atTop hε').eventually (eventually_ge_atTop (C + 2))] with x hx hxN hlarge
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  let n := ⌈Real.sqrt x⌉₊
  have hlo : Real.sqrt x ≤ (n : ℝ) := Nat.le_ceil _
  have hhi : (n : ℝ) ≤ Real.sqrt x + 1 :=
    (Nat.ceil_lt_add_one (Real.sqrt_nonneg x)).le
  have hxn : x ≤ (n : ℝ) ^ 2 := by
    exact (Real.sq_sqrt hx0.le).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg x) hlo 2)
  have hn : N ≤ n := by
    have hcast : (N : ℝ) ≤ (n : ℝ) :=
      (sq_le_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp (hxN.trans hxn)
    exact_mod_cast hcast
  have hpow : ((n : ℝ) ^ 2) ^ (1 / ((k : ℝ) + 1) - 1 / 2) ≤ x ^ (4 * ε - 1 / 2) :=
    (Real.rpow_le_rpow_of_exponent_le (hx.trans hxn) (sub_le_sub hk.le le_rfl)).trans
      (Real.rpow_le_rpow_of_nonpos hx0 hxn (by linarith [hε.2]))
  have hroot : 1 / Real.sqrt x ≤ x ^ (4 * ε - 1 / 2) := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hfinal : (C + 2) * x ^ (4 * ε - 1 / 2) ≤ x ^ (8 * ε + (2 : ℝ)⁻¹ - 1) := by
    calc
      _ ≤ x ^ (4 * ε) * x ^ (4 * ε - 1 / 2) :=
        mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hx0.le _)
      _ = _ := by
        rw [← Real.rpow_add hx0]
        congr 1
        ring
  have hsum := (hN n hn).trans (mul_le_mul_of_nonneg_left hpow hC)
  have hlog := (logLoss hx0 hlo hhi).trans (mul_le_mul_of_nonneg_left hroot (by norm_num))
  linarith only [compareSum d hx0 hxn, hsum, hlog, hfinal]

/-- The finite-sum estimate at the squares is the remaining hypothesis. -/
theorem fromSquareBound (H : SquareBound) : _root_.RiemannHypothesis :=
  RHInterchange.fromFixedBound (fixedBound_of_squareBound H)

end RHRed
