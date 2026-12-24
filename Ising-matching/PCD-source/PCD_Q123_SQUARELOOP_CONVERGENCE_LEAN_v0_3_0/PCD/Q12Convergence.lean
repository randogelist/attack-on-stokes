import PCD.Q12ModelBounds
import PCD.ExpConvergence
import PCD.OddsEnclosures

namespace PCD

noncomputable section

open Filter Convergence
open scoped Topology

/-- Taylor lower approximation to the fixed square-loop model. -/
def q12TaylorLower (d q n : ℕ) : ℝ :=
  oddsMap (vB12 d q * expTaylor n (deltaSquare12 d q))

/-- Taylor upper approximation to the fixed square-loop model. -/
def q12TaylorUpper (d q n : ℕ) : ℝ :=
  oddsMap (vB12 d q * expUpper n (deltaSquare12 d q))

theorem q12_taylor_enclosure (d q : ℕ) (hd3 : 3 ≤ d) (hd11 : d ≤ 11)
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (n : ℕ) :
    q12TaylorLower d q n ≤ pSquare12 d q ∧ pSquare12 d q ≤ q12TaylorUpper d q n := by
  rcases q12_model_bounds d q hd3 hd11 hq1 hq2 with ⟨hv, _, ht0, ht1⟩
  have hs : 0 ≤ expTaylor n (deltaSquare12 d q) := by
    unfold expTaylor
    exact Finset.sum_nonneg (fun k _ =>
      div_nonneg (pow_nonneg ht0 k) (Nat.cast_nonneg _))
  have hlow := expTaylor_le_exp n (deltaSquare12 d q) ht0
  have hupp := exp_le_expUpper n (deltaSquare12 d q) ht0 ht1
  constructor
  · change oddsMap (vB12 d q * expTaylor n (deltaSquare12 d q)) ≤
      oddsMap (vB12 d q * Real.exp (deltaSquare12 d q))
    exact oddsMap_le_of_le (mul_nonneg hv.le hs)
      (mul_le_mul_of_nonneg_left hlow hv.le)
  · change oddsMap (vB12 d q * Real.exp (deltaSquare12 d q)) ≤
      oddsMap (vB12 d q * expUpper n (deltaSquare12 d q))
    exact oddsMap_le_of_le
      (mul_nonneg hv.le (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_left hupp hv.le)

theorem q12_taylor_lower_tendsto (d q : ℕ) (hd3 : 3 ≤ d) (hd11 : d ≤ 11)
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    Tendsto (q12TaylorLower d q) atTop (𝓝 (pSquare12 d q)) := by
  rcases q12_model_bounds d q hd3 hd11 hq1 hq2 with ⟨hv, _, ht0, ht1⟩
  have hsum := tendsto_expTaylor (deltaSquare12 d q) ht0 ht1
  have hprod : Tendsto (fun n => vB12 d q * expTaylor n (deltaSquare12 d q))
      atTop (𝓝 (vB12 d q * Real.exp (deltaSquare12 d q))) :=
    tendsto_const_nhds.mul hsum
  exact tendsto_oddsMap (mul_nonneg hv.le (Real.exp_pos _).le) hprod

theorem q12_taylor_upper_tendsto (d q : ℕ) (hd3 : 3 ≤ d) (hd11 : d ≤ 11)
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    Tendsto (q12TaylorUpper d q) atTop (𝓝 (pSquare12 d q)) := by
  rcases q12_model_bounds d q hd3 hd11 hq1 hq2 with ⟨hv, _, ht0, ht1⟩
  have hsum := tendsto_expUpper (deltaSquare12 d q) ht0 ht1
  have hprod : Tendsto (fun n => vB12 d q * expUpper n (deltaSquare12 d q))
      atTop (𝓝 (vB12 d q * Real.exp (deltaSquare12 d q))) :=
    tendsto_const_nhds.mul hsum
  exact tendsto_oddsMap (mul_nonneg hv.le (Real.exp_pos _).le) hprod

theorem q12_taylor_width_tendsto_zero (d q : ℕ) (hd3 : 3 ≤ d) (hd11 : d ≤ 11)
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    Tendsto (fun n => q12TaylorUpper d q n - q12TaylorLower d q n) atTop (𝓝 0) := by
  simpa using (q12_taylor_upper_tendsto d q hd3 hd11 hq1 hq2).sub
    (q12_taylor_lower_tendsto d q hd3 hd11 hq1 hq2)

/-- Convergence to the defined q=1,2 analytic model, on the full grid. -/
theorem Q12_MODEL_CONVERGENT_ENCLOSURES (d q : ℕ) (hd3 : 3 ≤ d) (hd11 : d ≤ 11)
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    (∀ n, q12TaylorLower d q n ≤ pSquare12 d q ∧ pSquare12 d q ≤ q12TaylorUpper d q n) ∧
    Tendsto (q12TaylorLower d q) atTop (𝓝 (pSquare12 d q)) ∧
    Tendsto (q12TaylorUpper d q) atTop (𝓝 (pSquare12 d q)) ∧
    Tendsto (fun n => q12TaylorUpper d q n - q12TaylorLower d q n) atTop (𝓝 0) := by
  exact ⟨q12_taylor_enclosure d q hd3 hd11 hq1 hq2,
    q12_taylor_lower_tendsto d q hd3 hd11 hq1 hq2,
    q12_taylor_upper_tendsto d q hd3 hd11 hq1 hq2,
    q12_taylor_width_tendsto_zero d q hd3 hd11 hq1 hq2⟩

/-- The same factorial error budget controls the probability interval width. -/
theorem q12_taylor_width_le_factorialError
    (d q : ℕ) (hd3 : 3 ≤ d) (hd11 : d ≤ 11)
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (n : ℕ) :
    0 ≤ q12TaylorUpper d q n - q12TaylorLower d q n ∧
      q12TaylorUpper d q n - q12TaylorLower d q n ≤ factorialError n := by
  rcases q12_model_bounds d q hd3 hd11 hq1 hq2 with ⟨hv, hv1, ht0, ht1⟩
  have ha0 : 0 ≤ vB12 d q * expTaylor n (deltaSquare12 d q) :=
    mul_nonneg hv.le (expTaylor_nonneg n (deltaSquare12 d q) ht0)
  have hab : vB12 d q * expTaylor n (deltaSquare12 d q) ≤
      vB12 d q * expUpper n (deltaSquare12 d q) := by
    apply mul_le_mul_of_nonneg_left _ hv.le
    exact le_add_of_nonneg_right
      (expRemainder_nonneg n (deltaSquare12 d q) ht0)
  have hfac0 : 0 ≤ factorialError n := by
    unfold factorialError
    positivity
  rcases q12_taylor_enclosure d q hd3 hd11 hq1 hq2 n with ⟨hL, hU⟩
  constructor
  · linarith
  · calc
      q12TaylorUpper d q n - q12TaylorLower d q n
          ≤ vB12 d q * expUpper n (deltaSquare12 d q) -
              vB12 d q * expTaylor n (deltaSquare12 d q) :=
            oddsMap_width_le ha0 hab
      _ = vB12 d q * expRemainder n (deltaSquare12 d q) := by
            unfold expUpper
            ring
      _ ≤ vB12 d q * factorialError n :=
            mul_le_mul_of_nonneg_left
              (expRemainder_le_factorialError n (deltaSquare12 d q) ht0 ht1) hv.le
      _ ≤ factorialError n := by
            have h := mul_le_mul_of_nonneg_right hv1.le hfac0
            simpa using h

/-- Increasing Taylor degree increases the lower enclosure. -/
theorem q12_taylor_lower_monotone
    (d q : ℕ) (hd3 : 3 ≤ d) (hd11 : d ≤ 11)
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    Monotone (q12TaylorLower d q) := by
  rcases q12_model_bounds d q hd3 hd11 hq1 hq2 with ⟨hv, _, ht0, _⟩
  intro n k hnk
  exact oddsMap_le_of_le
    (mul_nonneg hv.le (expTaylor_nonneg n (deltaSquare12 d q) ht0))
    (mul_le_mul_of_nonneg_left
      (expTaylor_monotone (deltaSquare12 d q) ht0 hnk) hv.le)

end
end PCD
