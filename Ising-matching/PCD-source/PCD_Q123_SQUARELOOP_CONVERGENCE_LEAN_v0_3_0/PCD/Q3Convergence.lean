import PCD.Q3ModelBounds
import PCD.ExpConvergence
import PCD.OddsEnclosures

namespace PCD

noncomputable section

open Filter Convergence
open scoped Topology

/-- Taylor lower approximation to the fixed square-loop model. -/
def q3TaylorLower (d n : ℕ) : ℝ :=
  oddsMap (vB d * expTaylor n (deltaSquare d))

/-- Taylor upper approximation to the fixed square-loop model. -/
def q3TaylorUpper (d n : ℕ) : ℝ :=
  oddsMap (vB d * expUpper n (deltaSquare d))

theorem q3_taylor_enclosure (d : ℕ) (hd3 : 3 ≤ d) (hd11 : d ≤ 11) (n : ℕ) :
    q3TaylorLower d n ≤ pSquare d ∧ pSquare d ≤ q3TaylorUpper d n := by
  rcases q3_model_bounds d hd3 hd11 with ⟨hv, _, ht0, ht1⟩
  have hs : 0 ≤ expTaylor n (deltaSquare d) := by
    unfold expTaylor
    exact Finset.sum_nonneg (fun k _ =>
      div_nonneg (pow_nonneg ht0 k) (Nat.cast_nonneg _))
  have hlow := expTaylor_le_exp n (deltaSquare d) ht0
  have hupp := exp_le_expUpper n (deltaSquare d) ht0 ht1
  constructor
  · change oddsMap (vB d * expTaylor n (deltaSquare d)) ≤
      oddsMap (vB d * Real.exp (deltaSquare d))
    exact oddsMap_le_of_le (mul_nonneg hv.le hs)
      (mul_le_mul_of_nonneg_left hlow hv.le)
  · change oddsMap (vB d * Real.exp (deltaSquare d)) ≤
      oddsMap (vB d * expUpper n (deltaSquare d))
    exact oddsMap_le_of_le
      (mul_nonneg hv.le (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_left hupp hv.le)

theorem q3_taylor_lower_tendsto (d : ℕ) (hd3 : 3 ≤ d) (hd11 : d ≤ 11) :
    Tendsto (q3TaylorLower d) atTop (𝓝 (pSquare d)) := by
  rcases q3_model_bounds d hd3 hd11 with ⟨hv, _, ht0, ht1⟩
  have hsum := tendsto_expTaylor (deltaSquare d) ht0 ht1
  have hprod : Tendsto (fun n => vB d * expTaylor n (deltaSquare d))
      atTop (𝓝 (vB d * Real.exp (deltaSquare d))) :=
    tendsto_const_nhds.mul hsum
  exact tendsto_oddsMap (mul_nonneg hv.le (Real.exp_pos _).le) hprod

theorem q3_taylor_upper_tendsto (d : ℕ) (hd3 : 3 ≤ d) (hd11 : d ≤ 11) :
    Tendsto (q3TaylorUpper d) atTop (𝓝 (pSquare d)) := by
  rcases q3_model_bounds d hd3 hd11 with ⟨hv, _, ht0, ht1⟩
  have hsum := tendsto_expUpper (deltaSquare d) ht0 ht1
  have hprod : Tendsto (fun n => vB d * expUpper n (deltaSquare d))
      atTop (𝓝 (vB d * Real.exp (deltaSquare d))) :=
    tendsto_const_nhds.mul hsum
  exact tendsto_oddsMap (mul_nonneg hv.le (Real.exp_pos _).le) hprod

theorem q3_taylor_width_tendsto_zero (d : ℕ) (hd3 : 3 ≤ d) (hd11 : d ≤ 11) :
    Tendsto (fun n => q3TaylorUpper d n - q3TaylorLower d n) atTop (𝓝 0) := by
  simpa using (q3_taylor_upper_tendsto d hd3 hd11).sub
    (q3_taylor_lower_tendsto d hd3 hd11)

/-- Unconditional convergence to the existing analytic model, on the full grid. -/
theorem Q3_MODEL_CONVERGENT_ENCLOSURES (d : ℕ) (hd3 : 3 ≤ d) (hd11 : d ≤ 11) :
    (∀ n, q3TaylorLower d n ≤ pSquare d ∧ pSquare d ≤ q3TaylorUpper d n) ∧
    Tendsto (q3TaylorLower d) atTop (𝓝 (pSquare d)) ∧
    Tendsto (q3TaylorUpper d) atTop (𝓝 (pSquare d)) ∧
    Tendsto (fun n => q3TaylorUpper d n - q3TaylorLower d n) atTop (𝓝 0) := by
  exact ⟨q3_taylor_enclosure d hd3 hd11,
    q3_taylor_lower_tendsto d hd3 hd11,
    q3_taylor_upper_tendsto d hd3 hd11,
    q3_taylor_width_tendsto_zero d hd3 hd11⟩

end
end PCD
