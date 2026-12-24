import PCD.ExpConvergence
import PCD.OddsEnclosures

open Filter
open scoped Topology

namespace PCD.Convergence

noncomputable section

/-- Lower evaluation at certified lower input endpoints. -/
def lowerFromInputs (n : ℕ) (v t : ℝ) : ℝ :=
  oddsMap (v * expTaylor n t)

/-- Upper evaluation at certified upper input endpoints. -/
def upperFromInputs (n : ℕ) (v t : ℝ) : ℝ :=
  oddsMap (v * expUpper n t)

/-- Finite enclosure soundness includes input uncertainty and Taylor error. -/
theorem refined_input_enclosure (n : ℕ) (vL v vU tL t tU : ℝ)
    (hvL0 : 0 ≤ vL) (hvL : vL ≤ v) (hvU : v ≤ vU)
    (htL0 : 0 ≤ tL) (htL : tL ≤ t) (htU : t ≤ tU) (htU1 : tU ≤ 1) :
    lowerFromInputs n vL tL ≤ oddsMap (v * Real.exp t) ∧
      oddsMap (v * Real.exp t) ≤ upperFromInputs n vU tU := by
  have hv0 : 0 ≤ v := hvL0.trans hvL
  have htU0 : 0 ≤ tU := (htL0.trans htL).trans htU
  have hlowexp : expTaylor n tL ≤ Real.exp t :=
    (expTaylor_le_exp n tL htL0).trans (Real.exp_le_exp.mpr htL)
  have huppexp : Real.exp t ≤ expUpper n tU :=
    (Real.exp_le_exp.mpr htU).trans (exp_le_expUpper n tU htU0 htU1)
  have ha0 : 0 ≤ vL * expTaylor n tL :=
    mul_nonneg hvL0 (expTaylor_nonneg n tL htL0)
  have ha : vL * expTaylor n tL ≤ v * Real.exp t := by
    calc
      vL * expTaylor n tL ≤ v * expTaylor n tL :=
        mul_le_mul_of_nonneg_right hvL (expTaylor_nonneg n tL htL0)
      _ ≤ v * Real.exp t := mul_le_mul_of_nonneg_left hlowexp hv0
  have hb : v * Real.exp t ≤ vU * expUpper n tU := by
    calc
      v * Real.exp t ≤ v * expUpper n tU :=
        mul_le_mul_of_nonneg_left huppexp hv0
      _ ≤ vU * expUpper n tU :=
        mul_le_mul_of_nonneg_right hvU (expUpper_nonneg n tU htU0)
  exact oddsMap_interval ha0 ha hb

/-- Refining the inputs and Taylor degree converges to the model value. -/
theorem tendsto_lowerFromInputs (vs ts : ℕ → ℝ) (v t : ℝ)
    (hv : Tendsto vs atTop (𝓝 v)) (ht : Tendsto ts atTop (𝓝 t))
    (hv0 : 0 ≤ v) (ht0 : ∀ n, 0 ≤ ts n) (ht1 : ∀ n, ts n ≤ 1) :
    Tendsto (fun n => lowerFromInputs n (vs n) (ts n)) atTop
      (𝓝 (oddsMap (v * Real.exp t))) := by
  have hprod : Tendsto (fun n => vs n * expTaylor n (ts n)) atTop
      (𝓝 (v * Real.exp t)) :=
    hv.mul (tendsto_expTaylor_varying ts t ht ht0 ht1)
  exact tendsto_oddsMap (mul_nonneg hv0 (Real.exp_nonneg t)) hprod

theorem tendsto_upperFromInputs (vs ts : ℕ → ℝ) (v t : ℝ)
    (hv : Tendsto vs atTop (𝓝 v)) (ht : Tendsto ts atTop (𝓝 t))
    (hv0 : 0 ≤ v) (ht0 : ∀ n, 0 ≤ ts n) (ht1 : ∀ n, ts n ≤ 1) :
    Tendsto (fun n => upperFromInputs n (vs n) (ts n)) atTop
      (𝓝 (oddsMap (v * Real.exp t))) := by
  have hprod : Tendsto (fun n => vs n * expUpper n (ts n)) atTop
      (𝓝 (v * Real.exp t)) :=
    hv.mul (tendsto_expUpper_varying ts t ht ht0 ht1)
  exact tendsto_oddsMap (mul_nonneg hv0 (Real.exp_nonneg t)) hprod

/-- Both sources of enclosure width vanish when both input brackets converge. -/
theorem tendsto_refined_width (vL vU tL tU : ℕ → ℝ) (v t : ℝ)
    (hvL : Tendsto vL atTop (𝓝 v)) (hvU : Tendsto vU atTop (𝓝 v))
    (htL : Tendsto tL atTop (𝓝 t)) (htU : Tendsto tU atTop (𝓝 t))
    (hv0 : 0 ≤ v)
    (htL0 : ∀ n, 0 ≤ tL n) (htL1 : ∀ n, tL n ≤ 1)
    (htU0 : ∀ n, 0 ≤ tU n) (htU1 : ∀ n, tU n ≤ 1) :
    Tendsto (fun n => upperFromInputs n (vU n) (tU n) -
      lowerFromInputs n (vL n) (tL n)) atTop (𝓝 0) := by
  simpa using
    (tendsto_upperFromInputs vU tU v t hvU htU hv0 htU0 htU1).sub
      (tendsto_lowerFromInputs vL tL v t hvL htL hv0 htL0 htL1)

end
end PCD.Convergence
