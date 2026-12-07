import GGH

/-!
P03.2C — the CLOSED heat-reference admission budget.
These scalar theorems use an actual integrated dissipation inequality as
input. They do not prove existence of a modified NSE flow, its dissipation,
or its native readout. The strict quadratic response gauge is different.
-/
namespace AttackOnStokes

noncomputable section

def heatBudgetGauge (radiusSq budget : ℝ) : ℝ := budget / radiusSq

theorem heatBudget_unit_iff (radiusSq budget : ℝ) (hr : 0 < radiusSq) :
    heatBudgetGauge radiusSq budget ≤ 1 ↔ budget ≤ radiusSq := by
  unfold heatBudgetGauge
  rw [div_le_iff₀ hr, one_mul]

theorem heatBudget_strict_iff (radiusSq budget : ℝ) (hr : 0 < radiusSq) :
    heatBudgetGauge radiusSq budget < 1 ↔ budget < radiusSq := by
  unfold heatBudgetGauge
  rw [div_lt_iff₀ hr, one_mul]

/-- Integrated Lyapunov dissipation gives closed-unit invariance. -/
theorem heatBudget_forwardInvariant (radiusSq : ℝ) (budget paid : ℝ → ℝ)
    (hr : 0 < radiusSq)
    (hinit : heatBudgetGauge radiusSq (budget 0) ≤ 1)
    (hpaid : ∀ t : ℝ, 0 ≤ t → 0 ≤ paid t)
    (hlaw : ∀ t : ℝ, 0 ≤ t → budget t + paid t ≤ budget 0) :
    ∀ t : ℝ, 0 ≤ t → heatBudgetGauge radiusSq (budget t) ≤ 1 := by
  intro t ht
  apply (heatBudget_unit_iff radiusSq (budget t) hr).2
  have h0 := (heatBudget_unit_iff radiusSq (budget 0) hr).1 hinit
  calc
    budget t = budget t + 0 := (add_zero _).symm
    _ ≤ budget t + paid t := add_le_add_left (hpaid t ht) _
    _ ≤ budget 0 := hlaw t ht
    _ ≤ radiusSq := h0

/-- Positive paid dissipation moves a closed-unit datum strictly inside.
    Positivity must come from the physical dissipative trajectory. -/
theorem heatBudget_frontier_enters_strict (radiusSq : ℝ)
    (budget paid : ℝ → ℝ) (hr : 0 < radiusSq)
    (hinit : heatBudgetGauge radiusSq (budget 0) = 1)
    (hpaid : ∀ t : ℝ, 0 < t → 0 < paid t)
    (hlaw : ∀ t : ℝ, 0 ≤ t → budget t + paid t ≤ budget 0) :
    ∀ t : ℝ, 0 < t → heatBudgetGauge radiusSq (budget t) < 1 := by
  intro t ht
  apply (heatBudget_strict_iff radiusSq (budget t) hr).2
  have h0 := (heatBudget_unit_iff radiusSq (budget 0) hr).1 hinit.le
  calc
    budget t = budget t + 0 := (add_zero _).symm
    _ < budget t + paid t := add_lt_add_left (hpaid t ht) _
    _ ≤ budget 0 := hlaw t ht.le
    _ ≤ radiusSq := h0

/-- The actual weighted error is below the cutoff radius if the
budget is admitted. No zero-residual solution is assumed. -/
theorem heatBudget_error_inside (radiusSq budget weight errorSq : ℝ)
    (hr : 0 < radiusSq) (hw : 1 ≤ weight) (he : 0 ≤ errorSq)
    (hweighted : weight * errorSq ≤ budget)
    (ha : heatBudgetGauge radiusSq budget ≤ 1) :
    errorSq ≤ radiusSq := by
  have h0 := (heatBudget_unit_iff radiusSq budget hr).1 ha
  have h1 := mul_le_mul_of_nonneg_right hw he
  rw [one_mul] at h1
  exact h1.trans (hweighted.trans h0)

end
end AttackOnStokes
