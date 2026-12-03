import StrongMeasuremanPhysicalFamilyLaw

/-! The selected periodic model for SM-T09 and its exact failure probability. -/

namespace StrongMeasureman.RegisteredTorus

open Set Filter MeasureTheory Measureman TorusGaussian
open MethbokeAddon.EhrenfestObstruction AttackOnStokes.XRegular
open scoped ENNReal Topology

noncomputable section

local instance : MeasurableSpace (periodicSmoothData 3) := borel _
local instance : BorelSpace (periodicSmoothData 3) := ⟨rfl⟩

/-- This event uses the actual initial field of each physically realized strict-chart family. -/
def admitted (ν : ℝ) (hν : 0 < ν) : Set (periodicSmoothData 3) :=
  torusTraceEvent (PhysicalFamily.trace (hν := hν)) periodicCodeDatum

/-- The probability-one proposition of SM-T09 at the given positive viscosity. -/
def strong (ν : ℝ) (hν : 0 < ν) : Prop := fieldLaw (admitted ν hν) = 1

/-- The action uses the QFB horizon of the original field at every spherical cutoff. -/
def budget (ν : ℝ) (hν : 0 < ν) (z : periodicSmoothData 3) : ℝ≥0∞ :=
  ⨆ n, torusBudgetAction ν hν n (periodicCodeDatum z)

theorem measurableSet_admitted (ν : ℝ) (hν : 0 < ν) : MeasurableSet (admitted ν hν) := by
  rw [admitted, PhysicalFamily.field_event_eq_regular]
  exact measurableSet_regularTorus ν hν periodicCodeDatum measurable_periodicCodeDatum_eval

theorem T3_GGH_WINDOW_NULL_GAP (ν : ℝ) (hν : 0 < ν) (n : ℕ) :
    fieldLaw ({z | Regular3 ν (periodicCodeDatum z).val} \
      (periodicCodeDatum ⁻¹' (PhysicalFamily.windows hν).admitted n)) = 0 := by
  apply measure_mono_null (t := ∅) _ measure_empty
  rintro z ⟨hr, hn⟩
  have ha : periodicCodeDatum z ∈ range (PhysicalFamily.trace (hν := hν)) := by
    rw [PhysicalFamily.range_trace_eq_regular]
    exact hr
  rw [PhysicalFamily.range_trace_eq_iInter] at ha
  exact hn (mem_iInter.mp ha n)

theorem T3_GGH_ALMOST_SURE_LIFT (ν : ℝ) (hν : 0 < ν) :
    fieldLaw ({z | Regular3 ν (periodicCodeDatum z).val} \ admitted ν hν) = 0 := by
  rw [admitted, PhysicalFamily.field_event_eq_regular, sdiff_self, measure_empty]

theorem admitted_iff_finite_budget (ν : ℝ) (hν : 0 < ν) (z : periodicSmoothData 3) :
    z ∈ admitted ν hν ↔ budget ν hν z < ∞ := by
  rw [admitted, PhysicalFamily.field_event_eq_regular]
  exact T3_REGULAR_IFF_QFB_SUP_ACTION_LT_TOP ν hν (periodicCodeDatum z)

theorem failure_eq_infinite_budget (ν : ℝ) (hν : 0 < ν) :
    (admitted ν hν)ᶜ = {z | budget ν hν z = ∞} := by
  ext z
  simp only [mem_compl_iff, mem_setOf_eq, admitted_iff_finite_budget, lt_top_iff_ne_top, not_not]

/-- At every viscosity, the limiting budget tail is exactly the probability of
failure of original-trace admission in the registered model. -/
theorem tendsto_budget_tail_failure (ν : ℝ) (hν : 0 < ν) :
    Tendsto (fun M : ℕ => fieldLaw.real {z | (M : ℝ≥0∞) < budget ν hν z}) atTop
      (𝓝 (fieldLaw.real (admitted ν hν)ᶜ)) := by
  rw [failure_eq_infinite_budget]
  exact tendsto_budget_tail fieldLaw _ (measurable_periodicCodeSupBudget ν hν)

theorem strong_iff_budget_coverage (ν : ℝ) (hν : 0 < ν) :
    strong ν hν ↔
      Tendsto (fun M : ℕ => fieldLaw.real {z | (M : ℝ≥0∞) < budget ν hν z}) atTop (𝓝 0) := by
  have hm := (measurableSet_admitted ν hν).nullMeasurableSet (μ := fieldLaw)
  have hl := tendsto_budget_tail_failure ν hν
  constructor
  · intro hs
    have hz := (prob_compl_eq_zero_iff₀ hm).mpr hs
    simpa only [(measureReal_eq_zero_iff).mpr hz] using hl
  · intro h
    exact (prob_compl_eq_zero_iff₀ hm).mp
      ((measureReal_eq_zero_iff).mp (tendsto_nhds_unique hl h))

theorem strong_iff_finiteGaussian (ν : ℝ) (hν : 0 < ν) :
    strong ν hν ↔ ∀ ε : ℝ, 0 < ε → ∃ M, ∃ᶠ n in atTop,
      GaussianMarginals.marginalTail ν hν datum (retainedInputs n) n M < ε :=
  PhysicalFamily.field_admission_iff_finiteGaussian ν hν

end
end StrongMeasureman.RegisteredTorus
