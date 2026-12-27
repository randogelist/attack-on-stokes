import StrongMeasuremanFieldLawCore
import StrongMeasuremanSynthesis
import StrongMeasuremanCylinderMass

/-! The physical Galerkin budget of a draw from the fixed Fourier law. -/

namespace StrongMeasureman.TorusGaussian

open Filter MeasureTheory Measureman ModifiedNSE TorusModes ProbabilityTheory AttackOnStokes.XRegular
open MethbokeAddon.EhrenfestObstruction
open scoped ENNReal Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

local instance : MeasurableSpace (periodicSmoothData 3) := borel _
local instance : BorelSpace (periodicSmoothData 3) := ⟨rfl⟩

/-- The native smooth datum is the periodic lift of this draw's own field. -/
def datum (ω : Sample) : SmoothDatum := periodicCodeDatum (synthesis ω)

theorem datum_apply (ω : Sample) (x : TorusModes.Vector) :
    (datum ω).val x = (synthesis ω).val.1 (Periodic.quotientPoint x) := rfl

theorem measurable_budgetAction (ν : ℝ) (hν : 0 < ν) (n : ℕ) :
    Measurable (torusBudgetAction ν hν n ∘ datum) :=
  measurable_sample_periodicCodeBudgetAction _ measurable_synthesis ν hν n

theorem measurable_budget (ν : ℝ) (hν : 0 < ν) :
    Measurable (fun ω => ⨆ n, torusBudgetAction ν hν n (datum ω)) :=
  Measurable.iSup (measurable_budgetAction ν hν)

theorem measurableSet_budgetSection (ν : ℝ) (hν : 0 < ν) (M : ℕ) :
    MeasurableSet {ω | (⨆ n, torusBudgetAction ν hν n (datum ω)) ≤ (M : ℝ≥0∞)} :=
  measurableSet_le (measurable_budget ν hν) measurable_const

/-- The completed-law probability of a trace event is exactly the probability
of the original sample admitting a representative with that same trace. -/
theorem fieldLaw_traceEvent {G : Type*} (trace : G → SmoothDatum)
    (htrace : NullMeasurableSet (torusTraceEvent trace periodicCodeDatum) fieldLaw) :
    fieldLaw (torusTraceEvent trace periodicCodeDatum) =
      standardLaw (torusTraceEvent trace datum) :=
  Measure.map_apply₀ measurable_synthesis.aemeasurable htrace

/-- On the fixed Fourier sampler, the remaining budget estimate can be
tested at arbitrarily late finite cutoffs with the projected QFB horizon. -/
theorem regular_ae_iff_frequently_small_prefix (ν : ℝ) (hν : 0 < ν) :
    (∀ᵐ ω ∂standardLaw, Regular3 ν (datum ω).val) ↔
      ∀ ε : ℝ, 0 < ε → ∃ M, ∃ᶠ n in atTop,
        cutoffTailMass standardLaw (fun j => prefixBudgetAction ν hν j ∘ datum) M n < ε :=
  torus_regular_ae_iff_frequently_small_prefix standardLaw ν hν datum (measurable_budgetAction ν hν)

/-- For the fixed smooth-field law the two outstanding physical inputs are
small tails at arbitrarily late cutoffs and admission of the original trace
for almost every ordinarily regular datum. -/
theorem fieldLaw_admission_iff {G : Type*} (ν : ℝ) (hν : 0 < ν) (trace : G → SmoothDatum)
    (hsound : ∀ g, Regular3 ν (trace g).val)
    (htrace : NullMeasurableSet (torusTraceEvent trace periodicCodeDatum) fieldLaw) :
    fieldLaw (torusTraceEvent trace periodicCodeDatum) = 1 ↔
      (∀ ε : ℝ, 0 < ε → ∃ M, ∃ᶠ n in atTop, cutoffTailMass fieldLaw
        (fun j => prefixBudgetAction ν hν j ∘ periodicCodeDatum) M n < ε) ∧
      fieldLaw ({z | Regular3 ν (periodicCodeDatum z).val} \ torusTraceEvent trace periodicCodeDatum) = 0 := by
  have hB := measurable_periodicCodeBudgetAction ν hν
  rw [torus_admission_iff_tight_and_null_gap fieldLaw ν hν periodicCodeDatum trace hsound hB htrace,
    ← torus_regular_ae_iff_tight_subsequence fieldLaw ν hν periodicCodeDatum hB,
    torus_regular_ae_iff_frequently_small_prefix fieldLaw ν hν periodicCodeDatum hB]

end
end StrongMeasureman.TorusGaussian
