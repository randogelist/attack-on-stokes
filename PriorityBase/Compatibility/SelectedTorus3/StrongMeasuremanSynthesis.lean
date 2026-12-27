import StrongMeasuremanDatum
import StrongMeasuremanSeriesCore

namespace StrongMeasureman
open Filter MeasureTheory Measureman ModifiedNSE
open scoped Topology
set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- The native action at the draw's own QFB time is measurable for any
coordinatewise measurable series of the prescribed smooth modes. -/
theorem measurable_seriesBudgetAction {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    (modes : ι → periodicSmoothData 3) (coeff : Ω → ι → ℝ)
    (hc : ∀ i, Measurable (fun ω => coeff ω i)) (ν : ℝ) (hν : 0 < ν) (n : ℕ) :
    Measurable (torusBudgetAction ν hν n ∘ periodicCodeDatum ∘ periodicSeries modes coeff) :=
  measurable_sample_periodicCodeBudgetAction _ (measurable_periodicSeries modes coeff hc) ν hν n

end
end StrongMeasureman
