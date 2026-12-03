import StrongMeasuremanPhysicalFamily
import StrongMeasuremanFixedTrace

/-! Original-trace admission under the fixed smooth-field law for the
compatible family of physically realized exact reference charts. -/

namespace StrongMeasureman.PhysicalFamily
open Set Filter MeasureTheory Measureman TorusGaussian
open MethbokeAddon.EhrenfestObstruction AttackOnStokes.XRegular

noncomputable section

local instance : MeasurableSpace (periodicSmoothData 3) := borel _
local instance : BorelSpace (periodicSmoothData 3) := ⟨rfl⟩

/-- On the original smooth field space, this family's trace event is exactly
ordinary global regularity of the field stored in the code. -/
theorem field_event_eq_regular (ν : ℝ) (hν : 0 < ν) :
    torusTraceEvent (trace (hν := hν)) periodicCodeDatum =
      {z | Regular3 ν (periodicCodeDatum z).val} := by
  change periodicCodeDatum ⁻¹' range (trace (hν := hν)) = _
  rw [range_trace_eq_regular]
  rfl

/-- For this witness space only the tightness estimate on the fixed finite
Gaussian marginals remains. Soundness, measurability and the lift gap are
discharged for the same trace and the same law. -/
theorem field_admission_iff_finiteGaussian (ν : ℝ) (hν : 0 < ν) :
    fieldLaw (torusTraceEvent (trace (hν := hν)) periodicCodeDatum) = 1 ↔
      ∀ ε : ℝ, 0 < ε → ∃ M, ∃ᶠ n in atTop,
        GaussianMarginals.marginalTail ν hν datum (retainedInputs n) n M < ε := by
  have he := field_event_eq_regular ν hν
  have hm : MeasurableSet (torusTraceEvent (trace (hν := hν)) periodicCodeDatum) := by
    rw [he]
    exact measurableSet_regularTorus ν hν periodicCodeDatum measurable_periodicCodeDatum_eval
  rw [TorusGaussian.fieldLaw_admission_iff_finiteGaussian ν hν _ (fun g =>
    ⟨g.velocity, g.pressure, g.solution⟩) hm.nullMeasurableSet]
  simp only [he, sdiff_self, measure_empty, and_true]

#print axioms field_event_eq_regular
#print axioms field_admission_iff_finiteGaussian

end
end StrongMeasureman.PhysicalFamily
