import StrongMeasuremanRetainsCutoff
import StrongMeasuremanTraceMeasurability

/-! The exact original-trace event for the fixed torus law. A countable dense
set of physical evaluations separates the original smooth fields, so a
measurable readout of standard Borel representatives has a measurable image
in the completed Gaussian law. -/

namespace StrongMeasureman.TorusGaussian
open Filter MeasureTheory Measureman TopologicalSpace SingularClosure
open MethbokeAddon.EhrenfestObstruction MethbokeAddon.WeakFouriermanB AttackOnStokes.XRegular
open scoped ENNReal

noncomputable section

local instance : MeasurableSpace (periodicSmoothData 3) := borel _
local instance : BorelSpace (periodicSmoothData 3) := ⟨rfl⟩

theorem measurable_periodicCodeDatum : Measurable periodicCodeDatum :=
  (measurable_pi_lambda _ measurable_periodicCodeDatum_eval).subtype_mk

theorem measurable_datum : Measurable datum :=
  measurable_periodicCodeDatum.comp measurable_synthesis

/-- The maximal classical lifetime of the physical initial field stored in the code. -/
def lifetime (ν : ℝ) (hν : 0 < ν) (z : periodicSmoothData 3) : ℝ≥0∞ :=
  (smooth_datum_maximal_classical_front_exists ν hν (periodicCodeDatum z).val
    (periodicCodeDatum z).property).choose

theorem measurable_lifetime (ν : ℝ) (hν : 0 < ν) : Measurable (lifetime ν hν) :=
  measurable_maximalLifetime ν hν periodicCodeDatum measurable_periodicCodeDatum_eval _
    (fun z => (smooth_datum_maximal_classical_front_exists ν hν (periodicCodeDatum z).val
      (periodicCodeDatum z).property).choose_spec)

theorem measurable_sample_lifetime (ν : ℝ) (hν : 0 < ν) :
    Measurable (lifetime ν hν ∘ synthesis) :=
  (measurable_lifetime ν hν).comp measurable_synthesis

private def fieldObservations (a : SmoothDatum) (n : ℕ) : Vec := a.val (denseSeq Vec n)

private theorem fieldObservations_injective : Function.Injective fieldObservations := by
  intro a b hab
  exact Subtype.ext ((denseRange_denseSeq Vec).equalizer a.property.smooth.continuous
    b.property.smooth.continuous hab)

private theorem measurable_fieldObservations : Measurable fieldObservations :=
  measurable_pi_lambda _ fun n => measurable_smoothDatum_apply id measurable_id (denseSeq Vec n)

/-- Completed-law trace measurability only requires measurable physical
readout from the selected standard Borel representatives. -/
theorem fieldLaw_traceEvent_nullMeasurableSet {G : Type*} [MeasurableSpace G]
    [StandardBorelSpace G] (trace : G → SmoothDatum) (ht : Measurable trace) :
    NullMeasurableSet (torusTraceEvent trace periodicCodeDatum) fieldLaw :=
  traceEvent_nullMeasurableSet fieldLaw fieldObservations fieldObservations_injective
    trace periodicCodeDatum (measurable_fieldObservations.comp ht)
    (measurable_fieldObservations.comp measurable_periodicCodeDatum)

theorem sample_traceEvent_nullMeasurableSet {G : Type*} [MeasurableSpace G]
    [StandardBorelSpace G] (trace : G → SmoothDatum) (ht : Measurable trace) :
    NullMeasurableSet (torusTraceEvent trace datum) standardLaw :=
  traceEvent_nullMeasurableSet standardLaw fieldObservations fieldObservations_injective
    trace datum (measurable_fieldObservations.comp ht) (measurable_fieldObservations.comp measurable_datum)

/-- A measurable physical readout of standard Borel witnesses supplies the
trace measurability premise of the fixed-law budget/lift criterion. -/
theorem fieldLaw_admission_iff_of_measurable_trace {G : Type*}
    [MeasurableSpace G] [StandardBorelSpace G] (ν : ℝ) (hν : 0 < ν)
    (trace : G → SmoothDatum) (ht : Measurable trace) (hsound : ∀ g, Regular3 ν (trace g).val) :
    fieldLaw (torusTraceEvent trace periodicCodeDatum) = 1 ↔
      (∀ ε : ℝ, 0 < ε → ∃ M, ∃ᶠ n in atTop, cutoffTailMass fieldLaw
        (fun j => prefixBudgetAction ν hν j ∘ periodicCodeDatum) M n < ε) ∧
      fieldLaw ({z | Regular3 ν (periodicCodeDatum z).val} \ torusTraceEvent trace periodicCodeDatum) = 0 :=
  fieldLaw_admission_iff ν hν trace hsound (fieldLaw_traceEvent_nullMeasurableSet trace ht)

/-- The selected trace event under the smooth-field Gaussian is characterized
by its ordinary regular lift gap and explicit finite product Gaussian integrals. -/
theorem fieldLaw_admission_iff_finiteGaussian {G : Type*} (ν : ℝ) (hν : 0 < ν)
    (trace : G → SmoothDatum) (hsound : ∀ g, Regular3 ν (trace g).val)
    (htrace : NullMeasurableSet (torusTraceEvent trace periodicCodeDatum) fieldLaw) :
    fieldLaw (torusTraceEvent trace periodicCodeDatum) = 1 ↔
      (∀ ε : ℝ, 0 < ε → ∃ M, ∃ᶠ n in atTop,
        GaussianMarginals.marginalTail ν hν datum (retainedInputs n) n M < ε) ∧
      fieldLaw ({z | Regular3 ν (periodicCodeDatum z).val} \ torusTraceEvent trace periodicCodeDatum) = 0 := by
  rw [fieldLaw_admission_iff ν hν trace hsound htrace]
  simp only [fieldLaw_prefixTail_eq_finiteGaussian ν hν]

end
end StrongMeasureman.TorusGaussian
